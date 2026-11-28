/*
 * MACDRV Cocoa initialization code
 *
 * Copyright 2011, 2012, 2013 Ken Thomases for CodeWeavers Inc.
 *
 * This library is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public
 * License as published by the Free Software Foundation; either
 * version 2.1 of the License, or (at your option) any later version.
 *
 * This library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
 * Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with this library; if not, write to the Free Software
 * Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301, USA
 */

#import <AppKit/AppKit.h>
#include <mach/mach.h>
#include <mach/mach_time.h>
#if defined(__APPLE__) && defined(__aarch64__)
#include <dlfcn.h>
#include <mach-o/getsect.h>
#include <mach-o/loader.h>
#import <QuartzCore/QuartzCore.h>
#include <objc/runtime.h>
#endif

#include "macdrv_cocoa.h"
#import "cocoa_app.h"

#pragma GCC diagnostic ignored "-Wdeclaration-after-statement"


/* Condition values for an NSConditionLock. Used to signal between run_cocoa_app
   and macdrv_start_cocoa_app so the latter knows when the former is running
   the application event loop. */
enum {
    COCOA_APP_NOT_RUNNING,
    COCOA_APP_RUNNING,
};


struct cocoa_app_startup_info {
    NSConditionLock*    lock;
    unsigned long long  tickcount;
    uint64_t            uptime_ns;
    BOOL                success;
#if defined(__APPLE__) && defined(__aarch64__)
    const char*         overlay;
#endif
};


#if defined(__APPLE__) && defined(__aarch64__)
/* Steam's overlay library for Mac Steam (gameoverlayrenderer.dylib, Valve's).
 *
 * Steam injects it into a native game as the game starts. Nothing can be injected into a process
 * of ours (the loader is signed with the hardened runtime), so, as Proton's Wine does on Linux,
 * the library is loaded here: on the main thread, before the application object is made, which is
 * where an injected library is loaded too. The order matters. As it loads, the library hooks
 * NSApplication's init, and it puts its hooks on Metal's present calls from that hook: loaded any
 * later, it never draws.
 *
 * For an injected library dyld also replaces C functions, which a library loaded with dlopen()
 * does not get. The library's table of them (its __interpose section: pairs of a replacement and
 * the function it replaces) is read here, and this driver calls the three that matter itself:
 *   CGAssociateMouseAndMouseCursorPosition and CGWarpMouseCursorPosition (macdrv_associate_mouse,
 *     macdrv_warp_mouse): the library frees the pointer when its overlay opens and puts things
 *     back when it closes, and for that it has to know what the game last asked for;
 *   CFRunLoopRunInMode (macdrv_overlay_first_view): the library's one-time start-up, which a
 *     native game sets off the first time it runs a run loop.
 * macos/tests/overlay_probe.m in Protium's tree checks all of this against a copy of the library.
 */
struct replaced_function
{
    const void *replacement;
    const void *replacee;
};

CGError (*macdrv_associate_mouse)(boolean_t connected) = CGAssociateMouseAndMouseCursorPosition;
CGError (*macdrv_warp_mouse)(CGPoint point) = CGWarpMouseCursorPosition;
static SInt32 (*overlay_run_in_mode)(CFStringRef mode, CFTimeInterval seconds, Boolean return_after_source_handled);
static struct macdrv_overlay_result overlay_result;

static void load_overlay(const char *path)
{
    const struct replaced_function *table = NULL;
    unsigned long size = 0, i;
    uint64_t start = mach_absolute_time();
    mach_timebase_info_data_t timebase;
    Dl_info info;
    void *handle, *symbol;

    if (!(handle = dlopen(path, RTLD_NOW | RTLD_GLOBAL)))
    {
        const char *error = dlerror();
        snprintf(overlay_result.error, sizeof(overlay_result.error), "%s", error ? error : "dlopen gave no reason");
        return;
    }
    mach_timebase_info(&timebase);
    overlay_result.ms = (mach_absolute_time() - start) * timebase.numer / timebase.denom / 1000000;
    overlay_result.loaded = 1;

    if ((symbol = dlsym(handle, "IsOverlayEnabled")) && dladdr(symbol, &info) && info.dli_fbase)
    {
        const struct mach_header_64 *header = info.dli_fbase;
        table = (const struct replaced_function *)getsectiondata(header, "__DATA", "__interpose", &size);
        if (!table) table = (const struct replaced_function *)getsectiondata(header, "__DATA_CONST", "__interpose", &size);
    }
    for (i = 0; table && i < size / sizeof(*table); i++)
    {
        if (!table[i].replacement) continue;
        if (table[i].replacee == (const void *)CGAssociateMouseAndMouseCursorPosition)
            macdrv_associate_mouse = (CGError (*)(boolean_t))table[i].replacement;
        else if (table[i].replacee == (const void *)CGWarpMouseCursorPosition)
            macdrv_warp_mouse = (CGError (*)(CGPoint))table[i].replacement;
        else if (table[i].replacee == (const void *)CFRunLoopRunInMode)
            overlay_run_in_mode = (SInt32 (*)(CFStringRef, CFTimeInterval, Boolean))table[i].replacement;
        else continue;
        overlay_result.hooks++;
    }
}

/***********************************************************************
 *              macdrv_overlay_first_view
 *
 * Has the overlay library do its one-time start-up. Called on the main thread before a process
 * makes its first Metal view, so that only a program that shows pictures tells Steam it is
 * there. The mode has nothing in it, so the run loop returns at once.
 * WINE_STEAM_OVERLAY_ANNOUNCE=0 leaves the call out.
 */
/* WINE_STEAM_OVERLAY_TRACE=<seconds>: for that long, a line in the log whenever what the overlay
 * library has to go by to find the game on the screen changes. The library looks through the
 * application's visible windows for the one whose content view, or a view right under it, has
 * the layer it draws into, and failing that takes the widest visible window's content. */
static void overlay_trace_windows(int left)
{
    static char last[2048];
    char now[2048] = "";
    size_t used = 0;

    for (NSWindow *window in [NSApp windows])
    {
        NSView *content = [window contentView];
        NSRect rect = content ? [window convertRectToScreen:[content convertRect:[content bounds] toView:nil]] : NSZeroRect;
        int metal = 0;

        if (rect.size.width <= 1 && ![window isVisible]) continue;      /* helper windows of a pixel */
        for (NSView *view in [content subviews])
            for (NSView *inner in [view subviews])
                if ([[inner layer] isKindOfClass:[CAMetalLayer class]]) metal = 2;
        for (NSView *view in [content subviews])
            if ([[view layer] isKindOfClass:[CAMetalLayer class]]) metal = 1;
        used += snprintf(now + used, sizeof(now) - used, " [%s visible %d, level %ld, content at %.0f,%.0f %.0fx%.0f%s]",
                         class_getName(object_getClass(window)), (int)[window isVisible], (long)[window level],
                         rect.origin.x, rect.origin.y, rect.size.width, rect.size.height,
                         metal == 1 ? ", Metal layer on a view under the content view" :
                         metal == 2 ? ", Metal layer two views under the content view" : "");
        if (used >= sizeof(now) - 1) break;
    }
    if (strcmp(now, last))
    {
        strcpy(last, now);
        fprintf(stderr, "Overlay: windows:%s\n", now[0] ? now : " none");
    }
    if (left > 1)
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, NSEC_PER_SEC), dispatch_get_main_queue(), ^{ overlay_trace_windows(left - 1); });
}

void macdrv_overlay_first_view(void)
{
    static BOOL done;
    const char *env;

    if (done || !overlay_result.loaded) return;
    done = TRUE;
    if ((env = getenv("WINE_STEAM_OVERLAY_TRACE")) && atoi(env) > 0) overlay_trace_windows(atoi(env));
    if (!overlay_run_in_mode) return;
    if ((env = getenv("WINE_STEAM_OVERLAY_ANNOUNCE")) && !atoi(env)) return;
    overlay_run_in_mode(CFSTR("WineSteamOverlayStart"), 0, false);
}


#endif
/***********************************************************************
 *              run_cocoa_app
 *
 * Transforms the main thread from merely idling in its run loop to
 * being a Cocoa application running its event loop.
 *
 * This will be the perform callback of a custom run loop source that
 * will be scheduled in the main thread's run loop from a secondary
 * thread by macdrv_start_cocoa_app.  This function communicates that
 * it has successfully started the application by changing the condition
 * of a shared NSConditionLock, passed in via the info parameter.
 *
 * This function never returns.  It's the new permanent home of the
 * main thread.
 */
static void run_cocoa_app(void* info)
{
    struct cocoa_app_startup_info* startup_info = info;
    NSConditionLock* lock = startup_info->lock;
    BOOL created_app = FALSE;

    @autoreleasepool
    {
#if defined(__APPLE__) && defined(__aarch64__)
        if (startup_info->overlay)
        {
            if (!NSApp) load_overlay(startup_info->overlay);
            else snprintf(overlay_result.error, sizeof(overlay_result.error), "the application object was made before it");
        }
#endif
        if (!NSApp)
        {
            [WineApplication sharedApplication];
            created_app = TRUE;
        }

        if ([NSApp respondsToSelector:@selector(setWineController:)])
        {
            WineApplicationController* controller = [WineApplicationController sharedController];
            [NSApp setWineController:controller];
            [controller computeEventTimeAdjustmentFromTicks:startup_info->tickcount uptime:startup_info->uptime_ns];
            startup_info->success = TRUE;
        }

        /* Retain the lock while we're using it, so macdrv_start_cocoa_app()
           doesn't deallocate it in the middle of us unlocking it. */
        [lock retain];
        [lock lock];
        [lock unlockWithCondition:COCOA_APP_RUNNING];
        [lock release];
    }

    if (created_app && startup_info->success)
    {
        @autoreleasepool
        {
            /* Never returns */
            [NSApp run];
        }
    }
}


/***********************************************************************
 *              macdrv_start_cocoa_app
 *
 * Tells the main thread to transform itself into a Cocoa application.
 *
 * Returns 0 on success, non-zero on failure.
 */
#if defined(__APPLE__) && defined(__aarch64__)
int macdrv_start_cocoa_app(unsigned long long tickcount, const char *overlay, struct macdrv_overlay_result *result)
#else
int macdrv_start_cocoa_app(unsigned long long tickcount)
#endif
{
@autoreleasepool
{
    int ret = -1;
    CFRunLoopSourceRef source;
    struct cocoa_app_startup_info startup_info;
    uint64_t uptime_mach = mach_absolute_time();
    mach_timebase_info_data_t mach_timebase;
    NSDate* timeLimit;
    CFRunLoopSourceContext source_context = { 0 };

    /* Make sure Cocoa is in multi-threading mode by detaching a
       do-nothing thread. */
    [NSThread detachNewThreadSelector:@selector(self)
                             toTarget:[NSThread class]
                           withObject:nil];

    startup_info.lock = [[NSConditionLock alloc] initWithCondition:COCOA_APP_NOT_RUNNING];
    startup_info.tickcount = tickcount;
    startup_info.success = FALSE;
#if defined(__APPLE__) && defined(__aarch64__)
    startup_info.overlay = overlay;
#endif

    mach_timebase_info(&mach_timebase);
    startup_info.uptime_ns = uptime_mach * mach_timebase.numer / mach_timebase.denom;

    timeLimit = [NSDate dateWithTimeIntervalSinceNow:5];

    source_context.info = &startup_info;
    source_context.perform = run_cocoa_app;
    source = CFRunLoopSourceCreate(NULL, 0, &source_context);

    if (source && startup_info.lock && timeLimit)
    {
        CFRunLoopAddSource(CFRunLoopGetMain(), source, kCFRunLoopCommonModes);
        CFRunLoopSourceSignal(source);
        CFRunLoopWakeUp(CFRunLoopGetMain());

        if ([startup_info.lock lockWhenCondition:COCOA_APP_RUNNING beforeDate:timeLimit])
        {
            [startup_info.lock unlock];
            ret = !startup_info.success;
#if defined(__APPLE__) && defined(__aarch64__)
            if (result) *result = overlay_result;
#endif
        }
    }

    if (source)
        CFRelease(source);
    [startup_info.lock release];
    return ret;
}
}
