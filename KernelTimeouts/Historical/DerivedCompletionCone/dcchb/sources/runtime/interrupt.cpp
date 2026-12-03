/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <limits>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <functional>
#include <chrono>
#include <cstring>
#include "runtime/thread.h"
#include "runtime/interrupt.h"
#include "runtime/exception.h"
#include "runtime/memory.h"
#include "runtime/object.h"
#include "lean/lean.h"
#include "util/io.h"

namespace lean {
LEAN_THREAD_VALUE(size_t, g_max_heartbeat, 0);
LEAN_THREAD_VALUE(size_t, g_heartbeat, 0);
LEAN_THREAD_VALUE(size_t, g_max_rec_depth, 0);
LEAN_THREAD_VALUE(size_t, g_rec_depth, 0);
LEAN_THREAD_VALUE(bool, g_dcc_hb_target, false);
LEAN_THREAD_VALUE(char const *, g_dcc_hb_frame_kind, "none");
LEAN_THREAD_VALUE(size_t, g_dcc_hb_frame_id, 0);
LEAN_THREAD_VALUE(char const *, g_dcc_hb_component, "none");
LEAN_THREAD_VALUE(size_t, g_dcc_hb_infer, 0);
LEAN_THREAD_VALUE(size_t, g_dcc_hb_whnf, 0);
LEAN_THREAD_VALUE(size_t, g_dcc_hb_defeq, 0);
extern "C" uintptr_t dcc_hb_current_task();

static FILE * dcc_hb_file() {
    static FILE * f = []() -> FILE * {
        char const * path = std::getenv("DCC_HB_LOG");
        return path ? std::fopen(path, "a") : nullptr;
    }();
    return f;
}
static unsigned long long dcc_hb_steady_ns() {
    return static_cast<unsigned long long>(std::chrono::duration_cast<std::chrono::nanoseconds>(
        std::chrono::steady_clock::now().time_since_epoch()).count());
}
void dcc_hb_event(char const * event, char const * detail) {
    if (FILE * f = dcc_hb_file()) {
        std::fprintf(f, "{\"event\":\"%s\",\"detail\":\"%s\",\"counter\":%zu,\"maximum\":%zu,\"maxRecDepth\":%zu,\"recDepth\":%zu,\"thread\":%zu,\"task\":%zu,\"component\":\"%s\",\"frame\":\"%s\",\"frameId\":%zu,\"steadyNs\":%llu}\n",
            event, detail, g_heartbeat, g_max_heartbeat, g_max_rec_depth, g_rec_depth,
            std::hash<std::thread::id>{}(std::this_thread::get_id()),
            static_cast<size_t>(dcc_hb_current_task()), g_dcc_hb_component,
            g_dcc_hb_frame_kind, g_dcc_hb_frame_id, dcc_hb_steady_ns());
        std::fflush(f);
    }
}
void dcc_hb_summary() {
    if (FILE * f = dcc_hb_file()) {
        std::fprintf(f, "{\"event\":\"check_system_totals\",\"infer\":%zu,\"whnf\":%zu,\"defeq\":%zu,\"counter\":%zu}\n",
            g_dcc_hb_infer, g_dcc_hb_whnf, g_dcc_hb_defeq, g_heartbeat);
        std::fflush(f);
    }
}
size_t get_kernel_heartbeat() { return g_heartbeat; }
size_t get_kernel_rec_depth() { return g_rec_depth; }
void dcc_hb_target(bool active) {
    g_dcc_hb_target = active;
    if (active) g_dcc_hb_infer = g_dcc_hb_whnf = g_dcc_hb_defeq = 0;
}
bool dcc_hb_target_active() { return g_dcc_hb_target; }
void dcc_hb_frame(char const * kind, size_t id) {
    g_dcc_hb_frame_kind = kind;
    g_dcc_hb_frame_id = id;
}

extern "C" LEAN_EXPORT obj_res lean_internal_get_default_max_heartbeat() {
#ifdef LEAN_DEFAULT_MAX_HEARTBEAT
    return lean_box(LEAN_DEFAULT_MAX_HEARTBEAT);
#else
    return lean_box(0);
#endif
}

void inc_heartbeat() { g_heartbeat++; }

void reset_heartbeat() {
    if (dcc_hb_file()) dcc_hb_event("counter_reset_before");
    g_heartbeat = 0;
    if (dcc_hb_file()) dcc_hb_event("counter_reset_after");
}

void set_max_heartbeat(size_t max) { g_max_heartbeat = max; }

extern "C" LEAN_EXPORT obj_res lean_internal_set_max_heartbeat(usize max) {
    set_max_heartbeat(max);
    return lean_box(0);
}

size_t get_max_heartbeat() { return g_max_heartbeat; }

void set_max_heartbeat_thousands(unsigned max) { g_max_heartbeat = static_cast<size_t>(max) * 1000; }

scope_heartbeat::scope_heartbeat(size_t max):flet<size_t>(g_heartbeat, max) {}
LEAN_EXPORT scope_max_heartbeat::scope_max_heartbeat(size_t max):flet<size_t>(g_max_heartbeat, max) {}

// separate definition to allow breakpoint in debugger
void throw_heartbeat_exception() {
    throw heartbeat_exception();
}

void check_heartbeat() {
    size_t before = g_heartbeat;
    inc_heartbeat();
    if (g_max_heartbeat > 0 && g_heartbeat > g_max_heartbeat) {
        if (g_dcc_hb_target) {
            if (FILE * f = dcc_hb_file()) {
                std::fprintf(f, "{\"event\":\"heartbeat_throw\",\"kind\":\"heartbeat_exception\",\"before\":%zu,\"after\":%zu,\"maximum\":%zu,\"component\":\"%s\",\"frame\":\"%s\",\"frameId\":%zu,\"recDepth\":%zu,\"thread\":%zu,\"task\":%zu,\"steadyNs\":%llu}\n",
                    before, g_heartbeat, g_max_heartbeat, g_dcc_hb_component,
                    g_dcc_hb_frame_kind, g_dcc_hb_frame_id, g_rec_depth,
                    std::hash<std::thread::id>{}(std::this_thread::get_id()),
                    static_cast<size_t>(dcc_hb_current_task()), dcc_hb_steady_ns());
                std::fflush(f);
            }
        }
        throw_heartbeat_exception();
    }
}


/* The kernel re-checks a fully elaborated term from scratch, without the caching, metavariable
   assignments, and reducibility shortcuts the elaborator uses while building it incrementally. As a
   result the kernel recurses substantially deeper than the elaborator did for the same term (stdlib
   `grind`/`simp` proofs check several thousand levels deep). We therefore let the kernel reach a
   generous multiple of the configured `maxRecDepth` before bailing out, so that code which fits
   within `maxRecDepth` during elaboration is not rejected by the kernel. */
static constexpr size_t g_kernel_rec_depth_factor = 16;

void set_max_rec_depth(size_t max) { g_max_rec_depth = max; }
size_t get_max_rec_depth() { return g_max_rec_depth; }

LEAN_EXPORT scope_max_rec_depth::scope_max_rec_depth(size_t max) :
    m_max(g_max_rec_depth, max), m_curr(g_rec_depth, 0) {}

LEAN_EXPORT scope_rec_depth::scope_rec_depth() {
    g_rec_depth++;
    if (g_max_rec_depth > 0 && g_rec_depth > g_max_rec_depth * g_kernel_rec_depth_factor) {
        g_rec_depth--;
        throw stack_space_exception("type checker");
    }
}

LEAN_EXPORT scope_rec_depth::~scope_rec_depth() { g_rec_depth--; }

LEAN_THREAD_VALUE(lean_object *, g_cancel_tk, nullptr);

LEAN_EXPORT scope_cancel_tk::scope_cancel_tk(lean_object * o):flet<lean_object *>(g_cancel_tk, o) {}

// `IO.CancelToken` is `structure { promise : IO.Promise Unit; setRef : IO.Ref Bool }`. We read
// the `Bool` flag (field 1) directly: cheaper than walking the promise's task state, and this
// is on the hot `Core.checkInterrupted` path. Must stay in sync with the field order in
// `Init/System/CancelToken.lean`.
static bool cancel_tk_is_set(lean_object * tk) {
    lean_object * setRef = lean_ctor_get(tk, 1);
    return lean_unbox(lean_to_ref(setRef)->m_value) != 0;
}

void check_interrupted() {
    if (g_cancel_tk) {
        // `g_cancel_tk` is owned by the enclosing `scope_cancel_tk`, so it stays alive for the
        // duration of this call without an explicit `inc_ref`.
        if (cancel_tk_is_set(g_cancel_tk) &&
            !std::uncaught_exceptions()) {
            throw interrupted();
        }
    }
}

void check_system(char const * component_name, bool do_check_interrupted) {
    check_stack(component_name);
    check_memory(component_name);
    if (do_check_interrupted) {
        check_interrupted();
        g_dcc_hb_component = component_name;
        if (g_dcc_hb_target) {
            if (std::strcmp(component_name, "type checker") == 0) ++g_dcc_hb_infer;
            else if (std::strcmp(component_name, "type checker: whnf") == 0) ++g_dcc_hb_whnf;
            else if (std::strcmp(component_name, "is_definitionally_equal") == 0) ++g_dcc_hb_defeq;
        }
        check_heartbeat();
    }
}

void sleep_for(unsigned ms, unsigned step_ms) {
    if (step_ms == 0)
        step_ms = 1;
    unsigned rounds = ms / step_ms;
    chrono::milliseconds c(step_ms);
    chrono::milliseconds r(ms % step_ms);
    for (unsigned i = 0; i < rounds; i++) {
        this_thread::sleep_for(c);
        check_interrupted();
    }
    this_thread::sleep_for(r);
    check_interrupted();
}
}
