/*
Copyright (c) 2013-14 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <utility>
#include <vector>
#include <limits>
#include <climits>
#include <cstdlib>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <map>
#include <string>
#include <unordered_map>
#include <algorithm>
#include <atomic>
#include <exception>
#include <mutex>
#include <cstdint>
#include <set>
#include <tuple>
#include "lean/mimalloc.h"
#include "runtime/interrupt.h"
#include "runtime/sstream.h"
#include "runtime/flet.h"
#include "util/lbool.h"
#include "kernel/type_checker.h"
#include "kernel/expr_maps.h"
#include "kernel/instantiate.h"
#include "kernel/kernel_exception.h"
#include "kernel/abstract.h"
#include "kernel/replace_fn.h"
#include "kernel/for_each_fn.h"
#include "kernel/quot.h"
#include "kernel/inductive.h"

extern "C" lean_object* l_Lean_instReprExpr_repr(lean_object*, lean_object*);
extern "C" lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
extern "C" lean_object* l_Lean_LocalContext_getFVars(lean_object*);

namespace lean {
namespace dcc_hb {
struct frame {
    static thread_local frame * current;
    static thread_local uint64_t serial;
    static FILE * stream;
    frame * parent = nullptr;
    uint64_t id = 0, defeq_id = 0;
    size_t start = 0, children = 0;
    int exceptions = 0;
    char const * kind = "none";
    std::string left, right;
    uint64_t left_hash = 0, right_hash = 0;
    bool enabled = false;

    frame() = default;
    frame(char const * k, expr const * l, expr const * r = nullptr) { begin(k, l, r); }
    static std::string head(expr const & e) {
        expr const & f = get_app_fn(e);
        if (is_constant(f)) return const_name(f).to_string();
        if (is_proj(f)) return proj_sname(f).to_string() + ".proj";
        return std::to_string(static_cast<unsigned>(e.kind()));
    }
    void begin(char const * k, expr const * l, expr const * r = nullptr, uint64_t call = 0) {
        if (!dcc_hb_target_active() || !std::getenv("DCC_HB_FRAME_PATH")) return;
        if (!stream) {
            std::string command = "zstd -q -T1 -c > '";
            command += std::getenv("DCC_HB_FRAME_PATH");
            command += "'";
            stream = popen(command.c_str(), "w");
            if (stream)
                std::fprintf(stream, "frame\tparent\toperation\tdefeqCall\tleftHead\trightHead\tleftHash\trightHash\tstart\tend\tinclusive\texclusive\tstatus\n");
        }
        if (!stream) return;
        enabled = true;
        parent = current;
        id = ++serial;
        defeq_id = call;
        kind = k;
        if (l) { left = head(*l); left_hash = hash(*l); }
        if (r) { right = head(*r); right_hash = hash(*r); }
        start = get_kernel_heartbeat();
        exceptions = std::uncaught_exceptions();
        current = this;
        dcc_hb_frame(kind, id);
    }
    ~frame() {
        if (!enabled) return;
        size_t end = get_kernel_heartbeat();
        size_t inclusive = end >= start ? end - start : 0;
        size_t exclusive = inclusive >= children ? inclusive - children : 0;
        if (parent) parent->children += inclusive;
        std::fprintf(stream, "%llu\t%llu\t%s\t%llu\t%s\t%s\t%llu\t%llu\t%zu\t%zu\t%zu\t%zu\t%s\n",
            static_cast<unsigned long long>(id),
            static_cast<unsigned long long>(parent ? parent->id : 0), kind,
            static_cast<unsigned long long>(defeq_id), left.c_str(), right.c_str(),
            static_cast<unsigned long long>(left_hash), static_cast<unsigned long long>(right_hash),
            start, end, inclusive, exclusive,
            std::uncaught_exceptions() > exceptions ? "exception" : "complete");
        current = parent;
        dcc_hb_frame(parent ? parent->kind : "none", parent ? parent->id : 0);
    }
};
thread_local frame * frame::current = nullptr;
thread_local uint64_t frame::serial = 0;
FILE * frame::stream = nullptr;
FILE * selected_stream = nullptr;
FILE * pt_path_stream = nullptr;
}
void dcc_hb_finish_frames() {
    if (dcc_hb::frame::stream) {
        pclose(dcc_hb::frame::stream);
        dcc_hb::frame::stream = nullptr;
    }
    if (dcc_hb::selected_stream) {
        pclose(dcc_hb::selected_stream);
        dcc_hb::selected_stream = nullptr;
    }
    if (dcc_hb::pt_path_stream) {
        pclose(dcc_hb::pt_path_stream);
        dcc_hb::pt_path_stream = nullptr;
    }
}
namespace anatomy {
using clock = std::chrono::steady_clock;
using ns = std::chrono::nanoseconds;
enum branch : unsigned {
    Quick, Reflection, QuickReduced, Proof, Delta, SameConstant, SameFVar, Projection,
    Reduced, Application, Eta, EtaStructure, StringExpansion, UnitLike, Failure, Exception, Unattributed, Count
};
static char const * branch_names[] = {
    "quick", "reflection", "quick_reduced", "proof_irrelevance", "lazy_delta",
    "same_constant", "same_fvar", "projection", "second_whnf", "application",
    "eta", "eta_structure", "string_expansion", "unit_like", "failure", "exception", "unattributed"
};
static int mode() {
    if (std::getenv("DCC_NS_TARGET_ONLY_ANATOMY") && !dcc_hb_target_active()) return 0;
    static int value = [] {
        char const * s = std::getenv("LEAN_DEFEQ_ANATOMY");
        return s && std::strcmp(s, "trace") == 0 ? 2 : s && std::strcmp(s, "counters") == 0 ? 1 : 0;
    }();
    return value;
}
static double ms(uint64_t n) { return static_cast<double>(n) / 1000000.0; }
static std::string head(expr const & e) {
    expr const & f = get_app_fn(e);
    if (is_constant(f)) return const_name(f).to_string();
    if (is_proj(f)) return proj_sname(f).to_string() + ".proj";
    return std::to_string(static_cast<unsigned>(e.kind()));
}
static void capture_selected_expr(std::FILE * f, char const * side, expr const & e) {
    lean_inc(e.raw());
    lean_object * fmt = l_Lean_instReprExpr_repr(e.raw(), lean_box(0));
    lean_object * rendered = l_Std_Format_pretty(fmt, lean_box(100), lean_box(0), lean_box(0));
    std::fprintf(f, "%s_BEGIN\n", side);
    char const * s = lean_string_cstr(rendered);
    std::fwrite(s, 1, std::strlen(s), f);
    std::fprintf(f, "\n%s_END\n", side);
    lean_dec(rendered);
}
static std::string proposition_head(expr e) {
    while (is_pi(e)) e = binding_body(e);
    return head(e);
}
struct pair_key {
    expr left;
    expr right;
    bool operator==(pair_key const & p) const { return is_eqp(left, p.left) && is_eqp(right, p.right); }
};
struct pair_hash {
    size_t operator()(pair_key const & p) const {
        return (static_cast<size_t>(reinterpret_cast<uintptr_t>(p.left.raw())) >> 4) ^
            (static_cast<size_t>(reinterpret_cast<uintptr_t>(p.right.raw())) << 1);
    }
};
struct top_call {
    uint64_t id = 0, parent = 0, exclusive = 0, inclusive = 0, reduction = 0;
    unsigned depth = 0, children = 0;
    std::string left, right;
    std::string path;
};
struct totals {
    uint64_t calls = 0, successes = 0, failures = 0, max_depth = 0;
    uint64_t whnf_calls = 0, whnf_ns = 0, delta_calls = 0, delta_ns = 0;
    uint64_t beta = 0, iota = 0, zeta = 0, proj = 0;
    uint64_t proof_attempts = 0, proof_prop = 0, proof_prop_ns = 0;
    uint64_t app_attempts = 0, pi_domains = 0, cache_success = 0, cache_failure = 0;
    uint64_t cache_success_miss = 0, cache_failure_miss = 0;
    uint64_t comparison_exclusive = 0, reduction_exclusive = 0;
    uint64_t dependent_comparison_exclusive = 0, dependent_reduction_exclusive = 0;
    uint64_t proposition_comparison_exclusive = 0, proposition_reduction_exclusive = 0;
    uint64_t instantiations = 0, instantiation_ns = 0;
    uint64_t cpp_expr_created = 0, cpp_expr_bytes = 0;
    size_t start_rss = 0, peak_rss = 0, start_commit = 0, peak_commit = 0;
    uint64_t pair_captured = 0, pair_repeats = 0, pair_time = 0;
    uint64_t prop_pair_captured = 0, prop_pair_repeats = 0;
    uint64_t branches[Count] = {};
    uint64_t branch_comparison_ns[Count] = {}, branch_reduction_ns[Count] = {};
    std::map<unsigned, uint64_t> depth_hist, fanout_hist;
    std::map<std::pair<unsigned, unsigned>, uint64_t> kinds;
    std::map<std::pair<unsigned, unsigned>, uint64_t> structural;
    std::map<std::pair<unsigned, unsigned>, uint64_t> prop_structural;
    struct depth_cost { uint64_t calls = 0, exclusive = 0, reduction = 0; };
    std::map<std::pair<std::string, unsigned>, depth_cost> label_depth;
    std::map<std::string, uint64_t> depth_clamped;
    std::map<std::pair<std::string, unsigned>, uint64_t> label_fanout;
    struct transition_cost {
        uint64_t calls = 0, exclusive = 0, reduction = 0, followup = 0, reduced = 0;
        uint64_t fanout_sum = 0, distinct_parents = 0;
        std::map<unsigned, uint64_t> outcomes;
    };
    struct transition_key {
        std::string parent_label, child_label;
        unsigned branch;
        std::string child_kind;
        bool operator<(transition_key const & other) const {
            return std::tie(parent_label, child_label, branch, child_kind) <
                std::tie(other.parent_label, other.child_label, other.branch, other.child_kind);
        }
    };
    std::map<transition_key, transition_cost> transitions;
    std::map<std::string, std::pair<uint64_t, uint64_t>> delta_heads;
    std::map<std::string, std::pair<uint64_t, uint64_t>> prop_families;
    std::map<std::string, std::pair<uint64_t, uint64_t>> proof_positions;
    std::unordered_map<pair_key, uint64_t, pair_hash> exact;
    std::unordered_map<pair_key, uint64_t, pair_hash> prop_pairs;
    std::vector<top_call> top;
    std::map<std::string, std::pair<uint64_t, uint64_t>> path_cost;
    std::map<std::string, std::pair<std::string, std::string>> path_heads;
    uint64_t mprwe_raw_events = 0;
    uint64_t mprwe_trace_calls = 0, mprwe_trace_exclusive = 0;
    uint64_t mprwe_root_exclusive = 0;
    struct provenance_cost { uint64_t calls = 0, exclusive = 0, reduction = 0, traced_calls = 0, traced_exclusive = 0; };
    std::map<std::pair<std::string, std::string>, provenance_cost> mprwe_cost;
};
struct comparison;
static thread_local comparison * current = nullptr;
static thread_local comparison * next_owner = nullptr;
static thread_local std::string next_path;
static thread_local std::string next_kind = "fallback";
static thread_local unsigned next_index = 0;
static thread_local bool next_index_valid = false;
static thread_local unsigned next_category = 0;
static thread_local branch next_branch = Unattributed;
static std::string path_kind(char const * label) {
    if (!std::strcmp(label, "function")) return "function-head";
    if (!std::strcmp(label, "argument")) return "argument";
    if (!std::strcmp(label, "binder_domain")) return "binder-domain";
    if (!std::strcmp(label, "binder_body")) return "dependent-body";
    if (!std::strcmp(label, "field")) return "field";
    if (!std::strcmp(label, "field-type")) return "field";
    if (!std::strcmp(label, "proposition_type")) return "proposition-type";
    if (!std::strcmp(label, "projection")) return "projection";
    if (!std::strcmp(label, "lazy_delta")) return "lazy-delta-fallback";
    if (!std::strcmp(label, "whnf") || !std::strcmp(label, "projection_whnf")) return "whnf-iota-exposure";
    if (!std::strcmp(label, "eta")) return "eta";
    if (!std::strcmp(label, "reduction")) return "whnf-iota-exposure";
    return "fallback";
}
struct path_scope {
    std::string old_path;
    std::string old_kind;
    unsigned old_index;
    bool old_index_valid;
    unsigned old_category;
    branch old_branch;
    comparison * old_owner;
    path_scope(char const * label, unsigned index, unsigned category, branch initiating = Unattributed):
        old_path(std::move(next_path)), old_kind(std::move(next_kind)), old_index(next_index),
        old_index_valid(next_index_valid), old_category(next_category), old_branch(next_branch), old_owner(next_owner) {
        if (mode()) {
            if (mode() == 2) next_path = std::string(label) + "[" + std::to_string(index) + "]";
            next_kind = path_kind(label); next_index = index; next_index_valid = true;
            next_category = category; next_branch = initiating; next_owner = current;
        }
    }
    path_scope(char const * label, unsigned category = 0, branch initiating = Unattributed):
        old_path(std::move(next_path)), old_kind(std::move(next_kind)), old_index(next_index),
        old_index_valid(next_index_valid), old_category(next_category), old_branch(next_branch), old_owner(next_owner) {
        if (mode()) {
            if (mode() == 2) next_path = label;
            next_kind = path_kind(label); next_index = 0; next_index_valid = false;
            next_category = category; next_branch = initiating; next_owner = current;
        }
    }
    ~path_scope() {
        if (mode()) {
            next_path = std::move(old_path); next_kind = std::move(old_kind); next_index = old_index;
            next_index_valid = old_index_valid; next_category = old_category; next_branch = old_branch;
            next_owner = old_owner;
        }
    }
};
static void memory_snapshot(size_t & rss, size_t & commit) {
    size_t elapsed, user, system, peak_rss, peak_commit, faults;
    mi_process_info(&elapsed, &user, &system, &rss, &peak_rss, &commit, &peak_commit, &faults);
}
static thread_local comparison * reduction_owner = nullptr;
static thread_local uint64_t * reduction_child_ns = nullptr;
static thread_local totals data;
static thread_local unsigned reduction_depth = 0;
static std::atomic<uint64_t> root_serial{0};
static thread_local uint64_t active_root_id = 0;
static uint64_t root_id() { return active_root_id; }
static thread_local uint64_t mprwe_global_events = 0;
static unsigned depth_bucket(unsigned n) { return std::min(n, 4096u); }
static std::FILE * mprwe_stream() {
    static std::FILE * f = [] {
        char const * p = std::getenv("LEAN_DEFEQ_MPRWE_EVENTS");
        return p && *p ? std::fopen(p, "w") : nullptr;
    }();
    return f;
}
static std::mutex mprwe_mutex;
static uint64_t mprwe_limit() {
    static uint64_t n = [] {
        char const * p = std::getenv("LEAN_DEFEQ_MPRWE_MAX_EVENTS");
        return p && *p ? static_cast<uint64_t>(std::strtoull(p, nullptr, 10)) : 250000ULL;
    }();
    return n;
}
static uint64_t mprwe_root_filter() {
    static uint64_t n = [] {
        char const * p = std::getenv("LEAN_DEFEQ_MPRWE_ROOT");
        return p && *p ? static_cast<uint64_t>(std::strtoull(p, nullptr, 10)) : 0ULL;
    }();
    return n;
}
static std::string mprwe_tag(expr const & e, unsigned category) {
    unsigned tags = 0;
    if (category == 1) tags |= 1; // dependent type/body
    if (category == 2) tags |= 2; // proposition/proof position
    if (is_proj(get_app_fn(e))) tags |= 4;
    std::string h = head(e);
    if (h.find("inferInstance") != std::string::npos || h.find("inst") != std::string::npos) tags |= 8;
    if (category == 2) tags |= 16;
    return std::to_string(tags);
}
static uint64_t mprwe_fingerprint(expr const & l, expr const & r, unsigned category) {
    return (static_cast<uint64_t>(hash(l)) << 32) ^ static_cast<uint64_t>(hash(r)) ^ category;
}
struct divergence_info {
    std::string path;
    uint64_t left = 0, right = 0;
    bool present = false;
};
static uint64_t mprwe_hash(expr const & e) { return static_cast<uint64_t>(hash(e)); }
static void mprwe_first_divergence(expr const & l, expr const & r, std::string const & path,
                                   divergence_info & out) {
    if (out.present || mprwe_hash(l) == mprwe_hash(r)) return;
    if (l.kind() != r.kind()) {
        out = {path, mprwe_hash(l), mprwe_hash(r), true};
        return;
    }
    if (is_app(l)) {
        mprwe_first_divergence(app_fn(l), app_fn(r), path + "/fn", out);
        mprwe_first_divergence(app_arg(l), app_arg(r), path + "/arg", out);
    } else if (is_binding(l)) {
        mprwe_first_divergence(binding_domain(l), binding_domain(r), path + "/domain", out);
        mprwe_first_divergence(binding_body(l), binding_body(r), path + "/body", out);
    } else if (is_let(l)) {
        mprwe_first_divergence(let_type(l), let_type(r), path + "/type", out);
        mprwe_first_divergence(let_value(l), let_value(r), path + "/value", out);
        mprwe_first_divergence(let_body(l), let_body(r), path + "/body", out);
    } else if (is_mdata(l)) {
        mprwe_first_divergence(mdata_expr(l), mdata_expr(r), path + "/data", out);
    } else if (is_proj(l)) {
        mprwe_first_divergence(proj_expr(l), proj_expr(r), path + "/expr", out);
    } else {
        out = {path, mprwe_hash(l), mprwe_hash(r), true};
    }
    if (!out.present) out = {path, mprwe_hash(l), mprwe_hash(r), true};
}
static std::string mprwe_path_bucket(std::string const & path) {
    size_t slash = 0, pos = 0;
    while (slash < 6) {
        pos = path.find('/', pos);
        if (pos == std::string::npos) return path;
        ++pos;
        ++slash;
    }
    return path.substr(0, pos) + "*";
}
static void mprwe_event(char const * kind, uint64_t root, uint64_t id, uint64_t parent, unsigned depth,
                        expr const & l, expr const & r, unsigned category, char const * provenance,
                        char const * divergence, uint64_t exclusive = 0, uint64_t reduction = 0,
                        bool result = false, char const * phase = "", uint64_t left_hash = 0,
                        uint64_t right_hash = 0, uint64_t div_left_hash = 0, uint64_t div_right_hash = 0,
                        uint64_t parent_div_left_hash = 0, uint64_t parent_div_right_hash = 0,
                        char const * div_path = "", bool sampled = false,
                        char const * initiating_branch = "unattributed",
                        char const * child_kind = "fallback", unsigned child_index = 0,
                        bool child_index_valid = false, bool reduction_since_parent = false,
                        char const * reduced_side = "", char const * exposed = "",
                        bool failure_followup = false) {
    std::FILE * f = mprwe_stream();
    if (!f || (mprwe_root_filter() && root != mprwe_root_filter()) || mprwe_global_events >= mprwe_limit()) return;
    std::lock_guard<std::mutex> lock(mprwe_mutex);
    if (mprwe_global_events >= mprwe_limit()) return;
    ++data.mprwe_raw_events;
    ++mprwe_global_events;
    std::fprintf(f, "{\"event\":\"%s\",\"root\":%llu,\"call\":%llu,\"parent\":%llu,\"depth\":%u,\"left\":\"%s\",\"right\":\"%s\",\"left_hash\":\"%llu\",\"right_hash\":\"%llu\",\"category\":%u,\"tags_left\":%s,\"tags_right\":%s,\"context\":\"%llu\",\"provenance\":\"%s\",\"divergence\":\"%s\",\"div_path\":\"%s\",\"div_left_hash\":\"%llu\",\"div_right_hash\":\"%llu\",\"parent_div_left_hash\":\"%llu\",\"parent_div_right_hash\":\"%llu\",\"exclusive_ns\":%llu,\"reduction_ns\":%llu,\"result\":%s,\"phase\":\"%s\",\"sampled\":%s,\"initiating_branch\":\"%s\",\"child_kind\":\"%s\",\"child_index\":%u,\"child_index_valid\":%s,\"reduction_since_parent\":%s,\"reduced_side\":\"%s\",\"exposed\":\"%s\",\"failure_followup\":%s}\n",
        kind, static_cast<unsigned long long>(root), static_cast<unsigned long long>(id),
        static_cast<unsigned long long>(parent), depth, head(l).c_str(), head(r).c_str(),
        static_cast<unsigned long long>(left_hash), static_cast<unsigned long long>(right_hash), category,
        mprwe_tag(l, category).c_str(), mprwe_tag(r, category).c_str(),
        static_cast<unsigned long long>(mprwe_fingerprint(l, r, category)), provenance, divergence,
        div_path,
        static_cast<unsigned long long>(div_left_hash), static_cast<unsigned long long>(div_right_hash),
        static_cast<unsigned long long>(parent_div_left_hash), static_cast<unsigned long long>(parent_div_right_hash),
        static_cast<unsigned long long>(exclusive), static_cast<unsigned long long>(reduction),
        result ? "true" : "false", phase, sampled ? "true" : "false", initiating_branch, child_kind, child_index,
        child_index_valid ? "true" : "false", reduction_since_parent ? "true" : "false",
        reduced_side, exposed, failure_followup ? "true" : "false");
}
static void mprwe_aggregate() {
    std::FILE * f = mprwe_stream();
    if (!f || data.calls < 1000) return;
    std::lock_guard<std::mutex> lock(mprwe_mutex);
    for (auto const & item : data.mprwe_cost) {
        auto const & cost = item.second;
        std::fprintf(f, "{\"event\":\"aggregate\",\"root\":%llu,\"provenance\":\"%s\",\"path\":\"%s\",\"calls\":%llu,\"exclusive_ns\":%llu,\"reduction_ns\":%llu,\"traced_calls\":%llu,\"traced_exclusive_ns\":%llu,\"total_calls\":%llu,\"root_exclusive_ns\":%llu}\n",
            static_cast<unsigned long long>(root_id()), item.first.first.c_str(), item.first.second.c_str(),
            static_cast<unsigned long long>(cost.calls), static_cast<unsigned long long>(cost.exclusive),
            static_cast<unsigned long long>(cost.reduction), static_cast<unsigned long long>(cost.traced_calls),
            static_cast<unsigned long long>(cost.traced_exclusive), static_cast<unsigned long long>(data.calls),
            static_cast<unsigned long long>(data.comparison_exclusive));
    }
    for (auto const & item : data.transitions) {
        auto const & cost = item.second;
        std::string outcome = "mixed";
        if (cost.outcomes.size() == 1) outcome = branch_names[cost.outcomes.begin()->first];
        std::fprintf(f, "{\"event\":\"transition\",\"root\":%llu,\"parent_label\":\"%s\",\"child_label\":\"%s\",\"initiating_branch\":\"%s\",\"parent_outcome\":\"%s\",\"child_kind\":\"%s\",\"calls\":%llu,\"exclusive_ns\":%llu,\"reduction_ns\":%llu,\"failure_followup\":%llu,\"reduction_before_child\":%llu,\"fanout_sum\":%llu,\"distinct_parents\":%llu}\n",
            static_cast<unsigned long long>(root_id()), item.first.parent_label.c_str(), item.first.child_label.c_str(),
            branch_names[item.first.branch], outcome.c_str(), item.first.child_kind.c_str(),
            static_cast<unsigned long long>(cost.calls), static_cast<unsigned long long>(cost.exclusive),
            static_cast<unsigned long long>(cost.reduction), static_cast<unsigned long long>(cost.followup),
            static_cast<unsigned long long>(cost.reduced), static_cast<unsigned long long>(cost.fanout_sum),
            static_cast<unsigned long long>(cost.distinct_parents));
    }
    for (auto const & item : data.label_depth)
        std::fprintf(f, "{\"event\":\"distribution\",\"root\":%llu,\"label\":\"%s\",\"metric\":\"depth\",\"bucket\":%u,\"calls\":%llu,\"exclusive_ns\":%llu,\"reduction_ns\":%llu}\n",
            static_cast<unsigned long long>(root_id()), item.first.first.c_str(), item.first.second,
            static_cast<unsigned long long>(item.second.calls), static_cast<unsigned long long>(item.second.exclusive),
            static_cast<unsigned long long>(item.second.reduction));
    for (auto const & item : data.depth_clamped)
        std::fprintf(f, "{\"event\":\"depth_clamp\",\"root\":%llu,\"label\":\"%s\",\"calls\":%llu}\n",
            static_cast<unsigned long long>(root_id()), item.first.c_str(), static_cast<unsigned long long>(item.second));
    for (auto const & item : data.label_fanout)
        std::fprintf(f, "{\"event\":\"distribution\",\"root\":%llu,\"label\":\"%s\",\"metric\":\"fanout\",\"bucket\":%u,\"calls\":%llu}\n",
            static_cast<unsigned long long>(root_id()), item.first.first.c_str(), item.first.second,
            static_cast<unsigned long long>(item.second));
    std::fprintf(f, "{\"event\":\"coverage\",\"root\":%llu,\"traced_calls\":%llu,\"total_calls\":%llu,\"traced_exclusive_ns\":%llu,\"root_exclusive_ns\":%llu,\"raw_events\":%llu}\n",
        static_cast<unsigned long long>(root_id()), static_cast<unsigned long long>(data.mprwe_trace_calls),
        static_cast<unsigned long long>(data.calls), static_cast<unsigned long long>(data.mprwe_trace_exclusive),
        static_cast<unsigned long long>(data.comparison_exclusive), static_cast<unsigned long long>(data.mprwe_raw_events));
}
static void report(uint64_t wall) {
    char const * min = std::getenv("LEAN_DEFEQ_MIN_MS");
    if (min && ms(wall) < std::atof(min)) return;
    std::fprintf(stderr,
        "ANATOMY root=%llu mode=%s wall_ms=%.3f calls=%llu success=%llu failure=%llu max_depth=%llu "
        "comparison_exclusive_ms=%.3f reduction_exclusive_ms=%.3f whnf_calls=%llu whnf_ms=%.3f "
        "delta_calls=%llu delta_ms=%.3f beta=%llu iota=%llu zeta=%llu projection=%llu "
        "proof_attempts=%llu proposition_compares=%llu proposition_ms=%.3f app_attempts=%llu "
        "pi_domains=%llu cache_success=%llu cache_failure=%llu cache_success_miss=%llu cache_failure_miss=%llu distinct_exact=%zu exact_repeats=%llu "
        "pair_capture=%llu pair_repeat_exclusive_ms=%.3f distinct_structural=%zu "
        "prop_pair_capture=%llu prop_pair_distinct=%zu prop_pair_repeats=%llu "
        "prop_structural_distinct=%zu proof_position_groups=%zu "
        "dependent_comparison_ms=%.3f dependent_reduction_ms=%.3f "
        "proposition_comparison_ms=%.3f proposition_reduction_ms=%.3f "
        "instantiations=%llu instantiation_ms=%.3f cpp_expr_created=%llu cpp_expr_bytes=%llu "
        "rss_delta_bytes=%lld commit_delta_bytes=%lld\n",
        static_cast<unsigned long long>(root_id()), mode() == 2 ? "trace" : "counters", ms(wall),
        static_cast<unsigned long long>(data.calls), static_cast<unsigned long long>(data.successes),
        static_cast<unsigned long long>(data.failures), static_cast<unsigned long long>(data.max_depth),
        ms(data.comparison_exclusive), ms(data.reduction_exclusive),
        static_cast<unsigned long long>(data.whnf_calls), ms(data.whnf_ns),
        static_cast<unsigned long long>(data.delta_calls), ms(data.delta_ns),
        static_cast<unsigned long long>(data.beta), static_cast<unsigned long long>(data.iota),
        static_cast<unsigned long long>(data.zeta), static_cast<unsigned long long>(data.proj),
        static_cast<unsigned long long>(data.proof_attempts), static_cast<unsigned long long>(data.proof_prop),
        ms(data.proof_prop_ns), static_cast<unsigned long long>(data.app_attempts),
        static_cast<unsigned long long>(data.pi_domains), static_cast<unsigned long long>(data.cache_success),
        static_cast<unsigned long long>(data.cache_failure),
        static_cast<unsigned long long>(data.cache_success_miss),
        static_cast<unsigned long long>(data.cache_failure_miss), data.exact.size(),
        static_cast<unsigned long long>(data.pair_repeats), static_cast<unsigned long long>(data.pair_captured),
        ms(data.pair_time), data.structural.size(),
        static_cast<unsigned long long>(data.prop_pair_captured), data.prop_pairs.size(),
        static_cast<unsigned long long>(data.prop_pair_repeats),
        data.prop_structural.size(), data.proof_positions.size(),
        ms(data.dependent_comparison_exclusive), ms(data.dependent_reduction_exclusive),
        ms(data.proposition_comparison_exclusive), ms(data.proposition_reduction_exclusive),
        static_cast<unsigned long long>(data.instantiations), ms(data.instantiation_ns),
        static_cast<unsigned long long>(data.cpp_expr_created),
        static_cast<unsigned long long>(data.cpp_expr_bytes),
        static_cast<long long>(data.peak_rss) - static_cast<long long>(data.start_rss),
        static_cast<long long>(data.peak_commit) - static_cast<long long>(data.start_commit));
    for (unsigned i = 0; i < Count; ++i)
        if (data.branches[i])
            std::fprintf(stderr, "ANATOMY branch=%s calls=%llu comparison_exclusive_ms=%.3f reduction_exclusive_ms=%.3f\n",
                         branch_names[i], static_cast<unsigned long long>(data.branches[i]),
                         ms(data.branch_comparison_ns[i]), ms(data.branch_reduction_ns[i]));
    std::vector<std::pair<std::string, std::pair<uint64_t, uint64_t>>> families(
        data.prop_families.begin(), data.prop_families.end());
    std::sort(families.begin(), families.end(), [] (auto const & a, auto const & b) {
        return a.second.second > b.second.second;
    });
    for (size_t i = 0; i < std::min<size_t>(20, families.size()); ++i)
        std::fprintf(stderr, "ANATOMY proposition=%s calls=%llu exclusive_ms=%.3f\n",
                     families[i].first.c_str(),
                     static_cast<unsigned long long>(families[i].second.first),
                     ms(families[i].second.second));
    std::vector<std::pair<std::string, std::pair<uint64_t, uint64_t>>> positions(
        data.proof_positions.begin(), data.proof_positions.end());
    std::sort(positions.begin(), positions.end(), [] (auto const & a, auto const & b) {
        return a.second.second > b.second.second;
    });
    for (size_t i = 0; i < (mode() == 2 ? positions.size() : std::min<size_t>(20, positions.size())); ++i)
        std::fprintf(stderr, "ANATOMY proof_position=%s calls=%llu exclusive_ms=%.3f\n",
                     positions[i].first.c_str(),
                     static_cast<unsigned long long>(positions[i].second.first),
                     ms(positions[i].second.second));
    if (mode() != 2) return;
    for (auto const & p : data.depth_hist)
        std::fprintf(stderr, "ANATOMY depth=%u calls=%llu\n", p.first, static_cast<unsigned long long>(p.second));
    for (auto const & p : data.fanout_hist)
        std::fprintf(stderr, "ANATOMY fanout=%u calls=%llu\n", p.first, static_cast<unsigned long long>(p.second));
    for (auto const & p : data.transitions)
        std::fprintf(stderr, "ANATOMY transition=parent_%s->child_%s,%s,%s calls=%llu exclusive_ms=%.3f reduction_ms=%.3f failure_followup=%llu reduction_before_child=%llu mean_fanout=%.3f distinct_parents=%llu\n",
                     p.first.parent_label.c_str(), p.first.child_label.c_str(), branch_names[p.first.branch], p.first.child_kind.c_str(),
                     static_cast<unsigned long long>(p.second.calls), ms(p.second.exclusive),
                     ms(p.second.reduction), static_cast<unsigned long long>(p.second.followup),
                     static_cast<unsigned long long>(p.second.reduced),
                     p.second.distinct_parents ? static_cast<double>(p.second.fanout_sum) / p.second.distinct_parents : 0.0,
                     static_cast<unsigned long long>(p.second.distinct_parents));
    for (auto const & p : data.kinds)
        std::fprintf(stderr, "ANATOMY kinds=%u,%u calls=%llu\n", p.first.first, p.first.second,
                     static_cast<unsigned long long>(p.second));
    for (auto const & p : data.delta_heads)
        std::fprintf(stderr, "ANATOMY delta=%s calls=%llu ms=%.3f\n", p.first.c_str(),
                     static_cast<unsigned long long>(p.second.first), ms(p.second.second));
    std::sort(data.top.begin(), data.top.end(), [] (top_call const & a, top_call const & b) {
        return a.exclusive > b.exclusive;
    });
    for (auto const & p : data.top)
        std::fprintf(stderr, "ANATOMY child=%llu parent=%llu depth=%u children=%u left=%s right=%s "
                     "path=%s exclusive_ms=%.3f inclusive_ms=%.3f reduction_ms=%.3f\n",
                     static_cast<unsigned long long>(p.id), static_cast<unsigned long long>(p.parent),
                     p.depth, p.children, p.left.c_str(), p.right.c_str(), p.path.c_str(), ms(p.exclusive), ms(p.inclusive),
                     ms(p.reduction));
    auto prefix_cost = data.path_cost;
    for (auto const & p : data.path_cost) {
        auto pos = p.first.rfind('/');
        while (pos != std::string::npos) {
            prefix_cost[p.first.substr(0, pos)].second += p.second.second;
            pos = p.first.rfind('/', pos - 1);
        }
    }
    std::vector<std::pair<std::string, std::pair<uint64_t, uint64_t>>> paths(prefix_cost.begin(), prefix_cost.end());
    std::sort(paths.begin(), paths.end(), [](auto const & a, auto const & b) { return a.second.second > b.second.second; });
    for (size_t i = 0; i < std::min<size_t>(40, paths.size()); ++i)
        std::fprintf(stderr, "ANATOMY path=%s left=%s right=%s direct_calls=%llu direct_exclusive_ms=%.3f subtree_exclusive_ms=%.3f\n",
                     paths[i].first.c_str(), data.path_heads[paths[i].first].first.c_str(),
                     data.path_heads[paths[i].first].second.c_str(),
                     static_cast<unsigned long long>(data.path_cost[paths[i].first].first),
                     ms(data.path_cost[paths[i].first].second), ms(paths[i].second.second));
}
struct comparison {
    struct edge_record {
        std::string kind;
        std::string child_label;
        branch initiating_branch = Unattributed;
        uint64_t exclusive = 0, reduction = 0;
        bool followup = false, reduced = false;
    };
    comparison * parent;
    expr const & left;
    expr const & right;
    clock::time_point start;
    uint64_t id = 0, child_ns = 0, reduce_ns = 0;
    unsigned depth = 0, children = 0;
    unsigned category = 0;
    std::string path;
    uint64_t left_hash = 0, right_hash = 0, parent_div_left_hash = 0, parent_div_right_hash = 0;
    size_t hb_start = 0;
    dcc_hb::frame hb_frame;
    divergence_info divergence;
    std::string provenance = "Unclassified";
    bool result = false, completed = false, enabled = false, repeated = false, sampled = false;
    bool reduction_exposed = false;
    bool pending_reduction = false, reduced_since_parent = false, failure_followup = false;
    bool last_child_failed = false;
    std::string child_kind = "fallback", reduced_side, exposed_definition;
    unsigned child_index = 0;
    bool child_index_valid = false;
    branch initiating_branch = Unattributed;
    std::string reduction_phase;
    std::vector<edge_record> edges;
    branch outcome = Exception;
    comparison(expr const & t, expr const & s): parent(current), left(t), right(s) {
        if (!mode()) return;
        enabled = true;
        if (!parent) {
            data = totals{}; active_root_id = root_serial.fetch_add(1, std::memory_order_relaxed) + 1;
            memory_snapshot(data.start_rss, data.start_commit);
        }
        id = ++data.calls;
        if (parent) {
            failure_followup = parent->last_child_failed;
            parent->last_child_failed = false;
            if (parent->pending_reduction) {
                reduced_since_parent = true;
                reduction_phase = parent->reduction_phase;
                reduced_side = parent->reduced_side;
                exposed_definition = parent->exposed_definition;
                parent->pending_reduction = false;
            }
        }
        if (parent == next_owner) {
            child_kind = next_kind;
            child_index = next_index;
            child_index_valid = next_index_valid;
            initiating_branch = next_branch;
        }
        left_hash = mprwe_hash(t);
        right_hash = mprwe_hash(s);
        hb_start = get_kernel_heartbeat();
        hb_frame.begin("defeq", &t, &s, id);
        char const * ns_final_hash = std::getenv("DCC_NS_FINAL_HASH");
        char const * ns_replay_hash = std::getenv("DCC_NS_REPLAY_HASH");
        if (!parent && ((dcc_hb_target_active() &&
            (!std::getenv("DCC_NS_TARGET_ONLY_ANATOMY") ||
             (ns_final_hash && std::to_string(right_hash) == ns_final_hash))) ||
            (ns_replay_hash && std::to_string(right_hash) == ns_replay_hash)))
            std::fprintf(stderr, "DCC_HB_ROOT root=%llu leftHash=%llu rightHash=%llu counter=%zu\n",
                static_cast<unsigned long long>(root_id()),
                static_cast<unsigned long long>(left_hash),
                static_cast<unsigned long long>(right_hash), hb_start);
        if (!parent && ns_replay_hash && std::to_string(right_hash) == ns_replay_hash &&
            std::getenv("DCC_NS_REPLAY_LIMIT"))
            set_max_heartbeat(800000000);
        if (!parent) {
            char const * lb_limit = std::getenv("DCC_LB_KERNEL_LIMIT");
            char const * lb_hash = std::getenv("DCC_LB_KERNEL_HASH");
            if (lb_limit && lb_hash && std::to_string(right_hash) == lb_hash) {
                size_t limit = std::strtoull(lb_limit, nullptr, 10);
                set_max_heartbeat(limit);
                std::fprintf(stderr, "DCC_LB_LIMIT rightHash=%llu maximum=%zu entry=%zu\n",
                    static_cast<unsigned long long>(right_hash), get_max_heartbeat(), hb_start);
            }
        }
        if (!parent && ns_replay_hash && std::to_string(right_hash) == ns_replay_hash)
            dcc_hb_event("ns_replay_entry");
        static char const * capture_path = std::getenv("DCC_FU_KERNEL_CAPTURE");
        if (capture_path && root_id() == 1843 && (id == 1 || id == 1766479)) {
                if (std::FILE * f = std::fopen(capture_path, "a")) {
                    std::fprintf(f, "DCC_FU_KERNEL_PAIR root=%llu call=%llu parent=%llu leftHash=%llu rightHash=%llu\n",
                                 static_cast<unsigned long long>(root_id()),
                                 static_cast<unsigned long long>(id),
                                 static_cast<unsigned long long>(parent ? parent->id : 0),
                                 static_cast<unsigned long long>(left_hash),
                                 static_cast<unsigned long long>(right_hash));
                    capture_selected_expr(f, "LEFT", t);
                    capture_selected_expr(f, "RIGHT", s);
                    std::fclose(f);
                }
        }
        if (mprwe_stream()) {
            mprwe_first_divergence(t, s, "root", divergence);
            if (!parent) {
                provenance = "M0";
            } else if (left_hash == right_hash) {
                provenance = "Matched";
            } else if (divergence.present && parent->divergence.present &&
                       ((divergence.left == parent->divergence.left && divergence.right == parent->divergence.right) ||
                        divergence.path.rfind(parent->divergence.path + "/", 0) == 0)) {
                provenance = "M1";
            } else if (parent->reduction_exposed) {
                provenance = "M2";
            }
            if (parent) {
                parent_div_left_hash = parent->divergence.left;
                parent_div_right_hash = parent->divergence.right;
            }
        } else if (!parent) {
            provenance = "M0";
        }
        depth = parent ? parent->depth + 1 : 0;
        category = parent == next_owner && next_category ? next_category : parent ? parent->category : 0;
        if (mode() == 2) {
            path = parent ? parent->path : "root";
            if (parent == next_owner && !next_path.empty() && path.size() < 160) path += "/" + next_path;
            if (data.path_heads.find(path) == data.path_heads.end())
                data.path_heads.emplace(path, std::make_pair(head(t), head(s)));
        }
        if (parent) ++parent->children;
        data.max_depth = std::max<uint64_t>(data.max_depth, depth);
        ++data.depth_hist[depth_bucket(depth)];
        ++data.kinds[{static_cast<unsigned>(t.kind()), static_cast<unsigned>(s.kind())}];
        if (mode() == 2 && data.pair_captured < 5000000) {
            ++data.pair_captured;
            auto pair = pair_key{t, s};
            repeated = data.exact[pair]++ != 0;
            ++data.structural[{hash(t), hash(s)}];
        }
        start = clock::now();
        current = this;
        if (mprwe_stream()) {
            uint64_t before = data.mprwe_raw_events;
            mprwe_event("enter", root_id(), id, parent ? parent->id : 0, depth, left, right, category,
                        provenance.c_str(), divergence.present ? "first-divergence" :
                        (left_hash == right_hash ? "structurally-equal" : "none"), 0, 0, false, "",
                        left_hash, right_hash, divergence.left, divergence.right,
                        parent_div_left_hash, parent_div_right_hash, divergence.path.c_str(), sampled,
                        branch_names[initiating_branch], child_kind.c_str(), child_index, child_index_valid, reduced_since_parent,
                        reduced_side.c_str(), exposed_definition.c_str(), failure_followup);
            sampled = data.mprwe_raw_events > before;
            if (sampled) ++data.mprwe_trace_calls;
        }
    }
    void finish(bool r, branch b) { completed = true; result = r; outcome = b; }
    ~comparison() {
        if (!enabled) return;
        if (std::getenv("DCC_LB_TRACE")) {
            auto const * root = this;
            while (root->parent) root = root->parent;
            char const * target = std::getenv("DCC_LB_KERNEL_HASH");
            if (target && std::to_string(root->right_hash) == target && id <= 190)
                std::fprintf(stderr,
                    "DCC_LB_FINISH call=%llu parent=%llu left=%s right=%s childKind=%s childIndex=%u result=%s branch=%s entry=%zu exit=%zu heartbeats=%zu\n",
                    static_cast<unsigned long long>(id),
                    static_cast<unsigned long long>(parent ? parent->id : 0),
                    head(left).c_str(), head(right).c_str(), child_kind.c_str(), child_index,
                    result ? "true" : "false",
                    branch_names[outcome], hb_start, get_kernel_heartbeat(),
                    get_kernel_heartbeat() - hb_start);
        }
        char const * ns_replay_hash = std::getenv("DCC_NS_REPLAY_HASH");
        if (!parent && ns_replay_hash && std::to_string(right_hash) == ns_replay_hash)
            std::fprintf(stderr,
                "DCC_NS_REPLAY_ROOT leftHash=%llu rightHash=%llu start=%zu end=%zu heartbeats=%zu maximum=%zu calls=%llu result=%s branch=%s\n",
                static_cast<unsigned long long>(left_hash),
                static_cast<unsigned long long>(right_hash), hb_start, get_kernel_heartbeat(),
                get_kernel_heartbeat() >= hb_start ? get_kernel_heartbeat() - hb_start : 0,
                get_max_heartbeat(),
                static_cast<unsigned long long>(data.calls), result ? "true" : "false",
                branch_names[outcome]);
        if (!parent && ns_replay_hash && std::to_string(right_hash) == ns_replay_hash)
            dcc_hb_event("ns_replay_exit");
        if (dcc_hb_target_active() && root_id() == 1843 && parent && parent->id == 1766461) {
            std::fprintf(stderr, "DCC_HB_CHILD_REGION root=%llu call=%llu parent=%llu left=%s right=%s leftHash=%llu rightHash=%llu start=%zu end=%zu delta=%zu recursiveCalls=%llu wallMs=%.3f\n",
                static_cast<unsigned long long>(root_id()),
                static_cast<unsigned long long>(id),
                static_cast<unsigned long long>(parent->id), head(left).c_str(), head(right).c_str(),
                static_cast<unsigned long long>(left_hash),
                static_cast<unsigned long long>(right_hash), hb_start, get_kernel_heartbeat(),
                get_kernel_heartbeat() >= hb_start ? get_kernel_heartbeat() - hb_start : 0,
                static_cast<unsigned long long>(data.calls - id + 1),
                ms(std::chrono::duration_cast<ns>(clock::now() - start).count()));
        }
        if (dcc_hb_target_active() && anatomy::root_id() == 1843 &&
            ((left_hash == 4193529003ULL && right_hash == 153009073ULL) ||
             (left_hash == 1278249463ULL && right_hash == 88440472ULL) ||
             (left_hash == 3463894679ULL && right_hash == 1207182482ULL) ||
             id == 589656 || id == 14506855 || id == 14506895 ||
             id == 15290999 || id == 27835600)) {
            std::fprintf(stderr, "DCC_HB_REGION root=%llu call=%llu parent=%llu leftHash=%llu rightHash=%llu start=%zu end=%zu delta=%zu recursiveCalls=%llu wallMs=%.3f\n",
                static_cast<unsigned long long>(root_id()),
                static_cast<unsigned long long>(id),
                static_cast<unsigned long long>(parent ? parent->id : 0),
                static_cast<unsigned long long>(left_hash),
                static_cast<unsigned long long>(right_hash), hb_start, get_kernel_heartbeat(),
                get_kernel_heartbeat() >= hb_start ? get_kernel_heartbeat() - hb_start : 0,
                static_cast<unsigned long long>(data.calls - id + 1),
                ms(std::chrono::duration_cast<ns>(clock::now() - start).count()));
        }
        uint64_t inclusive = std::chrono::duration_cast<ns>(clock::now() - start).count();
        uint64_t exclusive = inclusive > child_ns + reduce_ns ? inclusive - child_ns - reduce_ns : 0;
        if (reduction_child_ns && parent == reduction_owner) *reduction_child_ns += inclusive;
        current = parent;
        if (parent) parent->child_ns += inclusive;
        if (completed && result) ++data.successes; else ++data.failures;
        ++data.branches[outcome];
        data.branch_comparison_ns[outcome] += exclusive;
        data.branch_reduction_ns[outcome] += reduce_ns;
        ++data.fanout_hist[children];
        auto & depth_row = data.label_depth[{provenance, depth_bucket(depth)}];
        ++depth_row.calls;
        depth_row.exclusive += exclusive;
        depth_row.reduction += reduce_ns;
        if (depth > 4096) ++data.depth_clamped[provenance];
        ++data.label_fanout[{provenance, children}];
        data.comparison_exclusive += exclusive;
        data.reduction_exclusive += reduce_ns;
        if (category == 1) {
            data.dependent_comparison_exclusive += exclusive;
            data.dependent_reduction_exclusive += reduce_ns;
        } else if (category == 2) {
            data.proposition_comparison_exclusive += exclusive;
            data.proposition_reduction_exclusive += reduce_ns;
        }
        if (mode() == 2) {
            auto & cost = data.path_cost[path];
            ++cost.first;
            cost.second += exclusive + reduce_ns;
            if (repeated) { ++data.pair_repeats; data.pair_time += exclusive; }
            if (data.top.size() < 20 || exclusive > data.top.back().exclusive) {
                top_call c;
                c.id = id; c.parent = parent ? parent->id : 0; c.depth = depth; c.children = children;
                c.exclusive = exclusive; c.inclusive = inclusive; c.reduction = reduce_ns;
                c.left = head(left); c.right = head(right); c.path = path;
                data.top.push_back(std::move(c));
                std::sort(data.top.begin(), data.top.end(), [](top_call const & a, top_call const & b) {
                    return a.exclusive > b.exclusive;
                });
                if (data.top.size() > 20) data.top.pop_back();
            }
        }
        if (parent) {
            parent->edges.push_back({child_kind, provenance, initiating_branch, exclusive, reduce_ns,
                                     failure_followup, reduced_since_parent});
            parent->last_child_failed = !(completed && result);
        }
        if (mprwe_stream()) {
            std::string path_key = mprwe_path_bucket(path);
            if (data.mprwe_cost.size() >= 256 && data.mprwe_cost.find({provenance, path_key}) == data.mprwe_cost.end())
                path_key = "__other__";
            auto & cost = data.mprwe_cost[{provenance, path_key}];
            ++cost.calls;
            cost.exclusive += exclusive;
            cost.reduction += reduce_ns;
            if (sampled) {
                ++cost.traced_calls;
                cost.traced_exclusive += exclusive;
                data.mprwe_trace_exclusive += exclusive;
            }
        }
        if (mprwe_stream())
            mprwe_event("exit", root_id(), id, parent ? parent->id : 0, depth, left, right, category,
                        provenance.c_str(), divergence.present ? "first-divergence" :
                        (left_hash == right_hash ? "structurally-equal" : "none"),
                        exclusive, reduce_ns, completed && result, "", left_hash, right_hash,
                        divergence.left, divergence.right, parent_div_left_hash, parent_div_right_hash,
                        divergence.path.c_str(), sampled, branch_names[initiating_branch], child_kind.c_str(), child_index, child_index_valid,
                        reduced_since_parent, reduced_side.c_str(), exposed_definition.c_str(), failure_followup);
        std::set<totals::transition_key> seen_parents;
        for (auto const & edge : edges) {
            totals::transition_key key{provenance, edge.child_label, static_cast<unsigned>(edge.initiating_branch), edge.kind};
            auto & cost = data.transitions[key];
            ++cost.calls;
            cost.exclusive += edge.exclusive;
            cost.reduction += edge.reduction;
            if (edge.followup) ++cost.followup;
            if (edge.reduced) ++cost.reduced;
            cost.outcomes[static_cast<unsigned>(outcome)]++;
            if (seen_parents.insert(key).second) {
                ++cost.distinct_parents;
                cost.fanout_sum += children;
            }
        }
        if (!parent) {
            memory_snapshot(data.peak_rss, data.peak_commit);
            data.mprwe_root_exclusive = data.comparison_exclusive;
            mprwe_aggregate();
            report(inclusive);
        }
    }
};
static void mprwe_reduction(char const * phase, comparison * owner, expr const & before_l,
                            expr const & after_l, expr const & before_r, expr const & after_r) {
    if (!owner) return;
    owner->reduction_exposed = true;
    bool left_changed = mprwe_hash(before_l) != mprwe_hash(after_l);
    bool right_changed = mprwe_hash(before_r) != mprwe_hash(after_r);
    owner->pending_reduction = true;
    owner->reduction_phase = phase;
    owner->reduced_side = left_changed && right_changed ? "both" : left_changed ? "left" : right_changed ? "right" : "none";
    owner->exposed_definition = (left_changed ? head(after_l) : "") + std::string(left_changed && right_changed ? "+" : "") + (right_changed ? head(after_r) : "");
    if (!mprwe_stream()) return;
    if (mprwe_root_filter() && root_id() != mprwe_root_filter()) return;
    if (mprwe_global_events >= mprwe_limit()) return;
    std::lock_guard<std::mutex> lock(mprwe_mutex);
    if (mprwe_global_events >= mprwe_limit()) return;
    ++data.mprwe_raw_events;
    ++mprwe_global_events;
    std::fprintf(mprwe_stream(), "{\"event\":\"reduction\",\"root\":%llu,\"call\":%llu,\"parent\":%llu,\"depth\":%u,\"before_left\":\"%s\",\"after_left\":\"%s\",\"before_right\":\"%s\",\"after_right\":\"%s\",\"before_left_hash\":\"%llu\",\"after_left_hash\":\"%llu\",\"before_right_hash\":\"%llu\",\"after_right_hash\":\"%llu\",\"category\":%u,\"context\":\"%llu\",\"provenance\":\"Unclassified\",\"phase\":\"%s\",\"reduced_side\":\"%s\",\"exposed\":\"%s\"}\n",
        static_cast<unsigned long long>(root_id()), static_cast<unsigned long long>(owner->id),
        static_cast<unsigned long long>(owner->parent ? owner->parent->id : 0), owner->depth,
        head(before_l).c_str(), head(after_l).c_str(), head(before_r).c_str(), head(after_r).c_str(),
        static_cast<unsigned long long>(mprwe_hash(before_l)), static_cast<unsigned long long>(mprwe_hash(after_l)),
        static_cast<unsigned long long>(mprwe_hash(before_r)), static_cast<unsigned long long>(mprwe_hash(after_r)),
        owner->category, static_cast<unsigned long long>(mprwe_fingerprint(after_l, after_r, owner->category)), phase,
        owner->reduced_side.c_str(), owner->exposed_definition.c_str());
}
struct reduction {
    comparison * owner = current;
    clock::time_point start;
    uint64_t child_comparisons = 0;
    bool enabled = false, outer = false;
    reduction() {
        if (!owner) return;
        enabled = true;
        outer = reduction_depth++ == 0;
        if (outer) {
            ++data.whnf_calls;
            reduction_owner = owner;
            reduction_child_ns = &child_comparisons;
            start = clock::now();
        }
    }
    ~reduction() {
        if (!enabled) return;
        --reduction_depth;
        if (outer) {
            uint64_t elapsed = std::chrono::duration_cast<ns>(clock::now() - start).count();
            reduction_owner = nullptr;
            reduction_child_ns = nullptr;
            elapsed = elapsed > child_comparisons ? elapsed - child_comparisons : 0;
            data.whnf_ns += elapsed;
            owner->reduce_ns += elapsed;
        }
    }
};
struct prop_frame {
    prop_frame * parent = nullptr;
    clock::time_point start;
    uint64_t child = 0;
    std::string key;
    std::string proof_key;
    bool enabled = false;
    static thread_local prop_frame * current_prop;
    prop_frame(expr const & left, expr const & right, expr const & proof_left, expr const & proof_right) {
        if (!current) return;
        enabled = true;
        parent = current_prop;
        key = proposition_head(left) + "|" + proposition_head(right);
        proof_key = head(proof_left) + "|" + head(proof_right);
        if (mode() == 2) {
            ++data.prop_pair_captured;
            if (data.prop_pairs[pair_key{left, right}]++ != 0) ++data.prop_pair_repeats;
            ++data.prop_structural[{hash(left), hash(right)}];
        }
        start = clock::now();
        current_prop = this;
    }
    ~prop_frame() {
        if (!enabled) return;
        uint64_t inclusive = std::chrono::duration_cast<ns>(clock::now() - start).count();
        current_prop = parent;
        if (parent) parent->child += inclusive;
        auto & entry = data.prop_families[key];
        ++entry.first;
        entry.second += inclusive > child ? inclusive - child : 0;
        auto & position = data.proof_positions[proof_key];
        ++position.first;
        position.second += inclusive > child ? inclusive - child : 0;
    }
};
thread_local prop_frame * prop_frame::current_prop = nullptr;
} // namespace anatomy
static bool dcc_lb_selected_root() {
    char const * target = std::getenv("DCC_LB_KERNEL_HASH");
    if (!target || !std::getenv("DCC_LB_TRACE") || !anatomy::current) return false;
    auto const * root = anatomy::current;
    while (root->parent) root = root->parent;
    return std::to_string(root->right_hash) == target;
}
static thread_local bool dcc_lb_in_projection_major = false;
static void dcc_hb_capture_selected(anatomy::comparison const & call, local_ctx const & lctx,
                                    char const * label) {
    char const * path = std::getenv("DCC_HB_SELECTED");
    if (!path) return;
    if (!dcc_hb::selected_stream) {
        std::string command = "zstd -q -T1 -c > '";
        command += path;
        command += "'";
        dcc_hb::selected_stream = popen(command.c_str(), "w");
    }
    if (FILE * f = dcc_hb::selected_stream) {
        std::fprintf(f, "DCC_HB_SELECTED label=%s root=%llu call=%llu parent=%llu counter=%zu leftHash=%llu rightHash=%llu\n",
            label, static_cast<unsigned long long>(anatomy::root_id()),
            static_cast<unsigned long long>(call.id),
            static_cast<unsigned long long>(call.parent ? call.parent->id : 0),
            get_kernel_heartbeat(), static_cast<unsigned long long>(call.left_hash),
            static_cast<unsigned long long>(call.right_hash));
        anatomy::capture_selected_expr(f, "LEFT", call.left);
        anatomy::capture_selected_expr(f, "RIGHT", call.right);
        if (call.parent) {
            anatomy::capture_selected_expr(f, "PARENT_LEFT", call.parent->left);
            anatomy::capture_selected_expr(f, "PARENT_RIGHT", call.parent->right);
        }
        lean_object * fvars = l_Lean_LocalContext_getFVars(lctx.to_obj_arg());
        std::fprintf(f, "LOCAL_CONTEXT_COUNT=%zu\n", lean_array_size(fvars));
        for (size_t i = 0; i < lean_array_size(fvars); ++i) {
            expr fv(lean_array_cptr(fvars)[i], true);
            local_decl decl = lctx.get_local_decl(fv);
            std::fprintf(f, "LOCAL_DECL index=%zu name=%s userName=%s\n",
                i, decl.get_name().to_string().c_str(), decl.get_user_name().to_string().c_str());
            anatomy::capture_selected_expr(f, "LOCAL_TYPE", decl.get_type());
            if (auto value = decl.get_value())
                anatomy::capture_selected_expr(f, "LOCAL_VALUE", *value);
        }
        lean_dec(fvars);
    }
}
struct dcc_hb_large_child_capture {
    anatomy::comparison const & call;
    local_ctx const & lctx;
    size_t start;
    bool eligible;
    dcc_hb_large_child_capture(anatomy::comparison const & c, local_ctx const & ctx):
        call(c), lctx(ctx), start(get_kernel_heartbeat()),
        eligible(dcc_hb_target_active() && std::getenv("DCC_HB_SELECTED") &&
                 !std::getenv("DCC_HB_CAPTURE_CALL") &&
                 anatomy::root_id() == 1843 && c.parent && c.parent->id == 1766461) {}
    ~dcc_hb_large_child_capture() {
        if (eligible && get_kernel_heartbeat() >= start + 30000000)
            dcc_hb_capture_selected(call, lctx, "completed_large_child");
    }
};
extern "C" void lean_anatomy_expr_created(object * e) {
    if (anatomy::current && !is_scalar(e)) {
        ++anatomy::data.cpp_expr_created;
        anatomy::data.cpp_expr_bytes += lean_object_byte_size(e);
    }
}
static name * g_kernel_fresh = nullptr;
static expr * g_dont_care    = nullptr;
static name * g_bool_true    = nullptr;
static name * g_eager_reduce = nullptr;
/* Upper bound (in bytes) on the numerals the kernel computes while reducing `Nat`
   literals (see `reduce_nat`). Protects the kernel from spending unbounded memory
   and time evaluating giant numerals. Configurable via the `LEAN_NAT_MAX_SIZE`
   environment variable. */
static size_t g_nat_max_size = 0;
static const size_t LEAN_NAT_MAX_SIZE_DEFAULT = 128*1024*1024;    // 128 MB
static expr * g_nat_zero     = nullptr;
static expr * g_nat_succ     = nullptr;
static expr * g_nat_add      = nullptr;
static expr * g_nat_sub      = nullptr;
static expr * g_nat_mul      = nullptr;
static expr * g_nat_pow      = nullptr;
static expr * g_nat_gcd      = nullptr;
static expr * g_nat_mod      = nullptr;
static expr * g_nat_div      = nullptr;
static expr * g_nat_beq      = nullptr;
static expr * g_nat_ble      = nullptr;
static expr * g_nat_land     = nullptr;
static expr * g_nat_lor      = nullptr;
static expr * g_nat_xor      = nullptr;
static expr * g_nat_shiftLeft  = nullptr;
static expr * g_nat_shiftRight = nullptr;

type_checker::state::state(environment const & env):
    m_env(env), m_ngen(*g_kernel_fresh) {}

/** \brief Make sure \c e "is" a sort, and return the corresponding sort.
    If \c e is not a sort, then the whnf procedure is invoked.

    \remark \c s is used to extract position (line number information) when an
    error message is produced */
expr type_checker::ensure_sort_core(expr e, expr const & s) {
    if (is_sort(e))
        return e;
    auto new_e = whnf(e);
    if (is_sort(new_e)) {
        return new_e;
    } else {
        throw type_expected_exception(env(), m_lctx, s);
    }
}

/** \brief Similar to \c ensure_sort, but makes sure \c e "is" a Pi. */
expr type_checker::ensure_pi_core(expr e, expr const & s) {
    if (is_pi(e))
        return e;
    auto new_e = whnf(e);
    if (is_pi(new_e)) {
        return new_e;
    } else {
        throw function_expected_exception(env(), m_lctx, s);
    }
}

void type_checker::check_level(level const & l) {
    if (m_lparams) {
        if (auto n2 = get_undef_param(l, *m_lparams))
            throw kernel_exception(env(), sstream() << "invalid reference to undefined universe level parameter '"
                                   << *n2 << "'");
    }
}

expr type_checker::infer_fvar(expr const & e) {
    if (optional<local_decl> decl = m_lctx.find_local_decl(e)) {
        return decl->get_type();
    } else {
        throw kernel_exception(env(), "unknown free variable");
    }
}

expr type_checker::infer_constant(expr const & e, bool infer_only) {
    constant_info info = env().get(const_name(e));
    auto const & ps = info.get_lparams();
    auto const & ls = const_levels(e);
    if (length(ps) != length(ls))
        throw kernel_exception(env(), sstream() << "incorrect number of universe levels parameters for '"
                               << const_name(e) << "', #"
                               << length(ps)  << " expected, #" << length(ls) << " provided");
    if (!infer_only) {
        if (info.is_unsafe() && m_definition_safety != definition_safety::unsafe) {
            throw kernel_exception(env(), sstream() << "invalid declaration, it uses unsafe declaration '"
                                   << const_name(e) << "'");
        }
        if (info.is_definition() && info.to_definition_val().get_safety() == definition_safety::partial && m_definition_safety == definition_safety::safe) {
            throw kernel_exception(env(), sstream() << "invalid declaration, safe declaration must not contain partial declaration '"
                                   << const_name(e) << "'");
        }
        for (level const & l : ls) {
            check_level(l);
        }
    }
    return instantiate_type_lparams(info, ls);
}

expr type_checker::infer_lambda(expr const & _e, bool infer_only) {
    flet<local_ctx> save_lctx(m_lctx, m_lctx);
    buffer<expr> fvars;
    expr e = _e;
    while (is_lambda(e)) {
        expr d    = instantiate_rev(binding_domain(e), fvars.size(), fvars.data());
        if (!infer_only) {
            ensure_sort_core(infer_type_core(d, infer_only), d);
        }
        /* Extend the local context only after `d` has been checked, as `infer_pi` does. */
        expr fvar = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(e), d, binding_info(e));
        fvars.push_back(fvar);
        e = binding_body(e);
    }
    expr r = infer_type_core(instantiate_rev(e, fvars.size(), fvars.data()), infer_only);
    r = cheap_beta_reduce(r);
    return m_lctx.mk_pi(fvars, r);
}

expr type_checker::infer_pi(expr const & _e, bool infer_only) {
    flet<local_ctx> save_lctx(m_lctx, m_lctx);
    buffer<expr> fvars;
    buffer<level> us;
    expr e = _e;
    while (is_pi(e)) {
        expr d  = instantiate_rev(binding_domain(e), fvars.size(), fvars.data());
        expr t1 = ensure_sort_core(infer_type_core(d, infer_only), d);
        us.push_back(sort_level(t1));
        expr fvar  = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(e), d, binding_info(e));
        fvars.push_back(fvar);
        e = binding_body(e);
    }
    e = instantiate_rev(e, fvars.size(), fvars.data());
    expr s  = ensure_sort_core(infer_type_core(e, infer_only), e);
    level r = sort_level(s);
    unsigned i = fvars.size();
    while (i > 0) {
        --i;
        r = mk_imax(us[i], r);
    }
    return mk_sort(r);
}

/* Returns `true` if `e` is of the form `eagerReduce _ _` */
static bool is_eager_reduce(expr const & e) {
    return is_const(get_app_fn(e), *g_eager_reduce) && get_app_num_args(e) == 2;
}

expr type_checker::infer_app(expr const & e, bool infer_only) {
    if (!infer_only) {
        expr f_type = ensure_pi_core(infer_type_core(app_fn(e), infer_only), e);
        expr a_type = infer_type_core(app_arg(e), infer_only);
        expr d_type = binding_domain(f_type);
        if (is_eager_reduce(app_arg(e))) {
            // If argument is of the form `eagerReduce`, set m_eager_reduction mode
            flet<bool> scope(m_eager_reduce, true);
            if (!is_def_eq(a_type, d_type)) {
                throw app_type_mismatch_exception(env(), m_lctx, e, f_type, a_type);
            }
        } else if (!is_def_eq(a_type, d_type)) {
            throw app_type_mismatch_exception(env(), m_lctx, e, f_type, a_type);
        }
        return instantiate(binding_body(f_type), app_arg(e));
    } else {
        buffer<expr> args;
        expr const & f = get_app_args(e, args);
        expr f_type    = infer_type_core(f, true);
        unsigned j        = 0;
        unsigned nargs    = args.size();
        for (unsigned i = 0; i < nargs; i++) {
            if (is_pi(f_type)) {
                f_type = binding_body(f_type);
            } else {
                f_type = instantiate_rev(f_type, i-j, args.data()+j);
                f_type = ensure_pi_core(f_type, e);
                f_type = binding_body(f_type);
                j = i;
            }
        }
        return instantiate_rev(f_type, nargs-j, args.data()+j);
    }
}

expr type_checker::infer_let(expr const & _e, bool infer_only) {
    flet<local_ctx> save_lctx(m_lctx, m_lctx);
    buffer<expr> fvars;
    expr e = _e;
    while (is_let(e)) {
        expr type = instantiate_rev(let_type(e), fvars.size(), fvars.data());
        expr val  = instantiate_rev(let_value(e), fvars.size(), fvars.data());
        if (!infer_only) {
            ensure_sort_core(infer_type_core(type, infer_only), type);
            expr val_type = infer_type_core(val, infer_only);
            if (!is_def_eq(val_type, type)) {
                throw def_type_mismatch_exception(env(), m_lctx, let_name(e), val_type, type);
            }
        }
        /* Extend the local context only after `type` and `val` have been checked, as `infer_pi` does. */
        expr fvar = m_lctx.mk_local_decl(m_st->m_ngen, let_name(e), type, val);
        fvars.push_back(fvar);
        e = let_body(e);
    }
    expr r = infer_type_core(instantiate_rev(e, fvars.size(), fvars.data()), infer_only);
    r = cheap_beta_reduce(r); // use `cheap_beta_reduce` (to try) to reduce number of dependencies
    return m_lctx.mk_pi(fvars, r, true);
}

/*
Store the projection index in `result`, and return `false` if it does not fit.
`nat::is_small` admits up to 63 bits, but projection indices are consumed as `unsigned`, so
without the upper bound `.proj S 2^32 c` would be silently truncated into `.proj S 0 c`.
*/
static bool to_proj_idx(nat const & idx, unsigned & result) {
    if (!idx.is_small())
        return false;
    size_t v = idx.get_small_value();
    if (v > std::numeric_limits<unsigned>::max())
        return false;
    result = static_cast<unsigned>(v);
    return true;
}

expr type_checker::infer_proj(expr const & e, bool infer_only) {
    expr type = whnf(infer_type_core(proj_expr(e), infer_only));
    unsigned idx;
    if (!to_proj_idx(proj_idx(e), idx))
        throw invalid_proj_exception(env(), m_lctx, e);
    buffer<expr> args;
    expr const & I = get_app_args(type, args);
    if (!is_constant(I))
        throw invalid_proj_exception(env(), m_lctx, e);
    name const & I_name  = const_name(I);
    if (I_name != proj_sname(e))
        throw invalid_proj_exception(env(), m_lctx, e);
    constant_info I_info = env().get(I_name);
    if (!I_info.is_inductive())
        throw invalid_proj_exception(env(), m_lctx, e);
    inductive_val I_val = I_info.to_inductive_val();
    if (length(I_val.get_cnstrs()) != 1 || args.size() != I_val.get_nparams() + I_val.get_nindices())
        throw invalid_proj_exception(env(), m_lctx, e);

    constant_info c_info = env().get(head(I_val.get_cnstrs()));
    expr r = instantiate_type_lparams(c_info, const_levels(I));
    for (unsigned i = 0; i < I_val.get_nparams(); i++) {
        lean_assert(i < args.size());
        r = whnf(r);
        if (!is_pi(r)) throw invalid_proj_exception(env(), m_lctx, e);
        r = instantiate(binding_body(r), args[i]);
    }
    bool is_prop_type = is_prop(type);
    for (unsigned i = 0; i < idx; i++) {
        r = whnf(r);
        if (!is_pi(r)) throw invalid_proj_exception(env(), m_lctx, e);
        if (has_loose_bvars(binding_body(r))) {
            if (is_prop_type && !is_prop(binding_domain(r)))
                throw invalid_proj_exception(env(), m_lctx, e);
            r = instantiate(binding_body(r), mk_proj(I_name, i, proj_expr(e)));
        } else {
            r = binding_body(r);
        }
    }
    r = whnf(r);
    if (!is_pi(r)) throw invalid_proj_exception(env(), m_lctx, e);
    r = binding_domain(r);
    if (is_prop_type && !is_prop(r))
        throw invalid_proj_exception(env(), m_lctx, e);
    return r;
}

static size_t nat_size_in_bytes(nat const & n) { return lean_nat_size_in_bytes(n.raw()); }

/* Throw a kernel exception when a `Nat` numeral is larger than `g_nat_max_size`.
   `num_bytes` is an upper bound on its size. */
static void check_nat_size(environment const & env, size_t num_bytes) {
    if (num_bytes > g_nat_max_size)
        throw kernel_exception(env, "the kernel refused a `Nat` numeral because its "
            "size exceeds the maximum; increase the LEAN_NAT_MAX_SIZE environment "
            "variable to allow it");
}

/* The runtime `Nat.pow` / `Nat.shiftLeft` require their second argument (the
   exponent / shift amount) to fit in `unsigned int`. Return it as a `size_t`, or
   throw a clean error instead of the runtime's `lean_internal_panic`. */
static size_t get_count_arg(environment const & env, nat const & count, char const * op) {
    if (count > static_cast<unsigned long>(UINT_MAX))
        throw kernel_exception(env, sstream() << "the kernel refused to evaluate `" << op
            << "` because its second argument does not fit in a 32-bit unsigned integer");
    return count.get_small_value();
}

expr type_checker::infer_lit(expr const & e) {
    // Bound the size of numerals entering the kernel (e.g. source literals), the
    // same limit `reduce_nat` enforces on the numerals it computes.
    if (is_nat_lit(e))
        check_nat_size(env(), nat_size_in_bytes(lit_value(e).get_nat()));
    return lit_type(lit_value(e));
}

/** \brief Return type of expression \c e, if \c infer_only is false, then it also check whether \c e is type correct or not.
    \pre closed(e) */
expr type_checker::infer_type_core(expr const & e, bool infer_only) {
    dcc_hb::frame hb_frame("infer", &e);
    if (has_loose_bvars(e))
        throw kernel_exception(env(), "type checker does not support loose bound variables, replace them with free variables before invoking it");

    scope_rec_depth guard;
    check_system("type checker", /* do_check_interrupted */ true);

    auto it = m_st->m_infer_type[infer_only].find(e);
    if (it != m_st->m_infer_type[infer_only].end())
        return it->second;

    expr r;
    switch (e.kind()) {
    case expr_kind::Lit:      r = infer_lit(e); break;
    case expr_kind::MData:    r = infer_type_core(mdata_expr(e), infer_only); break;
    case expr_kind::Proj:     r = infer_proj(e, infer_only); break;
    case expr_kind::FVar:     r = infer_fvar(e);  break;
    case expr_kind::MVar:     throw kernel_exception(env(), "kernel type checker does not support meta variables");
    case expr_kind::BVar:
        lean_unreachable();  // LCOV_EXCL_LINE
    case expr_kind::Sort:
        if (!infer_only) check_level(sort_level(e));
        r = mk_sort(mk_succ(sort_level(e)));
        break;
    case expr_kind::Const:    r = infer_constant(e, infer_only);       break;
    case expr_kind::Lambda:   r = infer_lambda(e, infer_only);         break;
    case expr_kind::Pi:       r = infer_pi(e, infer_only);             break;
    case expr_kind::App:      r = infer_app(e, infer_only);            break;
    case expr_kind::Let:      r = infer_let(e, infer_only);            break;
    }

    m_st->m_infer_type[infer_only].insert(mk_pair(e, r));
    return r;
}

expr type_checker::infer_type(expr const & e) {
    return infer_type_core(e, true);
}

expr type_checker::check(expr const & e, names const & lps) {
    flet<names const *> updt(m_lparams, &lps);
    return infer_type_core(e, false);
}

expr type_checker::check_ignore_undefined_universes(expr const & e) {
    flet<names const *> updt(m_lparams, nullptr);
    return infer_type_core(e, false);
}

expr type_checker::ensure_sort(expr const & e, expr const & s) {
    return ensure_sort_core(e, s);
}

expr type_checker::ensure_pi(expr const & e, expr const & s) {
    return ensure_pi_core(e, s);
}

/** \brief Return true iff \c e is a proposition */
bool type_checker::is_prop(expr const & e) {
    expr s = ensure_sort(infer_type(e));
    // The level must be tested for zero up to normalization: `imax 1 0` denotes `Prop` without
    // being syntactically `zero`. Comparing `s` against `Prop` syntactically instead would let
    // `infer_proj` extract non-proof data out of a proof, contradicting proof irrelevance.
    return normalizes_to_zero(sort_level(s));
}

/** \brief Apply normalizer extensions to \c e.
    If `cheap == true`, then we don't perform delta-reduction when reducing major premise. */
optional<expr> type_checker::reduce_recursor(expr const & e, bool cheap_rec, bool cheap_proj) {
    if (env().is_quot_initialized()) {
        if (optional<expr> r = quot_reduce_rec(e, [&](expr const & e) { return whnf(e); })) {
            return r;
        }
    }
    if (optional<expr> r = inductive_reduce_rec(env(), e,
                                                [&](expr const & e) { return cheap_rec ? whnf_core(e, cheap_rec, cheap_proj) : whnf(e); },
                                                [&](expr const & e) { return infer(e); },
                                                [&](expr const & e1, expr const & e2) { return is_def_eq(e1, e2); },
                                                [&](expr const & e) { return is_prop(e); })) {
        return r;
    }
    return none_expr();
}

expr type_checker::whnf_fvar(expr const & e, bool cheap_rec, bool cheap_proj) {
    if (optional<local_decl> decl = m_lctx.find_local_decl(e)) {
        if (optional<expr> const & v = decl->get_value()) {
            /* zeta-reduction */
            return whnf_core(*v, cheap_rec, cheap_proj);
        }
    }
    return e;
}

/* Auxiliary method for `reduce_proj` */
optional<expr> type_checker::reduce_proj_core(expr c, name const & sname, unsigned idx) {
    if (is_string_lit(c))
        c = whnf(string_lit_to_constructor(c));
    buffer<expr> args;
    expr const & mk = get_app_args(c, args);
    if (!is_constant(mk))
        return none_expr();
    constant_info mk_info = env().get(const_name(mk));
    if (!mk_info.is_constructor())
        return none_expr();
    constructor_val mk_val = mk_info.to_constructor_val();
    /* `sname` selects which structure's field layout `idx` refers to, so a constructor of any other
       inductive must not be projected. Only an ill-typed projection can reach this, since
       `infer_proj` rejects a `sname` that disagrees with the projected expression's type. */
    if (mk_val.get_induct() != sname)
        return none_expr();
    unsigned nparams = mk_val.get_nparams();
    if (nparams + idx < args.size())
        return some_expr(args[nparams + idx]);
    else
        return none_expr();
}

/* If `cheap == true`, then we don't perform delta-reduction when reducing major premise. */
optional<expr> type_checker::reduce_proj(expr const & e, bool cheap_rec, bool cheap_proj) {
    unsigned idx;
    if (!to_proj_idx(proj_idx(e), idx))
        return none_expr();
    expr c;
    static thread_local unsigned lb_projection_count = 0;
    bool lb_projection = dcc_lb_selected_root() && anatomy::current->id == 35 &&
        lb_projection_count++ < 4;
    if (lb_projection) {
        std::fprintf(stderr, "DCC_LB_PROJECTION request=reduce_proj cheapRec=%d cheapProj=%d structure=%s index=%u majorHead=%s\n",
            cheap_rec, cheap_proj, proj_sname(e).to_string().c_str(), idx,
            anatomy::head(proj_expr(e)).c_str());
        anatomy::capture_selected_expr(stderr, "DCC_LB_MAJOR_BEFORE", proj_expr(e));
    }
    bool lb_major_saved = dcc_lb_in_projection_major;
    if (lb_projection) dcc_lb_in_projection_major = true;
    if (cheap_proj)
        c = whnf_core(proj_expr(e), cheap_rec, cheap_proj);
    else
        c = whnf(proj_expr(e));
    dcc_lb_in_projection_major = lb_major_saved;
    if (lb_projection) {
        std::fprintf(stderr, "DCC_LB_PROJECTION majorAfterHead=%s\n", anatomy::head(c).c_str());
        anatomy::capture_selected_expr(stderr, "DCC_LB_MAJOR_AFTER", c);
    }
    return reduce_proj_core(c, proj_sname(e), idx);
}

static bool is_let_fvar(local_ctx const & lctx, expr const & e) {
    lean_assert(is_fvar(e));
    if (optional<local_decl> decl = lctx.find_local_decl(e)) {
        return static_cast<bool>(decl->get_value());
    } else {
        return false;
    }
}

/** \brief Weak head normal form core procedure. It does not perform delta reduction nor normalization extensions.
    If `cheap == true`, then we don't perform delta-reduction when reducing major premise of recursors and projections.
    We also do not cache results. */
expr type_checker::whnf_core(expr const & e, bool cheap_rec, bool cheap_proj) {
    dcc_hb::frame hb_frame("whnf", &e);
    anatomy::reduction anatomy_reduction;
    scope_rec_depth guard;
    check_system("type checker: whnf", /* do_check_interrupted */ true);

    // handle easy cases
    switch (e.kind()) {
    case expr_kind::BVar: case expr_kind::Sort:  case expr_kind::MVar:
    case expr_kind::Pi:   case expr_kind::Const: case expr_kind::Lambda:
    case expr_kind::Lit:
        return e;
    case expr_kind::MData:
        return whnf_core(mdata_expr(e), cheap_rec, cheap_proj);
    case expr_kind::FVar:
        if (is_let_fvar(m_lctx, e))
            break;
        else
            return e;
    case expr_kind::App: case expr_kind::Let:
    case expr_kind::Proj:
        break;
    }

    // check cache
    auto it = m_st->m_whnf_core.find(e);
    if (it != m_st->m_whnf_core.end())
        return it->second;

    // do the actual work
    expr r;
    switch (e.kind()) {
    case expr_kind::BVar:  case expr_kind::Sort:  case expr_kind::MVar:
    case expr_kind::Pi:    case expr_kind::Const: case expr_kind::Lambda:
    case expr_kind::Lit:   case expr_kind::MData:
        lean_unreachable(); // LCOV_EXCL_LINE
    case expr_kind::FVar:
        return whnf_fvar(e, cheap_rec, cheap_proj);
    case expr_kind::Proj: {
        if (auto m = reduce_proj(e, cheap_rec, cheap_proj)) {
            if (anatomy::current) ++anatomy::data.proj;
            r = whnf_core(*m, cheap_rec, cheap_proj);
        } else
            r = e;
        break;
    }
    case expr_kind::App: {
        buffer<expr> args;
        expr f0 = get_app_rev_args(e, args);
        expr f = whnf_core(f0, cheap_rec, cheap_proj);
        if (is_lambda(f)) {
            if (anatomy::current) ++anatomy::data.beta;
            unsigned m = 1;
            unsigned num_args = args.size();
            while (is_lambda(binding_body(f)) && m < num_args) {
                f = binding_body(f);
                m++;
            }
            lean_assert(m <= num_args);
            r = whnf_core(mk_rev_app(instantiate(binding_body(f), m, args.data() + (num_args - m)), num_args - m, args.data()),
                          cheap_rec, cheap_proj);
        } else if (f == f0) {
            if (auto r = reduce_recursor(e, cheap_rec, cheap_proj)) {
                if (anatomy::current) ++anatomy::data.iota;
                if (m_diag) {
                    auto f = get_app_fn(e);
                    if (is_constant(f))
                        m_diag->record_unfold(const_name(f));
                }
                /* iota-reduction and quotient reduction rules */
                return whnf_core(*r, cheap_rec, cheap_proj);
            } else {
                return e;
            }
        } else {
            r = whnf_core(mk_rev_app(f, args.size(), args.data()), cheap_rec, cheap_proj);
        }
        break;
    }
    case expr_kind::Let:
        if (anatomy::current) ++anatomy::data.zeta;
        r = whnf_core(instantiate(let_body(e), let_value(e)), cheap_rec, cheap_proj);
        break;
    }

    if (!cheap_rec && !cheap_proj) {
        m_st->m_whnf_core.insert(mk_pair(e, r));
    }
    return r;
}

/** \brief Return some definition \c d iff \c e is a target for delta-reduction, and the given definition is the one
    to be expanded. If \c is_delta succeeds, then \c unfold_definition will also succeed. */
optional<constant_info> type_checker::is_delta(expr const & e) const {
    expr const & f = get_app_fn(e);
    if (is_constant(f)) {
        if (optional<constant_info> info = env().find(const_name(f)))
            if (info->has_value() && length(const_levels(f)) == info->get_num_lparams())
                return info;
    }
    return none_constant_info();
}

optional<expr> type_checker::unfold_definition_core(expr const & e) {
    if (is_constant(e)) {
        if (auto d = is_delta(e)) {
            static thread_local unsigned lb_provider_count = 0;
            bool lb_curried = anatomy::current && anatomy::current->id == 35 &&
                d->get_name().to_string().find("curriedTensor") != std::string::npos;
            bool lb_provider = d->get_name().to_string().find(
                "monoidalCategoryOfMonoidalClosedBraidedCategory") != std::string::npos;
            if (dcc_lb_selected_root() && (lb_curried || (lb_provider && lb_provider_count++ < 8)))
                std::fprintf(stderr, "DCC_LB_UNFOLD call=%llu request=%s declaration=%s\n",
                    static_cast<unsigned long long>(anatomy::current->id),
                    dcc_lb_in_projection_major ? "projection-major-whnf" : "whnf-or-delta",
                    d->get_name().to_string().c_str());
            auto anatomy_start = anatomy::clock::now();
            if (anatomy::current) ++anatomy::data.delta_calls;
            auto anatomy_record = [&] {
                if (!anatomy::current) return;
                auto elapsed = std::chrono::duration_cast<anatomy::ns>(anatomy::clock::now() - anatomy_start).count();
                anatomy::data.delta_ns += elapsed;
                if (anatomy::mode() == 2) {
                    auto & p = anatomy::data.delta_heads[d->get_name().to_string()];
                    ++p.first;
                    p.second += elapsed;
                }
            };
            levels const & us = const_levels(e);
            unsigned len = length(us);
            if (m_diag) {
                m_diag->record_unfold(d->get_name());
            }
            if (len > 0) {
                auto it = m_st->m_unfold.find(e);
                if (it != m_st->m_unfold.end()) {
                    anatomy_record();
                    return some_expr(it->second);
                }
                expr result = instantiate_value_lparams(*d, us);
                m_st->m_unfold.insert(mk_pair(e, result));
                anatomy_record();
                return some_expr(result);
            } else {
                expr result = instantiate_value_lparams(*d, us);
                anatomy_record();
                return some_expr(result);
            }
        }
    }
    return none_expr();
}

/* Unfold head(e) if it is a constant */
optional<expr> type_checker::unfold_definition(expr const & e) {
    if (is_app(e)) {
        expr f0 = get_app_fn(e);
        if (auto f  = unfold_definition_core(f0)) {
            buffer<expr> args;
            get_app_rev_args(e, args);
            return some_expr(mk_rev_app(*f, args));
        } else {
            return none_expr();
        }
    } else {
        return unfold_definition_core(e);
    }
}

expr mk_bool_true();
expr mk_bool_false();

static expr * g_lean_reduce_bool = nullptr;
static expr * g_lean_reduce_nat = nullptr;

namespace ir {
object * run_boxed_kernel(environment const & env, options const & opts, name const & fn, unsigned n, object **args);
}

optional<expr> reduce_native(environment const & env, expr const & e) {
    if (!is_app(e)) return none_expr();
    expr const & arg = app_arg(e);
    if (!is_constant(arg)) return none_expr();
    if (app_fn(e) == *g_lean_reduce_bool) {
        object * r = ir::run_boxed_kernel(env, options(), const_name(arg), 0, nullptr);
        if (!lean_is_scalar(r)) {
            lean_dec_ref(r);
            throw kernel_exception(env, "type checker failure, unexpected result value for 'Lean.reduceBool'");
        }
        return lean_unbox(r) == 0 ? some_expr(mk_bool_false()) : some_expr(mk_bool_true());
    }
    if (app_fn(e) == *g_lean_reduce_nat) {
        object * r = ir::run_boxed_kernel(env, options(), const_name(arg), 0, nullptr);
        if (lean_is_scalar(r) || lean_is_mpz(r)) {
            return some_expr(mk_lit(literal(nat(r))));
        } else {
            throw kernel_exception(env, "type checker failure, unexpected result value for 'Lean.reduceNat'");
        }
    }
    return none_expr();
}

static inline bool is_nat_lit_ext(expr const & e) { return e == *g_nat_zero || is_nat_lit(e); }
static inline nat get_nat_val(expr const & e) {
    lean_assert(is_nat_lit_ext(e));
    if (e == *g_nat_zero) return nat((unsigned)0);
    return lit_value(e).get_nat();
}

template<typename F> optional<expr> type_checker::reduce_bin_nat_op(F const & f, expr const & e, bool check_size) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    nat v1 = get_nat_val(arg1);
    nat v2 = get_nat_val(arg2);
    nat r(f(v1.raw(), v2.raw()));
    // `add`/`sub`/`mul` can accumulate large numerals in a recursor loop. Their
    // operands are already bounded, so computing `r` is cheap; reject once the
    // result itself exceeds the size limit.
    if (check_size)
        check_nat_size(env(), nat_size_in_bytes(r));
    return some_expr(mk_lit(literal(r)));
}

optional<expr> type_checker::reduce_pow(expr const & e) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    nat base = get_nat_val(arg1);
    nat exp  = get_nat_val(arg2);
    size_t k = get_count_arg(env(), exp, "Nat.pow");
    // `base^exp` has at most `size(base) * k` bytes (`base <= 1` yields `0`/`1`).
    // Compare via division to avoid overflowing the product.
    if (base > nat(1) && k != 0 && nat_size_in_bytes(base) > g_nat_max_size / k)
        throw kernel_exception(env(), "the kernel refused to evaluate `Nat.pow` because "
            "the result would exceed the maximum numeral size; increase the "
            "LEAN_NAT_MAX_SIZE environment variable to allow it");
    return some_expr(mk_lit(literal(nat(nat_pow(base.raw(), exp.raw())))));
}

optional<expr> type_checker::reduce_shiftLeft(expr const & e) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    nat v = get_nat_val(arg1); // value being shifted
    nat shift = get_nat_val(arg2); // shift amount, in bits
    // `v <<< shift = v * 2^shift` has about `size(v) + shift/8` bytes; `0 <<< _ = 0`.
    if (!v.is_zero()) {
        size_t k = get_count_arg(env(), shift, "Nat.shiftLeft");
        check_nat_size(env(), nat_size_in_bytes(v) + k / 8 + 1);
    }
    return some_expr(mk_lit(literal(nat(lean_nat_shiftl(v.raw(), shift.raw())))));
}

template<typename F> optional<expr> type_checker::reduce_bin_nat_pred(F const & f, expr const & e) {
    expr arg1 = whnf(app_arg(app_fn(e)));
    if (!is_nat_lit_ext(arg1)) return none_expr();
    expr arg2 = whnf(app_arg(e));
    if (!is_nat_lit_ext(arg2)) return none_expr();
    nat v1 = get_nat_val(arg1);
    nat v2 = get_nat_val(arg2);
    return f(v1.raw(), v2.raw()) ? some_expr(mk_bool_true()) : some_expr(mk_bool_false());
}

optional<expr> type_checker::reduce_nat(expr const & e) {
    unsigned nargs = get_app_num_args(e);
    if (nargs == 1) {
        expr const & f = app_fn(e);
        if (f == *g_nat_succ) {
            expr arg = whnf(app_arg(e));
            if (!is_nat_lit_ext(arg)) return none_expr();
            nat v = get_nat_val(arg);
            v = v + nat(1);
            check_nat_size(env(), nat_size_in_bytes(v));
            return some_expr(mk_lit(literal(v)));
        }
    } else if (nargs == 2) {
        expr const & f = app_fn(app_fn(e));
        if (!is_constant(f)) return none_expr();
        if (f == *g_nat_add) return reduce_bin_nat_op(nat_add, e, /* check_size */ true);
        if (f == *g_nat_sub) return reduce_bin_nat_op(nat_sub, e, /* check_size */ true);
        if (f == *g_nat_mul) return reduce_bin_nat_op(nat_mul, e, /* check_size */ true);
        if (f == *g_nat_pow) return reduce_pow(e);
        if (f == *g_nat_gcd) return reduce_bin_nat_op(nat_gcd, e);
        if (f == *g_nat_mod) return reduce_bin_nat_op(nat_mod, e);
        if (f == *g_nat_div) return reduce_bin_nat_op(nat_div, e);
        if (f == *g_nat_beq) return reduce_bin_nat_pred(nat_eq, e);
        if (f == *g_nat_ble) return reduce_bin_nat_pred(nat_le, e);
        if (f == *g_nat_land) return reduce_bin_nat_op(nat_land, e);
        if (f == *g_nat_lor)  return reduce_bin_nat_op(nat_lor, e);
        if (f == *g_nat_xor)  return reduce_bin_nat_op(nat_lxor, e);
        if (f == *g_nat_shiftLeft) return reduce_shiftLeft(e);
        if (f == *g_nat_shiftRight) return reduce_bin_nat_op(lean_nat_shiftr, e);
    }
    return none_expr();
}

/** \brief Put expression \c t in weak head normal form */
expr type_checker::whnf(expr const & e) {
    anatomy::reduction anatomy_reduction;
    // Do not cache easy cases
    switch (e.kind()) {
    case expr_kind::BVar:  case expr_kind::Sort: case expr_kind::MVar: case expr_kind::Pi:
    case expr_kind::Lit:
        return e;
    case expr_kind::MData:
        return whnf(mdata_expr(e));
    case expr_kind::FVar:
        if (is_let_fvar(m_lctx, e))
            break;
        else
            return e;
    case expr_kind::Lambda: case expr_kind::App:
    case expr_kind::Const:  case expr_kind::Let: case expr_kind::Proj:
        break;
    }

    // check cache
    auto it = m_st->m_whnf.find(e);
    if (it != m_st->m_whnf.end())
        return it->second;

    expr t = e;
    while (true) {
        expr t1 = whnf_core(t);
        if (auto v = reduce_native(env(), t1)) {
            m_st->m_whnf.insert(mk_pair(e, *v));
            return *v;
        } else if (auto v = reduce_nat(t1)) {
            m_st->m_whnf.insert(mk_pair(e, *v));
            return *v;
        } else if (auto next_t = unfold_definition(t1)) {
            t = *next_t;
        } else {
            auto r = t1;
            m_st->m_whnf.insert(mk_pair(e, r));
            return r;
        }
    }
}

/** \brief Given lambda/Pi expressions \c t and \c s, return true iff \c t is def eq to \c s.

        t and s are definitionally equal
           iff
        domain(t) is definitionally equal to domain(s)
        and
        body(t) is definitionally equal to body(s) */
bool type_checker::is_def_eq_binding(expr t, expr s) {
    lean_assert(t.kind() == s.kind());
    lean_assert(is_binding(t));
    flet<local_ctx> save_lctx(m_lctx, m_lctx);
    expr_kind k = t.kind();
    buffer<expr> subst;
    do {
        optional<expr> var_s_type;
        if (binding_domain(t) != binding_domain(s)) {
            auto inst_start = anatomy::clock::now();
            var_s_type = instantiate_rev(binding_domain(s), subst.size(), subst.data());
            expr var_t_type = instantiate_rev(binding_domain(t), subst.size(), subst.data());
            if (anatomy::current) {
                anatomy::data.instantiations += 2;
                anatomy::data.instantiation_ns += std::chrono::duration_cast<anatomy::ns>(anatomy::clock::now() - inst_start).count();
            }
            {
                anatomy::path_scope path("binder_domain", subst.size(), 1, anatomy::Quick);
                if (!is_def_eq(var_t_type, *var_s_type)) return false;
            }
            if (anatomy::current) ++anatomy::data.pi_domains;
        }
        if (has_loose_bvars(binding_body(t)) || has_loose_bvars(binding_body(s))) {
            // free variable is used inside t or s
            if (!var_s_type)
                var_s_type = instantiate_rev(binding_domain(s), subst.size(), subst.data());
            subst.push_back(m_lctx.mk_local_decl(m_st->m_ngen, binding_name(s), *var_s_type, binding_info(s)));
        } else {
            subst.push_back(*g_dont_care); // don't care
        }
        t = binding_body(t);
        s = binding_body(s);
    } while (t.kind() == k && s.kind() == k);
    auto inst_start = anatomy::clock::now();
    expr body_t = instantiate_rev(t, subst.size(), subst.data());
    expr body_s = instantiate_rev(s, subst.size(), subst.data());
    if (anatomy::current) {
        anatomy::data.instantiations += 2;
        anatomy::data.instantiation_ns += std::chrono::duration_cast<anatomy::ns>(anatomy::clock::now() - inst_start).count();
    }
    anatomy::path_scope path("binder_body", subst.size(), 1, anatomy::Quick);
    return is_def_eq(body_t, body_s);
}

bool type_checker::is_def_eq(level const & l1, level const & l2) {
    if (is_equivalent(l1, l2)) {
        return true;
    } else {
        return false;
    }
}

bool type_checker::is_def_eq(levels const & ls1, levels const & ls2) {
    if (is_nil(ls1) && is_nil(ls2)) {
        return true;
    } else if (!is_nil(ls1) && !is_nil(ls2)) {
        return
            is_def_eq(head(ls1), head(ls2)) &&
            is_def_eq(tail(ls1), tail(ls2));
    } else {
        return false;
    }
}

/** \brief This is an auxiliary method for is_def_eq. It handles the "easy cases". */
lbool type_checker::quick_is_def_eq(expr const & t, expr const & s) {
    /* Cheap structural check plus the positive `is_def_eq` cache. */
    if (t == s || succeeded_before(t, s))
        return l_true;
    if (t.kind() == s.kind()) {
        switch (t.kind()) {
        case expr_kind::Lambda: case expr_kind::Pi:
            return to_lbool(is_def_eq_binding(t, s));
        case expr_kind::Sort:
            return to_lbool(is_def_eq(sort_level(t), sort_level(s)));
        case expr_kind::MData:
            return to_lbool(is_def_eq(mdata_expr(t), mdata_expr(s)));
        case expr_kind::MVar:
            lean_unreachable(); // LCOV_EXCL_LINE
        case expr_kind::BVar:   case expr_kind::FVar: case expr_kind::App:
        case expr_kind::Const:  case expr_kind::Let:
        case expr_kind::Proj:
            // We do not handle these cases in this method.
            break;
        case expr_kind::Lit:
            return to_lbool(lit_value(t) == lit_value(s));
        }
    }
    return l_undef; // This is not an "easy case"
}

/** \brief Return true if arguments of \c t are definitionally equal to arguments of \c s.
    This method is used to implement an optimization in the method \c is_def_eq. */
bool type_checker::is_def_eq_args(expr t, expr s) {
    unsigned i = get_app_num_args(t);
    while (is_app(t) && is_app(s)) {
        {
            anatomy::path_scope path("argument", i ? --i : 0, 0, anatomy::Delta);
            if (!is_def_eq(app_arg(t), app_arg(s))) return false;
        }
        t = app_fn(t);
        s = app_fn(s);
    }
    return !is_app(t) && !is_app(s);
}

/** \brief Try to solve (fun (x : A), B) =?= s by trying eta-expansion on s */
bool type_checker::try_eta_expansion_core(expr const & t, expr const & s) {
    if (is_lambda(t) && !is_lambda(s)) {
        expr s_type = whnf(infer_type(s));
        if (!is_pi(s_type))
            return false;
        expr new_s  = mk_lambda(binding_name(s_type), binding_domain(s_type), mk_app(s, mk_bvar(0)), binding_info(s_type));
        anatomy::path_scope path("eta", 0, anatomy::Eta);
        if (!is_def_eq(t, new_s))
            return false;
        return true;
    } else {
        return false;
    }
}

/** \brief check whether \c s is of the form <tt>mk t.1 ... t.n</tt> */
bool type_checker::try_eta_struct_core(expr const & t, expr const & s) {
    expr f = get_app_fn(s);
    if (!is_constant(f)) return false;
    constant_info f_info = env().get(const_name(f));
    if (!f_info.is_constructor()) return false;
    constructor_val f_val = f_info.to_constructor_val();
    if (get_app_num_args(s) != f_val.get_nparams() + f_val.get_nfields()) return false;
    if (!is_non_rec_structure(env(), f_val.get_induct())) return false;
    {
        anatomy::path_scope path("field-type", 0, anatomy::EtaStructure);
        if (!is_def_eq(infer_type(t), infer_type(s))) return false;
    }
    buffer<expr> s_args;
    get_app_args(s, s_args);
    for (unsigned i = f_val.get_nparams(); i < s_args.size(); i++) {
        expr proj = mk_proj(f_val.get_induct(), i - f_val.get_nparams(), t);
        anatomy::path_scope path("field", i - f_val.get_nparams(), 0, anatomy::EtaStructure);
        if (!is_def_eq(proj, s_args[i])) return false;
    }
    return true;
}

/** \brief Return true if \c t and \c s are definitionally equal because they are applications of the form
    <tt>(f a_1 ... a_n)</tt> <tt>(g b_1 ... b_n)</tt>, and \c f and \c g are definitionally equal, and
    \c a_i and \c b_i are also definitionally equal for every 1 <= i <= n.
    Return false otherwise. */
bool type_checker::is_def_eq_app(expr const & t, expr const & s) {
    if (anatomy::current) ++anatomy::data.app_attempts;
    if (is_app(t) && is_app(s)) {
        buffer<expr> t_args;
        buffer<expr> s_args;
        expr t_fn = get_app_args(t, t_args);
        expr s_fn = get_app_args(s, s_args);
        anatomy::path_scope fn_path("function", 0, anatomy::Application);
        if (is_def_eq(t_fn, s_fn) && t_args.size() == s_args.size()) {
            unsigned i = 0;
            for (; i < t_args.size(); i++) {
                anatomy::path_scope path("argument", i, 0, anatomy::Application);
                if (!is_def_eq(t_args[i], s_args[i]))
                    break;
            }
            if (i == t_args.size())
                return true;
        }
    }
    return false;
}

/** \brief Return true if \c t and \c s are definitionally equal due to proof irrelevant.
    Return false otherwise. */
lbool type_checker::is_def_eq_proof_irrel(expr const & t, expr const & s) {
    if (anatomy::current) ++anatomy::data.proof_attempts;
    // Proof irrelevance support for Prop (aka Type.{0})
    expr t_type = infer_type(t);
    if (!is_prop(t_type))
        return l_undef;
    if (anatomy::current) ++anatomy::data.proof_prop;
    expr s_type = infer_type(s);
    auto anatomy_start = anatomy::clock::now();
    anatomy::prop_frame anatomy_prop(t_type, s_type, t, s);
    anatomy::path_scope path("proposition_type", 2, anatomy::Proof);
    bool result = is_def_eq(t_type, s_type);
    if (anatomy::current)
        anatomy::data.proof_prop_ns += std::chrono::duration_cast<anatomy::ns>(anatomy::clock::now() - anatomy_start).count();
    return to_lbool(result);
}

bool type_checker::failed_before(expr const & t, expr const & s) const {
    bool found;
    if (hash(t) < hash(s)) {
        found = m_st->m_failure.find(mk_pair(t, s)) != m_st->m_failure.end();
    } else if (hash(t) > hash(s)) {
        found = m_st->m_failure.find(mk_pair(s, t)) != m_st->m_failure.end();
    } else {
        found =
            m_st->m_failure.find(mk_pair(t, s)) != m_st->m_failure.end() ||
            m_st->m_failure.find(mk_pair(s, t)) != m_st->m_failure.end();
    }
    if (anatomy::current)
        ++(found ? anatomy::data.cache_failure : anatomy::data.cache_failure_miss);
    return found;
}

void type_checker::cache_failure(expr const & t, expr const & s) {
    if (hash(t) <= hash(s))
        m_st->m_failure.insert(mk_pair(t, s));
    else
        m_st->m_failure.insert(mk_pair(s, t));
}

bool type_checker::succeeded_before(expr const & t, expr const & s) const {
    bool found;
    if (hash(t) < hash(s)) {
        found = m_st->m_success.find(mk_pair(t, s)) != m_st->m_success.end();
    } else if (hash(t) > hash(s)) {
        found = m_st->m_success.find(mk_pair(s, t)) != m_st->m_success.end();
    } else {
        found =
            m_st->m_success.find(mk_pair(t, s)) != m_st->m_success.end() ||
            m_st->m_success.find(mk_pair(s, t)) != m_st->m_success.end();
    }
    if (anatomy::current)
        ++(found ? anatomy::data.cache_success : anatomy::data.cache_success_miss);
    return found;
}

void type_checker::cache_success(expr const & t, expr const & s) {
    if (hash(t) <= hash(s))
        m_st->m_success.insert(mk_pair(t, s));
    else
        m_st->m_success.insert(mk_pair(s, t));
}

/**
\brief Return `some e'` if `e` is of the form `s.<idx> ...` where `s.<idx>` represents a projection,
and `e` can be reduced using `whnf_core`.
*/
optional<expr> type_checker::try_unfold_proj_app(expr const & e) {
    expr const & f = get_app_fn(e);
    if (is_proj(f)) {
        expr e_new = whnf_core(e);
        return e_new != e ? optional<expr>(e_new) : none_expr();
    }
    return none_expr();
}

/** \brief Perform one lazy delta-reduction step.
     Return
     - l_true if t_n and s_n are definitionally equal.
     - l_false if they are not definitionally equal.
     - l_undef it the step did not manage to establish whether they are definitionally equal or not.

     \remark t_n, s_n and cs are updated. */
auto type_checker::lazy_delta_reduction_step(expr & t_n, expr & s_n) -> reduction_status {
    auto d_t = is_delta(t_n);
    auto d_s = is_delta(s_n);
    bool ns_decision = ((std::getenv("DCC_NS_DECISION_LOG") && anatomy::current &&
        anatomy::current->depth <= 6 &&
        (anatomy::head(anatomy::current->left).find("Diagram") != std::string::npos ||
         anatomy::head(anatomy::current->right).find("Diagram") != std::string::npos)) ||
        (dcc_lb_selected_root() && anatomy::current->depth <= 5));
    auto ns_hint = [](optional<constant_info> const & d) -> std::string {
        if (!d) return "none";
        auto const & h = d->get_hints();
        if (h.is_regular()) return "regular:" + std::to_string(h.get_height());
        return h.is_abbrev() ? "abbrev" : "opaque";
    };
    if (ns_decision)
        std::fprintf(stderr,
            "DCC_NS_DELTA call=%llu depth=%u beforeLeft=%s beforeRight=%s leftHint=%s rightHint=%s sameCandidate=%s hintCompare=%d\n",
            static_cast<unsigned long long>(anatomy::current->id), anatomy::current->depth,
            anatomy::head(t_n).c_str(), anatomy::head(s_n).c_str(),
            ns_hint(d_t).c_str(), ns_hint(d_s).c_str(),
            d_t && d_s && is_eqp(*d_t, *d_s) ? "true" : "false",
            d_t && d_s ? compare(d_t->get_hints(), d_s->get_hints()) : 99);
    if (!d_t && !d_s) {
        if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=neither status=unknown\n");
        return reduction_status::DefUnknown;
    } else if (d_t && !d_s) {
        /* If `s_n` is a projection application, we try to unfold it instead.
           We added this extra test to address a performance issue at defeq tests such as
           ```lean
           expensive_term =?= instFoo.1 a
           ```
           Without this check, we would keep lazy unfolding `expensive_term` (e.g., it contains function
           defined using well-founded recursion).
        */
        if (auto s_n_new = try_unfold_proj_app(s_n)) {
            s_n = *s_n_new;
            if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=right_projection\n");
        } else {
            t_n = whnf_core(*unfold_definition(t_n), false, true);
            if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=left_delta\n");
        }
    } else if (!d_t && d_s) {
        /* If `t_n` is a projection application, we try to unfold it instead. See comment above. */
        if (auto t_n_new = try_unfold_proj_app(t_n)) {
            t_n = *t_n_new;
            if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=left_projection\n");
        } else {
            s_n = whnf_core(*unfold_definition(s_n), false, true);
            if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=right_delta\n");
        }
    } else {
        int c = compare(d_t->get_hints(), d_s->get_hints());
        if (c < 0) {
            t_n = whnf_core(*unfold_definition(t_n), false, true);
            if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=left_delta\n");
        } else if (c > 0) {
            s_n = whnf_core(*unfold_definition(s_n), false, true);
            if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=right_delta\n");
        } else {
            if (is_app(t_n) && is_app(s_n) && is_eqp(*d_t, *d_s) && d_t->get_hints().is_regular()) {
                // Optimization:
                // We try to check if their arguments are definitionally equal.
                // If they are, then t_n and s_n must be definitionally equal, and we can
                // skip the delta-reduction step.
                if (!failed_before(t_n, s_n)) {
                    anatomy::path_scope path("lazy_delta", 0, anatomy::Delta);
                    if (is_def_eq(const_levels(get_app_fn(t_n)), const_levels(get_app_fn(s_n))) &&
                        is_def_eq_args(t_n, s_n)) {
                        if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=argument_compare status=equal\n");
                        return reduction_status::DefEqual;
                    } else {
                        if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=argument_compare status=failed\n");
                        cache_failure(t_n, s_n);
                    }
                }
            }
            t_n = whnf_core(*unfold_definition(t_n), false, true);
            s_n = whnf_core(*unfold_definition(s_n), false, true);
            if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA action=both_delta\n");
        }
    }
    if (ns_decision)
        std::fprintf(stderr, "DCC_NS_DELTA afterLeft=%s afterRight=%s postStructural=%s\n",
            anatomy::head(t_n).c_str(), anatomy::head(s_n).c_str(),
            t_n == s_n ? "true" : "false");
    switch (quick_is_def_eq(t_n, s_n)) {
    case l_true:
        if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA status=quick_equal\n");
        return reduction_status::DefEqual;
    case l_false:
        if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA status=quick_diff\n");
        return reduction_status::DefDiff;
    case l_undef:
        if (ns_decision) std::fprintf(stderr, "DCC_NS_DELTA status=continue\n");
        return reduction_status::Continue;
    }
    lean_unreachable();
}

inline bool is_nat_zero(expr const & t) {
    return t == *g_nat_zero || (is_nat_lit(t) && lit_value(t).is_zero());
}

inline optional<expr> is_nat_succ(expr const & t) {
    if (is_nat_lit(t)) {
        nat val = lit_value(t).get_nat();
        if (!val.is_zero()) {
            return some_expr(mk_lit(literal(val - nat(1))));
        }
    }

    if (get_app_fn(t) == *g_nat_succ && get_app_num_args(t) == 1) {
        return some_expr(app_arg(t));
    }
    return none_expr();
}

lbool type_checker::is_def_eq_offset(expr const & t, expr const & s) {
    if (is_nat_zero(t) && is_nat_zero(s))
        return l_true;
    optional<expr> pred_t = is_nat_succ(t);
    optional<expr> pred_s = is_nat_succ(s);
    if (pred_t && pred_s) {
        anatomy::path_scope path("lazy_delta", 0, anatomy::Delta);
        return to_lbool(is_def_eq_core(*pred_t, *pred_s));
    }
    return l_undef;
}

/** \remark t_n, s_n are updated. */
lbool type_checker::lazy_delta_reduction(expr & t_n, expr & s_n) {
    while (true) {
        lbool r = is_def_eq_offset(t_n, s_n);
        if (r != l_undef) return r;

        if ((!has_fvar(t_n) && !has_fvar(s_n)) || m_eager_reduce) {
            if (auto t_v = reduce_nat(t_n)) {
                anatomy::path_scope path("lazy_delta", 0, anatomy::Delta);
                return to_lbool(is_def_eq_core(*t_v, s_n));
            } else if (auto s_v = reduce_nat(s_n)) {
                anatomy::path_scope path("lazy_delta", 1, anatomy::Delta);
                return to_lbool(is_def_eq_core(t_n, *s_v));
            }
        }

        if (auto t_v = reduce_native(env(), t_n)) {
            return to_lbool(is_def_eq_core(*t_v, s_n));
        } else if (auto s_v = reduce_native(env(), s_n)) {
            return to_lbool(is_def_eq_core(t_n, *s_v));
        }

        switch (lazy_delta_reduction_step(t_n, s_n)) {
        case reduction_status::Continue:   break;
        case reduction_status::DefUnknown: return l_undef;
        case reduction_status::DefEqual:   return l_true;
        case reduction_status::DefDiff:    return l_false;
        }
    }
}

/*
Auxiliary method for checking `t_n.idx =?= s_n.idx`.
It lazily unfolds `t_n` and `s_n`.
Recall that the simpler approach used at `Meta.ExprDefEq` cannot be used in the
kernel since it does not have access to reducibility annotations.
The approach used here is more complicated, but it is also more powerful.
*/
bool type_checker::lazy_delta_proj_reduction(expr & t_n, expr & s_n, name const & sname, nat const & idx) {
    while (true) {
        switch (lazy_delta_reduction_step(t_n, s_n)) {
        case reduction_status::Continue:   break;
        case reduction_status::DefEqual:   return true;
        case reduction_status::DefUnknown:
        case reduction_status::DefDiff:
            unsigned i;
            if (to_proj_idx(idx, i)) {
                if (auto t = reduce_proj_core(t_n, sname, i)) {
                if (auto s = reduce_proj_core(s_n, sname, i)) {
                    anatomy::path_scope path("projection", i, 0, anatomy::Projection);
                    return is_def_eq_core(*t, *s);
                }}
            }
            anatomy::path_scope path("projection", 0, 0, anatomy::Projection);
            return is_def_eq_core(t_n, s_n);
        }
    }
}


static expr * g_string_mk = nullptr;

lbool type_checker::try_string_lit_expansion_core(expr const & t, expr const & s) {
    if (is_string_lit(t) && is_app(s) && app_fn(s) == *g_string_mk) {
        anatomy::path_scope path("fallback", 0, anatomy::StringExpansion);
        return to_lbool(is_def_eq_core(whnf(string_lit_to_constructor(t)), s));
    }
    return l_undef;
}

lbool type_checker::try_string_lit_expansion(expr const & t, expr const & s) {
    lbool r = try_string_lit_expansion_core(t, s);
    if (r != l_undef) return r;
    return try_string_lit_expansion_core(s, t);
}

/* Return `true` if the types of the given expressions is an inductive datatype with an inductive datatype with a single constructor with no fields. */
bool type_checker::is_def_eq_unit_like(expr const & t, expr const & s) {
    expr t_type = whnf(infer_type(t));
    expr I = get_app_fn(t_type);
    if (!is_constant(I) || !is_non_rec_structure(env(), const_name(I)))
        return false;
    name ctor_name = head(env().get(const_name(I)).to_inductive_val().get_cnstrs());
    constructor_val ctor_val = env().get(ctor_name).to_constructor_val();
    if (ctor_val.get_nfields() != 0)
        return false;
    anatomy::path_scope path("fallback", 0, anatomy::UnitLike);
    return is_def_eq_core(t_type, infer_type(s));
}

bool type_checker::is_def_eq_core(expr const & t, expr const & s) {
    anatomy::comparison anatomy_scope(t, s);
    bool const lb_prefix = dcc_lb_selected_root() && anatomy_scope.id <= 60;
    if (lb_prefix) {
        std::fprintf(stderr, "DCC_LB_CORE call=%llu parent=%llu depth=%u left=%s right=%s leftHash=%llu rightHash=%llu structural=%s\n",
            static_cast<unsigned long long>(anatomy_scope.id),
            static_cast<unsigned long long>(anatomy_scope.parent ? anatomy_scope.parent->id : 0),
            anatomy_scope.depth, anatomy::head(t).c_str(), anatomy::head(s).c_str(),
            static_cast<unsigned long long>(anatomy_scope.left_hash),
            static_cast<unsigned long long>(anatomy_scope.right_hash), t == s ? "true" : "false");
        if ((anatomy_scope.id == 35 || anatomy_scope.id == 36) && std::getenv("DCC_HB_SELECTED"))
            dcc_hb_capture_selected(anatomy_scope, m_lctx, "lb_prefix_entry");
    }
    static thread_local uint64_t pt_final_root = 0;
    char const * ns_final_hash = std::getenv("DCC_NS_FINAL_HASH");
    char const * ns_replay_hash = std::getenv("DCC_NS_REPLAY_HASH");
    if (!anatomy_scope.parent &&
        ((dcc_hb_target_active() &&
          (ns_final_hash ? std::to_string(anatomy_scope.right_hash) == ns_final_hash :
           anatomy_scope.right_hash == 2936456747)) ||
         (ns_replay_hash && std::to_string(anatomy_scope.right_hash) == ns_replay_hash)))
        pt_final_root = anatomy::root_id();
    bool const pt_final = (dcc_hb_target_active() || ns_replay_hash) &&
        pt_final_root == anatomy::root_id();
    if (pt_final &&
        anatomy_scope.depth <= 11 && anatomy_scope.id <= 1000000) {
        if (char const * path = std::getenv("DCC_PT_PATH_LOG")) {
            if (!dcc_hb::pt_path_stream) {
                std::string command = "zstd -q -T1 -c > '";
                command += path;
                command += "'";
                dcc_hb::pt_path_stream = popen(command.c_str(), "w");
                if (dcc_hb::pt_path_stream)
                    std::fprintf(dcc_hb::pt_path_stream,
                        "call\tparent\tdepth\tleftHead\trightHead\tleftHash\trightHash\tchildKind\tchildIndex\treducedSide\texposed\tcontext\n");
            }
            if (FILE * f = dcc_hb::pt_path_stream)
                std::fprintf(f, "%llu\t%llu\t%u\t%s\t%s\t%llu\t%llu\t%s\t%u\t%s\t%s\t%llu\n",
                    static_cast<unsigned long long>(anatomy_scope.id),
                    static_cast<unsigned long long>(anatomy_scope.parent ? anatomy_scope.parent->id : 0),
                    anatomy_scope.depth, anatomy::head(t).c_str(), anatomy::head(s).c_str(),
                    static_cast<unsigned long long>(anatomy_scope.left_hash),
                    static_cast<unsigned long long>(anatomy_scope.right_hash),
                    anatomy_scope.child_kind.c_str(), anatomy_scope.child_index,
                    anatomy_scope.reduced_side.c_str(), anatomy_scope.exposed_definition.c_str(),
                    static_cast<unsigned long long>(anatomy::mprwe_fingerprint(t, s, anatomy_scope.category)));
        }
    }
    if (pt_final &&
        std::getenv("DCC_PT_BASELINE_CAPTURE") &&
        (anatomy_scope.id == 24 || anatomy_scope.id == 34 || anatomy_scope.id == 35 ||
         anatomy_scope.id == 36 || anatomy_scope.id == 42 || anatomy_scope.id == 44 ||
         anatomy_scope.id == 45 || anatomy_scope.id == 46 || anatomy_scope.id == 47 ||
         anatomy_scope.id == 197547 || anatomy_scope.id == 197548))
        dcc_hb_capture_selected(anatomy_scope, m_lctx, "root_chain");
    static thread_local bool pt_functor_captured = false;
    static thread_local uint64_t pt_functor_id = 0;
    bool const pt_functor_candidate = pt_final &&
        anatomy_scope.parent && anatomy_scope.parent->parent &&
        anatomy::head(anatomy_scope.parent->left) == "CategoryTheory.Functor.obj" &&
        anatomy::head(anatomy_scope.parent->parent->left) == "CategoryTheory.Functor.proj" &&
        anatomy::head(t) == "CategoryTheory.Functor.mk" &&
        anatomy::head(s) == "CategoryTheory.Functor.mk";
    if (pt_functor_candidate && !pt_functor_id)
        pt_functor_id = anatomy_scope.id;
    if (pt_functor_candidate && std::getenv("DCC_PT_FUNCTOR_CAPTURE") && !pt_functor_captured) {
        pt_functor_captured = true;
        dcc_hb_capture_selected(anatomy_scope, m_lctx, "control_functor");
    }
    bool const pt_direct_field = pt_final && pt_functor_id && anatomy_scope.parent &&
        anatomy_scope.parent->id == pt_functor_id;
    bool pt_comp_descendant = false;
    if (pt_final && pt_functor_id &&
        anatomy::head(t) == "CategoryTheory.CategoryStruct.comp" &&
        anatomy::head(s) == "CategoryTheory.CategoryStruct.comp") {
        for (auto const * ancestor = anatomy_scope.parent; ancestor; ancestor = ancestor->parent) {
            if (ancestor->id == pt_functor_id) {
                pt_comp_descendant = true;
                break;
            }
        }
    }
    struct pt_region_guard {
        anatomy::comparison const & call;
        size_t start;
        bool pair, direct, comp;
        pt_region_guard(anatomy::comparison const & c, bool p, bool d, bool cc):
            call(c), start(get_kernel_heartbeat()), pair(p), direct(d), comp(cc) {}
        ~pt_region_guard() {
            if (!pair && !direct && !comp) return;
            size_t end = get_kernel_heartbeat();
            size_t delta = end >= start ? end - start : 0;
            if (comp && delta < 1000000) return;
            std::fprintf(stderr,
                "DCC_PT_REGION kind=%s call=%llu parent=%llu left=%s right=%s leftHash=%llu rightHash=%llu childKind=%s childIndex=%u structural=%s start=%zu end=%zu heartbeats=%zu\n",
                pair ? "functor" : direct ? "field" : "comp",
                static_cast<unsigned long long>(call.id),
                static_cast<unsigned long long>(call.parent ? call.parent->id : 0),
                anatomy::head(call.left).c_str(), anatomy::head(call.right).c_str(),
                static_cast<unsigned long long>(call.left_hash),
                static_cast<unsigned long long>(call.right_hash),
                call.child_kind.c_str(), call.child_index,
                call.left == call.right ? "true" : "false", start, end, delta);
        }
    } pt_region(anatomy_scope, pt_functor_candidate, pt_direct_field, pt_comp_descendant);
    if (dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        std::getenv("DCC_HB_CAPTURE_CALL") &&
        (anatomy_scope.id == 14506855 || anatomy_scope.id == 15290999 ||
         anatomy_scope.id == 27835600))
        dcc_hb_capture_selected(anatomy_scope, m_lctx, "targeted_entry");
    if (pt_final && std::getenv("DCC_PT_EARLY_CALL") && anatomy_scope.id == 589656)
        dcc_hb_capture_selected(anatomy_scope, m_lctx, "early_map_binder");
    if (pt_final && std::getenv("DCC_HB_SELECTED") && anatomy_scope.id == 1)
        dcc_hb_capture_selected(anatomy_scope, m_lctx, "root_entry");
    dcc_hb_large_child_capture large_child_capture(anatomy_scope, m_lctx);
    auto anatomy_finish = [&](bool result, anatomy::branch b) { anatomy_scope.finish(result, b); return result; };
    scope_rec_depth guard;
    check_system("is_definitionally_equal", /* do_check_interrupted */ true);
    lbool r = quick_is_def_eq(t, s);
    if (lb_prefix)
        std::fprintf(stderr, "DCC_LB_QUICK call=%llu result=%d\n",
            static_cast<unsigned long long>(anatomy_scope.id), static_cast<int>(r));
    if (r != l_undef) return anatomy_finish(r == l_true, anatomy::Quick);

    // Very basic support for proofs by reflection. If `t` has no free variables and `s` is `Bool.true`,
    // we fully reduce `t` and check whether result is `s`.
    // This code path is taken in particular when using the `decide` tactic, which produces
    // proof terms of the form `Eq.refl true : decide p = true`.
    if ((!has_fvar(t) || m_eager_reduce) && is_constant(s, *g_bool_true)) {
        if (is_constant(whnf(t), *g_bool_true)) {
            return anatomy_finish(true, anatomy::Reflection);
        }
    }

    /*
      Apply whnf (without using delta-reduction or normalizer extensions), *and*
      without using `whnf` when reducing projections.
      Reason: we want to try to avoid unfolding definitions when processing `a.i =?= b.i`,
      and first try `a =?= b` before reducing `a.i` and `b.i`. Recall that `whnf_core` with `cheap_proj = true` still
      reduces terms such as `{ fst := 10, snd := 20 }.1` to `10`.
    */
    expr t_n = whnf_core(t, false, true);
    expr s_n = whnf_core(s, false, true);
    if (lb_prefix)
        std::fprintf(stderr, "DCC_LB_INITIAL_WHNF call=%llu left=%s right=%s leftSame=%s rightSame=%s\n",
            static_cast<unsigned long long>(anatomy_scope.id), anatomy::head(t_n).c_str(),
            anatomy::head(s_n).c_str(), t_n == t ? "true" : "false", s_n == s ? "true" : "false");
    anatomy::mprwe_reduction("initial_whnf", anatomy::current, t, t_n, s, s_n);

    if (!is_eqp(t_n, t) || !is_eqp(s_n, s)) {
        r = quick_is_def_eq(t_n, s_n);
        if (r != l_undef) return anatomy_finish(r == l_true, anatomy::QuickReduced);
    }

    r = is_def_eq_proof_irrel(t_n, s_n);
    if (r != l_undef) return anatomy_finish(r == l_true, anatomy::Proof);

    /* NB: `lazy_delta_reduction` updates `t_n` and `s_n` even when returning `l_undef`. */
    r = lazy_delta_reduction(t_n, s_n);
    if (r != l_undef) return anatomy_finish(r == l_true, anatomy::Delta);

    if (is_constant(t_n) && is_constant(s_n) && const_name(t_n) == const_name(s_n) &&
        is_def_eq(const_levels(t_n), const_levels(s_n)))
        return anatomy_finish(true, anatomy::SameConstant);

    if (is_fvar(t_n) && is_fvar(s_n) && fvar_name(t_n) == fvar_name(s_n))
        return anatomy_finish(true, anatomy::SameFVar);

    if (is_proj(t_n) && is_proj(s_n) && proj_sname(t_n) == proj_sname(s_n) && proj_idx(t_n) == proj_idx(s_n)) {
        expr t_c = proj_expr(t_n);
        expr s_c = proj_expr(s_n);
        if (lazy_delta_proj_reduction(t_c, s_c, proj_sname(t_n), proj_idx(t_n)))
            return anatomy_finish(true, anatomy::Projection);
    }

    // Invoke `whnf_core` again, but now using `whnf` to reduce projections.
    expr t_n_n = whnf_core(t_n);
    expr s_n_n = whnf_core(s_n);
    anatomy::mprwe_reduction("projection_whnf", anatomy::current, t_n, t_n_n, s_n, s_n_n);
    if (!is_eqp(t_n_n, t_n) || !is_eqp(s_n_n, s_n)) {
        anatomy::path_scope path("whnf", 0, anatomy::Reduced);
        return anatomy_finish(is_def_eq_core(t_n_n, s_n_n), anatomy::Reduced);
    }

    // At this point, t_n and s_n are in weak head normal form (modulo metavariables and proof irrelevance)
    if (is_def_eq_app(t_n, s_n))
        return anatomy_finish(true, anatomy::Application);

    if (try_eta_expansion(t_n, s_n))
        return anatomy_finish(true, anatomy::Eta);

    if (try_eta_struct(t_n, s_n))
        return anatomy_finish(true, anatomy::EtaStructure);

    r = try_string_lit_expansion(t_n, s_n);
    if (r != l_undef) return anatomy_finish(r == l_true, anatomy::StringExpansion);

    if (is_def_eq_unit_like(t_n, s_n))
        return anatomy_finish(true, anatomy::UnitLike);

    return anatomy_finish(false, anatomy::Failure);
}

bool type_checker::is_def_eq(expr const & t, expr const & s) {
    bool r = is_def_eq_core(t, s);
    if (r)
        cache_success(t, s);
    return r;
}

expr type_checker::eta_expand(expr const & e) {
    buffer<expr> fvars;
    flet<local_ctx> save_lctx(m_lctx, m_lctx);
    expr it = e;
    while (is_lambda(it)) {
        expr d = instantiate_rev(binding_domain(it), fvars.size(), fvars.data());
        fvars.push_back(m_lctx.mk_local_decl(m_st->m_ngen, binding_name(it), d, binding_info(it)));
        it     = binding_body(it);
    }
    it = instantiate_rev(it, fvars.size(), fvars.data());
    expr it_type = whnf(infer(it));
    if (!is_pi(it_type)) return e;
    buffer<expr> args;
    while (is_pi(it_type)) {
        expr arg = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(it_type), binding_domain(it_type), binding_info(it_type));
        args.push_back(arg);
        fvars.push_back(arg);
        it_type  = whnf(instantiate(binding_body(it_type), arg));
    }
    expr r = mk_app(it, args);
    return m_lctx.mk_lambda(fvars, r);
}

type_checker::type_checker(environment const & env, local_ctx const & lctx, diagnostics * diag, definition_safety ds):
    m_st_owner(true), m_st(new state(env)), m_diag(diag),
    m_lctx(lctx), m_definition_safety(ds), m_lparams(nullptr) {
}

type_checker::type_checker(state & st, local_ctx const & lctx, definition_safety ds):
    m_st_owner(false), m_st(&st), m_diag(nullptr), m_lctx(lctx),
    m_definition_safety(ds), m_lparams(nullptr) {
}

type_checker::type_checker(type_checker && src) noexcept:
    m_st_owner(src.m_st_owner), m_st(src.m_st), m_diag(src.m_diag), m_lctx(std::move(src.m_lctx)),
    m_definition_safety(src.m_definition_safety), m_lparams(src.m_lparams) {
    src.m_st_owner = false;
}

type_checker::~type_checker() {
    if (m_st_owner)
        delete m_st;
}

inline static expr * new_persistent_expr_const(name const & n) {
    expr * e = new expr(mk_const(n));
    mark_persistent(e->raw());
    return e;
}

/* Read `var` as a byte count, falling back to `default_value` when it is unset
   or malformed. */
static size_t read_nat_size_env(char const * var, size_t default_value) {
    char const * s = getenv(var);
    if (s == nullptr)
        return default_value;
    char * end = nullptr;
    unsigned long long v = strtoull(s, &end, 10);
    if (end == s || *end != '\0')
        return default_value;
    return static_cast<size_t>(v);
}

void initialize_type_checker() {
    g_nat_max_size = read_nat_size_env("LEAN_NAT_MAX_SIZE", LEAN_NAT_MAX_SIZE_DEFAULT);
    g_kernel_fresh = new name("_kernel_fresh");
    mark_persistent(g_kernel_fresh->raw());
    g_bool_true    = new name{"Bool", "true"};
    mark_persistent(g_bool_true->raw());
    g_eager_reduce = new name{"eagerReduce"};
    g_dont_care    = new_persistent_expr_const("dontcare");
    g_nat_zero     = new_persistent_expr_const({"Nat", "zero"});
    g_nat_succ     = new_persistent_expr_const({"Nat", "succ"});
    g_nat_add      = new_persistent_expr_const({"Nat", "add"});
    g_nat_sub      = new_persistent_expr_const({"Nat", "sub"});
    g_nat_mul      = new_persistent_expr_const({"Nat", "mul"});
    g_nat_pow      = new_persistent_expr_const({"Nat", "pow"});
    g_nat_gcd      = new_persistent_expr_const({"Nat", "gcd"});
    g_nat_div      = new_persistent_expr_const({"Nat", "div"});
    g_nat_mod      = new_persistent_expr_const({"Nat", "mod"});
    g_nat_beq      = new_persistent_expr_const({"Nat", "beq"});
    g_nat_ble      = new_persistent_expr_const({"Nat", "ble"});
    g_nat_land     = new_persistent_expr_const({"Nat", "land"});
    g_nat_lor      = new_persistent_expr_const({"Nat", "lor"});
    g_nat_xor      = new_persistent_expr_const({"Nat", "xor"});
    g_nat_shiftLeft  = new_persistent_expr_const({"Nat", "shiftLeft"});
    g_nat_shiftRight = new_persistent_expr_const({"Nat", "shiftRight"});
    g_string_mk    = new_persistent_expr_const({"String", "ofList"});
    g_lean_reduce_bool = new_persistent_expr_const({"Lean", "reduceBool"});
    g_lean_reduce_nat  = new_persistent_expr_const({"Lean", "reduceNat"});
    register_name_generator_prefix(*g_kernel_fresh);
}

void finalize_type_checker() {
    delete g_kernel_fresh;
    delete g_bool_true;
    delete g_eager_reduce;
    delete g_dont_care;
    delete g_nat_succ;
    delete g_nat_zero;
    delete g_nat_add;
    delete g_nat_sub;
    delete g_nat_mul;
    delete g_nat_pow;
    delete g_nat_gcd;
    delete g_nat_div;
    delete g_nat_mod;
    delete g_nat_beq;
    delete g_nat_ble;
    delete g_nat_land;
    delete g_nat_lor;
    delete g_nat_xor;
    delete g_nat_shiftLeft;
    delete g_nat_shiftRight;
    delete g_string_mk;
    delete g_lean_reduce_bool;
    delete g_lean_reduce_nat;
}
}
