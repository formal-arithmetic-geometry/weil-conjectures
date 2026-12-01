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
#include <fstream>
#include <map>
#include <string>
#include <unordered_map>
#include <algorithm>
#include <atomic>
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

namespace lean {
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
static void r35_dag_enter(uint64_t call, uint64_t parent, unsigned depth,
                          expr const & left, expr const & right);
static void r35_dag_exit(uint64_t call, bool result, branch outcome);
static void r35_dag_reduction(uint64_t call, char const * phase,
                              expr const & bl, expr const & al, expr const & br, expr const & ar);
static void r35_dag_summary();
static void r35_scan(char const * phase, char const * side, expr const & e,
                     uint64_t call, uint64_t parent, unsigned depth);
static void r35_scan_summary();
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
static bool mprwe_full_call(uint64_t id) {
    char const * p = std::getenv("LEAN_DEFEQ_MPRWE_FULL_CALLS");
    if (!p || !*p) return false;
    while (*p) {
        char * end = nullptr;
        uint64_t n = std::strtoull(p, &end, 10);
        if (end != p && n == id) return true;
        if (!end || !*end) break;
        p = end + 1;
    }
    return false;
}
static void mprwe_full(char const * kind, uint64_t root, uint64_t id, uint64_t parent,
                       unsigned depth, expr const & left, expr const & right) {
    char const * p = std::getenv("LEAN_DEFEQ_MPRWE_FULL");
    if (!p || !*p || (mprwe_root_filter() && root != mprwe_root_filter()) || !mprwe_full_call(id)) return;
    std::ofstream out(p, std::ios::app);
    out << "FULL " << kind << " root=" << root << " call=" << id << " parent=" << parent
        << " depth=" << depth << "\nLEFT " << left << "\nRIGHT " << right << "\n";
}
static std::string mprwe_tag(expr const & e, unsigned category) {
    unsigned tags = 0;
    if (category == 1) tags |= 1;
    if (category == 2) tags |= 2;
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
    divergence_info divergence;
    std::string provenance = "Unclassified";
    bool result = false, completed = false, enabled = false, repeated = false, sampled = false;
    bool source_branch = false;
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
        source_branch = (parent && parent->source_branch) ||
            (parent && parent->id == 2 && (id == 1245 || id == 6199687));
        mprwe_full("enter", root_id(), id, parent ? parent->id : 0, depth, t, s);
        if (mode() == 2 && root_id() == 514 && (id == 39 || id == 6199767)) {
            if (char const * p = std::getenv("LEAN_DEFEQ_TARGET_EXPRS")) {
                std::ofstream out(p, std::ios::app);
                out << "CALL " << id << " LEFT " << t << "\nRIGHT " << s << "\n";
                if (id == 6199767) {
                    for (auto const & side : {std::make_pair("LEFT", t), std::make_pair("RIGHT", s)}) {
                        buffer<expr> args;
                        get_app_args(side.second, args);
                        out << "SPINE " << side.first << " ARITY " << args.size() << "\n";
                        for (unsigned i = 0; i < args.size(); ++i) {
                            out << "ARG " << side.first << " " << i << " HEAD " << head(args[i]) << "\n";
                            if (i >= 6) out << "ARGEXPR " << side.first << " " << i << " " << args[i] << "\n";
                        }
                        expr uncurry;
                        unsigned max_arity = 0;
                        for_each(args[7], [&](expr const & x) {
                            if (is_app(x) && head(x) == "CategoryTheory.Functor.uncurry") {
                                buffer<expr> nested;
                                get_app_args(x, nested);
                                if (nested.size() > max_arity) {
                                    max_arity = nested.size();
                                    uncurry = x;
                                }
                            }
                            return true;
                        });
                        if (max_arity) {
                            out << "UNCURRY " << side.first << " ARITY " << max_arity << " " << uncurry << "\n";
                            buffer<expr> nested;
                            get_app_args(uncurry, nested);
                            for (unsigned i = 0; i < nested.size(); ++i) {
                                out << "UNCARG " << side.first << " " << i << " HEAD " << head(nested[i])
                                    << " EXPR " << nested[i] << "\n";
                            }
                        }
                    }
                }
            }
        }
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
        r35_dag_enter(id, parent ? parent->id : 0, depth, t, s);
        r35_scan("operand", "checked", t, id, parent ? parent->id : 0, depth);
        r35_scan("operand", "stored", s, id, parent ? parent->id : 0, depth);
        category = parent == next_owner && next_category ? next_category : parent ? parent->category : 0;
        if (root_id() == mprwe_root_filter() && (id == 49 || id == 52)) {
            if (char const * p = std::getenv("LEAN_DEFEQ_IAI_AUX")) {
                std::ofstream out(p, std::ios::app);
                buffer<expr> left_args, right_args;
                get_app_args(t, left_args);
                get_app_args(s, right_args);
                out << "AUX call=" << id << " parent=" << (parent ? parent->id : 0)
                    << " left=" << head(t) << " right=" << head(s)
                    << " left_arity=" << left_args.size() << " right_arity=" << right_args.size()
                    << "\n";
                for (unsigned i = 0; i < left_args.size() && i < right_args.size(); ++i) {
                    out << "AUXARG call=" << id << " index=" << i
                        << " equal=" << (left_args[i] == right_args[i])
                        << " left=" << head(left_args[i]) << " right=" << head(right_args[i])
                        << " left_hash=" << hash(left_args[i])
                        << " right_hash=" << hash(right_args[i]) << "\n";
                    if (id == 49 && left_args[i] != right_args[i]) {
                        divergence_info diff;
                        mprwe_first_divergence(left_args[i], right_args[i], "root", diff);
                        out << "AUXDIFF call=" << id << " index=" << i
                            << " path=" << diff.path << " left_hash=" << diff.left
                            << " right_hash=" << diff.right << "\n";
                        buffer<expr> inner_left, inner_right;
                        get_app_args(left_args[i], inner_left);
                        get_app_args(right_args[i], inner_right);
                        out << "AUXINNER call=" << id << " index=" << i
                            << " left_fn=" << get_app_fn(left_args[i])
                            << " right_fn=" << get_app_fn(right_args[i])
                            << " left_arity=" << inner_left.size()
                            << " right_arity=" << inner_right.size() << "\n";
                        for (unsigned j = 0; j < inner_left.size() && j < inner_right.size(); ++j)
                            out << "AUXINNERARG call=" << id << " index=" << i
                                << " inner=" << j << " equal=" << (inner_left[j] == inner_right[j])
                                << " left=" << head(inner_left[j]) << " right=" << head(inner_right[j])
                                << " left_hash=" << hash(inner_left[j])
                                << " right_hash=" << hash(inner_right[j]) << "\n";
                        if (i == 6)
                            out << "AUXFULL call=49 index=6 LEFT " << left_args[i]
                                << "\nAUXFULL call=49 index=6 RIGHT " << right_args[i] << "\n";
                    }
                }
            }
        }
        if (root_id() == mprwe_root_filter() &&
            (id == 1245 || id == 1246 || id == 6199687 || (parent && parent->id == 6199687))) {
            if (char const * p = std::getenv("LEAN_DEFEQ_IAI_SOURCES")) {
                std::ofstream out(p, std::ios::app);
                for (auto const & side : {std::make_pair("LEFT", t), std::make_pair("RIGHT", s)}) {
                    out << "BRANCH call=" << id << " parent=" << (parent ? parent->id : 0)
                        << " side=" << side.first << " head=" << head(side.second)
                        << " hash=" << hash(side.second) << "\n";
                    unsigned count = 0;
                    unsigned comp_count = 0;
                    expr uncurry;
                    unsigned uncurry_arity = 0;
                    for_each(side.second, [&](expr const & x) {
                        if (is_app(x) && head(x) == "CategoryTheory.Functor.uncurry") {
                            buffer<expr> uargs;
                            get_app_args(x, uargs);
                            if (uargs.size() > uncurry_arity) {
                                uncurry_arity = uargs.size();
                                uncurry = x;
                            }
                        }
                        if (id == 6199687 && is_app(x) && head(x) == "CategoryTheory.Functor.comp") {
                            buffer<expr> cargs;
                            get_app_args(x, cargs);
                            if (cargs.size() >= 8)
                                out << "COMP call=" << id << " side=" << side.first
                                    << " ordinal=" << comp_count++ << " hash=" << hash(x)
                                    << " arg6=" << head(cargs[6]) << " arg6_hash=" << hash(cargs[6])
                                    << " arg7=" << head(cargs[7]) << " arg7_hash=" << hash(cargs[7])
                                    << "\n";
                        }
                        if (is_app(x) && head(x) == "CategoryTheory.MonoidalCategory.curriedTensor") {
                            buffer<expr> args;
                            get_app_args(x, args);
                            if (args.size() >= 3 && head(args[0]) == "HomotopyCategory") {
                                out << "SOURCE call=" << id << " side=" << side.first
                                    << " ordinal=" << count++ << " tensor_hash=" << hash(x)
                                    << " k_head=" << head(args[2]) << " k_hash=" << hash(args[2]);
                                buffer<expr> k_args;
                                get_app_args(args[2], k_args);
                                if (k_args.size() >= 4)
                                    out << " k_arg3=" << head(k_args[3]);
                                out << "\n";
                            }
                        }
                        return true;
                    });
                    if (id == 1245 && uncurry_arity) {
                        buffer<expr> uargs;
                        get_app_args(uncurry, uargs);
                        out << "UNCURRY call=" << id << " side=" << side.first
                            << " arity=" << uargs.size() << " hash=" << hash(uncurry) << "\n";
                        for (unsigned i = 0; i < uargs.size(); ++i)
                            out << "UNCARG call=" << id << " side=" << side.first
                                << " index=" << i << " head=" << head(uargs[i])
                                << " hash=" << hash(uargs[i]) << "\n";
                    }
                }
            }
        }
        if (root_id() == mprwe_root_filter()) {
            if (char const * p = std::getenv("LEAN_DEFEQ_BS_INDEX")) {
                std::string lh = head(t), rh = head(s);
                bool d_hit = lh == "CategoryTheory.DerivedMonoidal" ||
                    rh == "CategoryTheory.DerivedMonoidal" ||
                    lh == "CategoryTheory.DerivedMonoidal.instMonoidalCategory" ||
                    rh == "CategoryTheory.DerivedMonoidal.instMonoidalCategory" ||
                    lh == "CategoryTheory.toDerivedMonoidal" ||
                    rh == "CategoryTheory.toDerivedMonoidal";
                bool k_hit = lh == "CategoryTheory.MonoidalCategory.curriedTensor" &&
                    rh == "CategoryTheory.MonoidalCategory.curriedTensor";
                buffer<expr> la, ra;
                if (k_hit) {
                    get_app_args(t, la);
                    get_app_args(s, ra);
                    k_hit = la.size() >= 3 && ra.size() >= 3 &&
                        head(la[0]) == "HomotopyCategory" &&
                        head(ra[0]) == "HomotopyCategory";
                }
                if (d_hit || k_hit) {
                    std::ofstream out(p, std::ios::app);
                    out << "BS root=" << root_id() << " call=" << id
                        << " parent=" << (parent ? parent->id : 0)
                        << " depth=" << depth << " kind=" << (d_hit ? "D" : "K")
                        << " left=" << lh << " right=" << rh
                        << " left_hash=" << hash(t) << " right_hash=" << hash(s);
                    if (k_hit)
                        out << " k_left=" << head(la[2]) << " k_right=" << head(ra[2])
                            << " k_equal=" << (la[2] == ra[2])
                            << " k_left_hash=" << hash(la[2])
                            << " k_right_hash=" << hash(ra[2]);
                    out << "\n";
                }
            }
        }
        if (source_branch && root_id() == mprwe_root_filter()) {
            if (char const * p = std::getenv("LEAN_DEFEQ_IAI_CANDIDATES")) {
                static thread_local unsigned candidate_records = 0;
                std::string lh = head(t), rh = head(s);
                auto relevant = [](std::string const & h) {
                    return h == "CategoryTheory.MonoidalCategory.curriedTensor" ||
                        h == "HomotopyCategory.MonoidalCategory.instMonoidalCategory" ||
                        h == "instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures" ||
                        h.find("curriedTensor_hasLeftDerivedFunctor") != std::string::npos ||
                        h.find("DerivedMonoidal") != std::string::npos;
                };
                if ((relevant(lh) || relevant(rh)) && candidate_records++ < 10000) {
                    std::ofstream out(p, std::ios::app);
                    out << "CANDIDATE call=" << id << " parent=" << parent->id
                        << " depth=" << depth << " kind=" << child_kind
                        << " index=" << child_index << " left=" << lh << " right=" << rh
                        << " left_hash=" << hash(t) << " right_hash=" << hash(s) << "\n";
                }
            }
        }
        if (parent && parent->id == 2 && root_id() == mprwe_root_filter()) {
            if (char const * p = std::getenv("LEAN_DEFEQ_IAI_CHILDREN")) {
                std::ofstream out(p, std::ios::app);
                out << "CHILD call=" << id << " index=" << child_index
                    << " valid=" << child_index_valid << " kind=" << child_kind
                    << " left=" << head(t) << " right=" << head(s)
                    << " left_hash=" << hash(t) << " right_hash=" << hash(s) << "\n";
                for (auto const & side : {std::make_pair("LEFT", t), std::make_pair("RIGHT", s)}) {
                    unsigned count = 0;
                    for_each(side.second, [&](expr const & x) {
                        if (is_app(x) && head(x) == "CategoryTheory.MonoidalCategory.curriedTensor") {
                            buffer<expr> args;
                            get_app_args(x, args);
                            if (args.size() >= 3 && head(args[0]) == "HomotopyCategory") {
                                out << "SOURCE call=" << id << " side=" << side.first
                                    << " ordinal=" << count++ << " tensor_arity=" << args.size()
                                    << " k_head=" << head(args[2]) << " k_hash=" << hash(args[2]);
                                buffer<expr> k_args;
                                get_app_args(args[2], k_args);
                                if (k_args.size() >= 4)
                                    out << " k_arg3=" << head(k_args[3]);
                                out << "\n";
                            }
                        }
                        return true;
                    });
                }
            }
        }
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
        r35_dag_exit(id, completed && result, outcome);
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
            r35_dag_summary();
            r35_scan_summary();
            mprwe_aggregate();
            report(inclusive);
        }
    }
};
struct r35_expr_hash {
    size_t operator()(expr const & e) const {
        return static_cast<size_t>(reinterpret_cast<uintptr_t>(e.raw())) >> 4;
    }
};
struct r35_expr_eq {
    bool operator()(expr const & a, expr const & b) const { return is_eqp(a, b); }
};
static thread_local std::unordered_map<expr, unsigned, r35_expr_hash, r35_expr_eq> r35_masks;
static thread_local uint64_t r35_scanned[2][2] = {};
static thread_local uint64_t r35_hits[2][2][13] = {};
static thread_local uint64_t r35_inner_count = 0;
static thread_local uint64_t r35_inner_hits[13] = {};
static thread_local uint64_t r35_type_count = 0;
static thread_local uint64_t r35_type_hits[13] = {};
static char const * r35_names[13] = {
    "D-prime", "MC-D-prime", "tensorObjAux", "whiskerLeftAux", "whiskerRightAux",
    "toDerivedMonoidal", "generic-field", "MC-K-canonical", "MC-K-shortcut",
    "Functor.comp", "specialized-aux-1", "specialized-aux-3", "specialized-aux-5"
};
static std::ofstream & r35_lineage_stream() {
    static std::ofstream out(std::getenv("LEAN_DEFEQ_R35_LINEAGE"), std::ios::app);
    return out;
}
static unsigned r35_mask(expr const & e) {
    auto it = r35_masks.find(e);
    if (it != r35_masks.end()) return it->second;
    unsigned mask = 0;
    if (is_constant(e)) {
        std::string n = const_name(e).to_string();
        if (n == "CategoryTheory.DerivedMonoidal") mask |= 1u << 0;
        if (n == "CategoryTheory.DerivedMonoidal.instMonoidalCategory") mask |= 1u << 1;
        if (n == "CategoryTheory.DerivedMonoidal.tensorObjAux") mask |= 1u << 2;
        if (n == "CategoryTheory.DerivedMonoidal.whiskerLeftAux") mask |= 1u << 3;
        if (n == "CategoryTheory.DerivedMonoidal.whiskerRightAux") mask |= 1u << 4;
        if (n == "CategoryTheory.toDerivedMonoidal") mask |= 1u << 5;
        if (n.find("curriedTensor_hasLeftDerivedFunctor") != std::string::npos) mask |= 1u << 6;
        if (n == "HomotopyCategory.MonoidalCategory.instMonoidalCategory") mask |= 1u << 7;
        if (n == "instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures") mask |= 1u << 8;
        if (n == "CategoryTheory.Functor.comp") mask |= 1u << 9;
        if (n == "DerivedCategory.instMonoidalCategory._aux_1") mask |= 1u << 10;
        if (n == "DerivedCategory.instMonoidalCategory._aux_3") mask |= 1u << 11;
        if (n == "DerivedCategory.instMonoidalCategory._aux_5") mask |= 1u << 12;
    } else if (is_app(e)) {
        mask |= r35_mask(app_fn(e)) | r35_mask(app_arg(e));
    } else if (is_binding(e)) {
        mask |= r35_mask(binding_domain(e)) | r35_mask(binding_body(e));
    } else if (is_let(e)) {
        mask |= r35_mask(let_type(e)) | r35_mask(let_value(e)) | r35_mask(let_body(e));
    } else if (is_proj(e)) {
        mask |= r35_mask(proj_expr(e));
    } else if (is_mdata(e)) {
        mask |= r35_mask(mdata_expr(e));
    }
    r35_masks.emplace(e, mask);
    return mask;
}
static std::string r35_path(expr const & e, unsigned bit) {
    if (is_app(e)) {
        if (r35_mask(app_fn(e)) & bit) return "/fn" + r35_path(app_fn(e), bit);
        if (r35_mask(app_arg(e)) & bit) return "/arg" + r35_path(app_arg(e), bit);
    } else if (is_binding(e)) {
        if (r35_mask(binding_domain(e)) & bit) return "/domain" + r35_path(binding_domain(e), bit);
        if (r35_mask(binding_body(e)) & bit) return "/body" + r35_path(binding_body(e), bit);
    } else if (is_let(e)) {
        if (r35_mask(let_type(e)) & bit) return "/type" + r35_path(let_type(e), bit);
        if (r35_mask(let_value(e)) & bit) return "/value" + r35_path(let_value(e), bit);
        if (r35_mask(let_body(e)) & bit) return "/body" + r35_path(let_body(e), bit);
    } else if (is_proj(e)) {
        if (r35_mask(proj_expr(e)) & bit) return "/proj" + r35_path(proj_expr(e), bit);
    } else if (is_mdata(e)) {
        if (r35_mask(mdata_expr(e)) & bit) return "/mdata" + r35_path(mdata_expr(e), bit);
    }
    return "";
}
static thread_local local_ctx const * r35_ctx = nullptr;
struct r35_ctx_scope {
    local_ctx const * old;
    explicit r35_ctx_scope(local_ctx const & ctx): old(r35_ctx) { r35_ctx = &ctx; }
    ~r35_ctx_scope() { r35_ctx = old; }
};
static thread_local std::unordered_map<expr, uint64_t, r35_expr_hash, r35_expr_eq> r35_node_ids;
static thread_local std::set<name> r35_local_names;
static thread_local uint64_t r35_next_node = 0;
static thread_local uint64_t r35_next_event = 0;
static bool r35_dag_on() {
    return std::getenv("LEAN_DEFEQ_R35_DAG_NODES") &&
        std::getenv("LEAN_DEFEQ_R35_DAG_EVENTS") &&
        (!mprwe_root_filter() || root_id() == mprwe_root_filter());
}
static std::ofstream & r35_node_stream() {
    static std::ofstream out(std::getenv("LEAN_DEFEQ_R35_DAG_NODES"), std::ios::app);
    return out;
}
static std::ofstream & r35_event_stream() {
    static std::ofstream out(std::getenv("LEAN_DEFEQ_R35_DAG_EVENTS"), std::ios::app);
    return out;
}
static void r35_hex(std::ostream & out, std::string const & s) {
    static char const * digits = "0123456789abcdef";
    for (unsigned char c : s) { out << digits[c >> 4] << digits[c & 15]; }
}
static void r35_name(std::ostream & out, name const & n) {
    if (n.is_anonymous()) { out << "A"; return; }
    if (n.is_string()) {
        out << "S("; r35_name(out, n.get_prefix()); out << ",";
        r35_hex(out, n.get_string().to_std_string()); out << ")";
    } else {
        out << "I("; r35_name(out, n.get_prefix());
        out << "," << n.get_numeral().to_mpz() << ")";
    }
}
static void r35_level(std::ostream & out, level const & l) {
    switch (l.kind()) {
    case level_kind::Zero: out << "Z"; break;
    case level_kind::Succ:
        out << "S("; r35_level(out, succ_of(l)); out << ")"; break;
    case level_kind::Max:
        out << "M("; r35_level(out, max_lhs(l)); out << ",";
        r35_level(out, max_rhs(l)); out << ")"; break;
    case level_kind::IMax:
        out << "I("; r35_level(out, imax_lhs(l)); out << ",";
        r35_level(out, imax_rhs(l)); out << ")"; break;
    case level_kind::Param:
        out << "P("; r35_name(out, param_id(l)); out << ")"; break;
    case level_kind::MVar:
        out << "V("; r35_name(out, mvar_id(l)); out << ")"; break;
    }
}
static uint64_t r35_node(expr const & e);
static void r35_local(name const & n) {
    if (!r35_ctx || !r35_local_names.insert(n).second) return;
    auto d = r35_ctx->find_local_decl(n);
    if (!d) return;
    uint64_t type_id = r35_node(d->get_type());
    auto value = d->get_value();
    uint64_t value_id = value ? r35_node(*value) : 0;
    std::ofstream & out = r35_node_stream();
    out << "L\t"; r35_name(out, d->get_name());
    out << "\t" << d->get_idx() << "\t";
    r35_name(out, d->get_user_name());
    out << "\t" << type_id << "\t" << value_id << "\t"
        << (value ? -1 : static_cast<int>(d->get_info())) << "\n";
}
static uint64_t r35_node(expr const & e) {
    auto it = r35_node_ids.find(e);
    if (it != r35_node_ids.end()) return it->second;
    uint64_t a = 0, b = 0, c = 0;
    if (is_app(e)) { a = r35_node(app_fn(e)); b = r35_node(app_arg(e)); }
    else if (is_binding(e)) { a = r35_node(binding_domain(e)); b = r35_node(binding_body(e)); }
    else if (is_let(e)) {
        a = r35_node(let_type(e)); b = r35_node(let_value(e)); c = r35_node(let_body(e));
    } else if (is_proj(e)) a = r35_node(proj_expr(e));
    else if (is_mdata(e)) a = r35_node(mdata_expr(e));
    uint64_t id = ++r35_next_node;
    r35_node_ids.emplace(e, id);
    std::ofstream & out = r35_node_stream();
    out << "N\t" << id << "\t" << hash(e) << "\t";
    switch (e.kind()) {
    case expr_kind::BVar: out << "bvar\t" << bvar_idx(e).to_mpz(); break;
    case expr_kind::FVar:
        out << "fvar\t"; r35_name(out, fvar_name(e)); break;
    case expr_kind::MVar:
        out << "mvar\t"; r35_name(out, mvar_name(e)); break;
    case expr_kind::Sort:
        out << "sort\t"; r35_level(out, sort_level(e)); break;
    case expr_kind::Const:
        out << "const\t"; r35_name(out, const_name(e));
        out << "\t" << length(const_levels(e));
        for (auto const & l : const_levels(e)) { out << "\t"; r35_level(out, l); }
        break;
    case expr_kind::App: out << "app\t" << a << "\t" << b; break;
    case expr_kind::Lambda: case expr_kind::Pi:
        out << (is_lambda(e) ? "lam" : "pi") << "\t";
        r35_name(out, binding_name(e));
        out << "\t" << static_cast<unsigned>(binding_info(e)) << "\t" << a << "\t" << b;
        break;
    case expr_kind::Let:
        out << "let\t"; r35_name(out, let_name(e));
        out << "\t" << (let_nondep(e) ? 1 : 0) << "\t" << a << "\t" << b << "\t" << c;
        break;
    case expr_kind::Lit:
        if (lit_value(e).kind() == literal_kind::Nat)
            out << "nat\t" << lit_value(e).get_nat().to_mpz();
        else {
            out << "string\t";
            r35_hex(out, lit_value(e).get_string().to_std_string());
        }
        break;
    case expr_kind::MData: {
        out << "mdata\t" << a;
        for (auto k = mdata_data(e); !empty(k); k = tail(k)) {
            auto const & entry = head(k);
            auto const & v = entry.snd();
            out << "\t"; r35_name(out, entry.fst());
            out << ":" << static_cast<unsigned>(v.kind()) << ":";
            switch (v.kind()) {
            case data_value_kind::String: r35_hex(out, v.get_string().to_std_string()); break;
            case data_value_kind::Bool: out << (v.get_bool() ? 1 : 0); break;
            case data_value_kind::Name: r35_name(out, v.get_name()); break;
            case data_value_kind::Nat: out << v.get_nat().to_mpz(); break;
            }
        }
        break;
    }
    case expr_kind::Proj:
        out << "proj\t"; r35_name(out, proj_sname(e));
        out << "\t" << proj_idx(e).to_mpz() << "\t" << a; break;
    }
    out << "\n";
    if (is_fvar(e)) r35_local(fvar_name(e));
    return id;
}
static void r35_dag_enter(uint64_t call, uint64_t parent, unsigned depth,
                          expr const & left, expr const & right) {
    if (!r35_dag_on()) return;
    uint64_t l = r35_node(left), r = r35_node(right);
    r35_event_stream() << "E\t" << ++r35_next_event << "\t" << root_id()
        << "\t" << call << "\t" << parent << "\t" << depth << "\t" << l << "\t" << r << "\n";
}
static void r35_dag_exit(uint64_t call, bool result, branch outcome) {
    if (!r35_dag_on()) return;
    r35_event_stream() << "X\t" << ++r35_next_event << "\t" << root_id()
        << "\t" << call << "\t" << (result ? 1 : 0)
        << "\t" << branch_names[outcome] << "\n";
}
static void r35_dag_reduction(uint64_t call, char const * phase,
                              expr const & bl, expr const & al, expr const & br, expr const & ar) {
    if (!r35_dag_on()) return;
    uint64_t b_l = r35_node(bl), a_l = r35_node(al), b_r = r35_node(br), a_r = r35_node(ar);
    r35_event_stream() << "R\t" << ++r35_next_event << "\t" << root_id()
        << "\t" << call << "\t" << phase << "\t" << b_l << "\t" << a_l
        << "\t" << b_r << "\t" << a_r << "\n";
}
static void r35_dag_inner(uint64_t call, char const * rule, expr const & before, expr const & after) {
    if (!r35_dag_on()) return;
    uint64_t b = r35_node(before), a = r35_node(after);
    r35_event_stream() << "I\t" << ++r35_next_event << "\t" << root_id()
        << "\t" << call << "\t" << rule << "\t" << b << "\t" << a << "\n";
}
static void r35_dag_type(uint64_t call, expr const & e, expr const & type) {
    if (!r35_dag_on()) return;
    uint64_t x = r35_node(e), t = r35_node(type);
    r35_event_stream() << "T\t" << ++r35_next_event << "\t" << root_id()
        << "\t" << call << "\t" << x << "\t" << t << "\n";
}
static void r35_dag_hint(uint64_t call, constant_info const & d) {
    if (!r35_dag_on()) return;
    auto const & hint = d.get_hints();
    std::ofstream & out = r35_event_stream();
    out << "H\t" << ++r35_next_event << "\t" << root_id() << "\t" << call
        << "\t"; r35_name(out, d.get_name());
    out << "\t" << static_cast<unsigned>(hint.kind())
        << "\t" << (hint.is_regular() ? hint.get_height() : 0) << "\n";
}
static void r35_dag_delta_check(uint64_t call, expr const & e,
                                optional<constant_info> const & info) {
    if (!r35_dag_on()) return;
    uint64_t x = r35_node(e);
    std::ofstream & out = r35_event_stream();
    out << "C\t" << ++r35_next_event << "\t" << root_id() << "\t" << call
        << "\t" << x << "\t" << (info ? 1 : 0);
    if (info) {
        auto const & hint = info->get_hints();
        out << "\t" << static_cast<unsigned>(hint.kind())
            << "\t" << (hint.is_regular() ? hint.get_height() : 0);
    }
    out << "\n";
}
static void r35_dag_mode(uint64_t call, bool eager, definition_safety safety) {
    if (!r35_dag_on()) return;
    r35_event_stream() << "M\t" << ++r35_next_event << "\t" << root_id()
        << "\t" << call << "\t" << (eager ? 1 : 0)
        << "\t" << static_cast<unsigned>(safety) << "\n";
}
static void r35_dag_summary() {
    if (!r35_dag_on()) return;
    r35_event_stream() << "S\t" << ++r35_next_event << "\t" << root_id()
        << "\t" << data.calls << "\t" << r35_next_node << "\n";
    r35_node_stream().flush();
    r35_event_stream().flush();
}
static void r35_scan(char const * phase, char const * side, expr const & e,
                     uint64_t call, uint64_t parent, unsigned depth) {
    char const * path = std::getenv("LEAN_DEFEQ_R35_LINEAGE");
    if (!path || !*path || (mprwe_root_filter() && root_id() != mprwe_root_filter())) return;
    unsigned p = std::strcmp(phase, "operand") == 0 ? 0 : 1;
    unsigned s = std::strcmp(side, "checked") == 0 ? 0 : 1;
    ++r35_scanned[p][s];
    unsigned mask = r35_mask(e);
    if (!mask) return;
    std::ofstream & out = r35_lineage_stream();
    for (unsigned i = 0; i < 13; ++i) {
        if (!(mask & (1u << i))) continue;
        if (++r35_hits[p][s][i] == 1) {
            out << "FIRST root=" << root_id() << " phase=" << phase << " side=" << side
                << " target=" << r35_names[i] << " call=" << call << " parent=" << parent
                << " depth=" << depth << " hash=" << hash(e)
                << " path=root" << r35_path(e, 1u << i) << "\nEXPR " << e << "\n";
        }
    }
}
static void r35_scan_summary() {
    char const * path = std::getenv("LEAN_DEFEQ_R35_LINEAGE");
    if (!path || !*path || (mprwe_root_filter() && root_id() != mprwe_root_filter())) return;
    std::ofstream & out = r35_lineage_stream();
    for (unsigned p = 0; p < 2; ++p)
        for (unsigned s = 0; s < 2; ++s) {
            out << "SCAN root=" << root_id() << " phase=" << (p ? "reduction" : "operand")
                << " side=" << (s ? "stored" : "checked") << " expressions=" << r35_scanned[p][s]
                << " memo_nodes=" << r35_masks.size() << "\n";
            for (unsigned i = 0; i < 13; ++i)
                out << "HIT root=" << root_id() << " phase=" << (p ? "reduction" : "operand")
                    << " side=" << (s ? "stored" : "checked") << " target=" << r35_names[i]
                    << " expressions=" << r35_hits[p][s][i] << "\n";
        }
    out << "SCAN root=" << root_id() << " phase=inner-reduction side=unknown expressions="
        << r35_inner_count << " memo_nodes=" << r35_masks.size() << "\n";
    for (unsigned i = 0; i < 13; ++i)
        out << "HIT root=" << root_id() << " phase=inner-reduction side=unknown target="
            << r35_names[i] << " expressions=" << r35_inner_hits[i] << "\n";
    out << "SCAN root=" << root_id() << " phase=inferred-type side=unknown expressions="
        << r35_type_count << " memo_nodes=" << r35_masks.size() << "\n";
    for (unsigned i = 0; i < 13; ++i)
        out << "HIT root=" << root_id() << " phase=inferred-type side=unknown target="
            << r35_names[i] << " expressions=" << r35_type_hits[i] << "\n";
    out.flush();
}
static void r35_inner_scan(char const * rule, expr const & e) {
    char const * path = std::getenv("LEAN_DEFEQ_R35_LINEAGE");
    if (!path || !*path || !current || (mprwe_root_filter() && root_id() != mprwe_root_filter())) return;
    ++r35_inner_count;
    unsigned mask = r35_mask(e);
    if (!mask) return;
    std::ofstream & out = r35_lineage_stream();
    for (unsigned i = 0; i < 13; ++i) {
        if (!(mask & (1u << i))) continue;
        if (++r35_inner_hits[i] == 1)
            out << "FIRST root=" << root_id() << " phase=inner-reduction side=unknown"
                << " target=" << r35_names[i] << " call=" << current->id
                << " parent=" << (current->parent ? current->parent->id : 0)
                << " depth=" << current->depth << " rule=" << rule
                << " hash=" << hash(e) << " path=root" << r35_path(e, 1u << i)
                << "\nEXPR " << e << "\n";
    }
}
static void r35_type_scan(expr const & e, expr const & type) {
    if (current) r35_dag_type(current->id, e, type);
    char const * path = std::getenv("LEAN_DEFEQ_R35_LINEAGE");
    if (!path || !*path || !current || (mprwe_root_filter() && root_id() != mprwe_root_filter())) return;
    ++r35_type_count;
    unsigned mask = r35_mask(type);
    if (!mask) return;
    std::ofstream & out = r35_lineage_stream();
    for (unsigned i = 0; i < 13; ++i) {
        if (!(mask & (1u << i))) continue;
        if (++r35_type_hits[i] == 1)
            out << "FIRST root=" << root_id() << " phase=inferred-type side=unknown"
                << " target=" << r35_names[i] << " call=" << current->id
                << " parent=" << (current->parent ? current->parent->id : 0)
                << " depth=" << current->depth << " expr_hash=" << hash(e)
                << " type_hash=" << hash(type) << " path=root" << r35_path(type, 1u << i)
                << "\nEXPR " << e << "\nTYPE " << type << "\n";
    }
}
static void r35_operation(char const * rule, expr const & before, expr const & after) {
    if (current) r35_dag_inner(current->id, rule, before, after);
    r35_inner_scan(rule, after);
    char const * path = std::getenv("LEAN_DEFEQ_R35_OPS");
    if (!path || !*path || !current ||
        (mprwe_root_filter() && root_id() != mprwe_root_filter())) return;
    bool k_delta = std::strcmp(rule, "delta-application") == 0 &&
        (head(before) == "instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures" ||
         head(before) == "HomotopyCategory.MonoidalCategory.instMonoidalCategory");
    if (!k_delta && !mprwe_full_call(current->id)) return;
    static std::ofstream out(path, std::ios::app);
    out << "OP root=" << root_id() << " call=" << current->id
        << " parent=" << (current->parent ? current->parent->id : 0)
        << " depth=" << current->depth << " rule=" << rule
        << " before_hash=" << hash(before) << " after_hash=" << hash(after)
        << "\nBEFORE " << before << "\nAFTER " << after << "\n";
}
static void mprwe_reduction(char const * phase, comparison * owner, expr const & before_l,
                            expr const & after_l, expr const & before_r, expr const & after_r) {
    if (!owner) return;
    r35_dag_reduction(owner->id, phase, before_l, after_l, before_r, after_r);
    r35_scan("reduction", "checked", after_l, owner->id,
             owner->parent ? owner->parent->id : 0, owner->depth);
    r35_scan("reduction", "stored", after_r, owner->id,
             owner->parent ? owner->parent->id : 0, owner->depth);
    owner->reduction_exposed = true;
    bool left_changed = mprwe_hash(before_l) != mprwe_hash(after_l);
    bool right_changed = mprwe_hash(before_r) != mprwe_hash(after_r);
    owner->pending_reduction = true;
    owner->reduction_phase = phase;
    owner->reduced_side = left_changed && right_changed ? "both" : left_changed ? "left" : right_changed ? "right" : "none";
    owner->exposed_definition = (left_changed ? head(after_l) : "") + std::string(left_changed && right_changed ? "+" : "") + (right_changed ? head(after_r) : "");
    mprwe_full("reduction", root_id(), owner->id, owner->parent ? owner->parent->id : 0,
               owner->depth, before_l, before_r);
    mprwe_full("reduction-after", root_id(), owner->id, owner->parent ? owner->parent->id : 0,
               owner->depth, after_l, after_r);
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
    if (has_loose_bvars(e))
        throw kernel_exception(env(), "type checker does not support loose bound variables, replace them with free variables before invoking it");

    scope_rec_depth guard;
    check_system("type checker", /* do_check_interrupted */ true);

    auto it = m_st->m_infer_type[infer_only].find(e);
    if (it != m_st->m_infer_type[infer_only].end()) {
        anatomy::r35_type_scan(e, it->second);
        return it->second;
    }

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
    anatomy::r35_type_scan(e, r);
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
            anatomy::r35_operation("fvar-let", e, *v);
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
    if (cheap_proj)
        c = whnf_core(proj_expr(e), cheap_rec, cheap_proj);
    else
        c = whnf(proj_expr(e));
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
            anatomy::r35_operation("projection", e, *m);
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
            expr next = mk_rev_app(instantiate(binding_body(f), m, args.data() + (num_args - m)), num_args - m, args.data());
            anatomy::r35_operation("beta", e, next);
            r = whnf_core(next, cheap_rec, cheap_proj);
        } else if (f == f0) {
            if (auto r = reduce_recursor(e, cheap_rec, cheap_proj)) {
                if (anatomy::current) ++anatomy::data.iota;
                if (m_diag) {
                    auto f = get_app_fn(e);
                    if (is_constant(f))
                        m_diag->record_unfold(const_name(f));
                }
                /* iota-reduction and quotient reduction rules */
                anatomy::r35_operation("iota", e, *r);
                return whnf_core(*r, cheap_rec, cheap_proj);
            } else {
                return e;
            }
        } else {
            expr next = mk_rev_app(f, args.size(), args.data());
            anatomy::r35_operation("function-whnf", e, next);
            r = whnf_core(next, cheap_rec, cheap_proj);
        }
        break;
    }
    case expr_kind::Let:
        if (anatomy::current) ++anatomy::data.zeta;
        {
            expr next = instantiate(let_body(e), let_value(e));
            anatomy::r35_operation("zeta", e, next);
            r = whnf_core(next, cheap_rec, cheap_proj);
        }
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
            if (info->has_value() && length(const_levels(f)) == info->get_num_lparams()) {
                if (anatomy::current) anatomy::r35_dag_delta_check(anatomy::current->id, e, info);
                return info;
            }
    }
    if (anatomy::current) anatomy::r35_dag_delta_check(anatomy::current->id, e, none_constant_info());
    return none_constant_info();
}

optional<expr> type_checker::unfold_definition_core(expr const & e) {
    if (is_constant(e)) {
        if (auto d = is_delta(e)) {
            if (anatomy::current) anatomy::r35_dag_hint(anatomy::current->id, *d);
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
            expr result = mk_rev_app(*f, args);
            anatomy::r35_operation("delta-application", e, result);
            if (anatomy::mode() == 2 && anatomy::root_id() == 514 && anatomy::current &&
                anatomy::head(e) == "instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures") {
                if (char const * p = std::getenv("LEAN_DEFEQ_TARGET_EXPRS")) {
                    std::ofstream out(p, std::ios::app);
                    out << "UNFOLD CALL " << anatomy::current->id << " BEFORE " << e
                        << "\nAFTER " << result << "\n";
                }
            }
            return some_expr(result);
        } else {
            return none_expr();
        }
    } else {
        auto result = unfold_definition_core(e);
        if (result) anatomy::r35_operation("delta-constant", e, *result);
        return result;
    }
}

expr mk_bool_true();
expr mk_bool_false();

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
        if (auto v = reduce_nat(t1)) {
            anatomy::r35_operation("nat", t1, *v);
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
    if (!d_t && !d_s) {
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
        } else {
            t_n = whnf_core(*unfold_definition(t_n), false, true);
        }
    } else if (!d_t && d_s) {
        /* If `t_n` is a projection application, we try to unfold it instead. See comment above. */
        if (auto t_n_new = try_unfold_proj_app(t_n)) {
            t_n = *t_n_new;
        } else {
            s_n = whnf_core(*unfold_definition(s_n), false, true);
        }
    } else {
        int c = compare(d_t->get_hints(), d_s->get_hints());
        if (c < 0) {
            t_n = whnf_core(*unfold_definition(t_n), false, true);
        } else if (c > 0) {
            s_n = whnf_core(*unfold_definition(s_n), false, true);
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
                        return reduction_status::DefEqual;
                    } else {
                        cache_failure(t_n, s_n);
                    }
                }
            }
            t_n = whnf_core(*unfold_definition(t_n), false, true);
            s_n = whnf_core(*unfold_definition(s_n), false, true);
        }
    }
    switch (quick_is_def_eq(t_n, s_n)) {
    case l_true:  return reduction_status::DefEqual;
    case l_false: return reduction_status::DefDiff;
    case l_undef: return reduction_status::Continue;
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
    anatomy::r35_ctx_scope r35_context(m_lctx);
    anatomy::comparison anatomy_scope(t, s);
    anatomy::r35_dag_mode(anatomy_scope.id, m_eager_reduce, m_definition_safety);
    auto anatomy_finish = [&](bool result, anatomy::branch b) { anatomy_scope.finish(result, b); return result; };
    scope_rec_depth guard;
    check_system("is_definitionally_equal", /* do_check_interrupted */ true);
    lbool r = quick_is_def_eq(t, s);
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
}
}
