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
#include <functional>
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
namespace anatomy { static void capture_selected_expr(std::FILE *, char const *, expr const &); }
namespace hsf {
static thread_local bool busy = false;
static thread_local uint64_t recursive_calls = 0;
static thread_local bool root_probe = false;
static thread_local uint64_t hom_count = 0, map_count = 0, quot_count = 0;
static thread_local std::unordered_map<uint64_t, std::vector<std::pair<expr, expr>>> map_pairs;

static uint64_t pair_key(expr const & left, expr const & right) {
    return (static_cast<uint64_t>(hash(left)) << 32) | hash(right);
}

static bool contextual_args_match(expr const & left, expr const & right, unsigned family) {
    buffer<expr> largs, rargs;
    get_app_args(left, largs);
    get_app_args(right, rargs);
    if (family == 1) {
        if (largs.size() != 6 || rargs.size() != 8) return false;
        for (unsigned i = 0; i < 4; ++i)
            if (!is_bi_equal(largs[i], rargs[i + 4])) return false;
        buffer<expr> grothendieck_args;
        get_app_args(rargs[3], grothendieck_args);
        if (grothendieck_args.size() != 2 ||
            !is_bi_equal(grothendieck_args[0], largs[4])) return false;
        buffer<expr> ring_args;
        get_app_args(grothendieck_args[1], ring_args);
        return ring_args.size() == 2 && is_bi_equal(ring_args[0], largs[4]) &&
            is_bi_equal(ring_args[1], largs[5]);
    }
    if (family == 2) {
        if (largs.size() != 2 || rargs.size() != 2 ||
            !is_bi_equal(largs[0], rargs[0])) return false;
        buffer<expr> ring_args;
        get_app_args(rargs[1], ring_args);
        return ring_args.size() == 2 && is_bi_equal(ring_args[0], largs[0]) &&
            is_bi_equal(ring_args[1], largs[1]);
    }
    return false;
}

static unsigned proof_family(expr const & e, bool right) {
    if (!is_app(e)) return 0;
    expr const & fn = get_app_fn(e);
    if (!is_constant(fn)) return 0;
    buffer<expr> args;
    get_app_args(e, args);
    std::string name = const_name(fn).to_string();
    if (right) {
        if (name == "CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall" && args.size() == 8) return 1;
        if ((name == "CategoryTheory.instIsGrothendieckAbelianModuleCat" ||
            name == "instIsGrothendieckAbelianModuleCat") && args.size() == 2) return 2;
    } else {
        if (name == "HistoricalR2.realInlineCone._proof_1" && args.size() == 6) return 1;
        if (name == "HistoricalR2.realInlineCone._proof_3" && args.size() == 2) return 2;
    }
    return 0;
}

struct variant {
    expr value;
    unsigned p1 = 0, p3 = 0;
    bool valid = true, typed = false, type_defeq = false;
};

static variant align(expr const & left, expr const & right, unsigned mask,
                     environment const & env, local_ctx const & lctx,
                     definition_safety safety, std::FILE * prop, bool root_expression) {
    variant out{left};
    if (!mask) {
        out.typed = out.type_defeq = true;
        return out;
    }
    std::vector<expr> candidates[3];
    for_each(right, [&](expr const & e) {
        unsigned family = proof_family(e, true);
        if (family) candidates[family].push_back(e);
        return true;
    });
    type_checker check(env, lctx, nullptr, safety);
    bool logged[3] = {false, false, false};
    out.value = replace(left, [&](expr const & e) -> optional<expr> {
        unsigned family = proof_family(e, false);
        if (!family || !(mask & family)) return none_expr();
        optional<expr> original_type;
        if (!root_expression) original_type = check.infer(e);
        optional<expr> selected;
        for (expr const & candidate : candidates[family]) {
            if (root_expression && !contextual_args_match(e, candidate, family)) continue;
            if (!root_expression) {
                expr candidate_type = check.infer(candidate);
                if (!check.is_def_eq(*original_type, candidate_type)) continue;
            }
            if (selected && !is_bi_equal(*selected, candidate)) {
                out.valid = false;
                return none_expr();
            }
            selected = candidate;
        }
        if (selected) {
            if (!root_expression) {
                expr replacement_type = check.infer(*selected);
                if (!check.is_prop(*original_type) || !check.is_prop(replacement_type)) {
                    out.valid = false;
                    return none_expr();
                }
                if (prop && !logged[family]) {
                    std::fprintf(prop, "P%u leftTypeHash=%u rightTypeHash=%u typesDefEq=true\n",
                                 family == 1 ? 1 : 3, hash(*original_type), hash(replacement_type));
                    anatomy::capture_selected_expr(prop, family == 1 ? "P1_LEFT_TYPE" : "P3_LEFT_TYPE", *original_type);
                    anatomy::capture_selected_expr(prop, family == 1 ? "P1_RIGHT_TYPE" : "P3_RIGHT_TYPE", replacement_type);
                    logged[family] = true;
                }
            }
            if (family == 1) ++out.p1; else ++out.p3;
            return *selected;
        }
        out.valid = false;
        return none_expr();
    }, false);
    if (out.valid && ((mask & 1) == 0 || out.p1) && ((mask & 2) == 0 || out.p3)) {
        expr original_type = check.infer(left);
        expr variant_type = check.infer(out.value);
        out.typed = true;
        out.type_defeq = check.is_def_eq(original_type, variant_type);
    }
    return out;
}
}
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
static thread_local bool ic_suppress = false;
static int mode() {
    if (ic_suppress) return 0;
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
struct hgpf_expr_hash {
    size_t operator()(expr const & e) const { return hash(e); }
};
struct hgpf_dag {
    std::FILE * stream;
    std::unordered_map<expr, uint64_t, hgpf_expr_hash> ids;
    uint64_t next_id = 0;
    explicit hgpf_dag(char const * path) {
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        stream = popen(command.c_str(), "w");
    }
    ~hgpf_dag() { if (stream) pclose(stream); }
    uint64_t emit(expr const & e) {
        auto found = ids.find(e);
        if (found != ids.end()) return found->second;
        expr hole = mk_bvar(0);
        expr skeleton = e;
        std::vector<uint64_t> children;
        switch (e.kind()) {
        case expr_kind::App:
            children = {emit(app_fn(e)), emit(app_arg(e))};
            skeleton = mk_app(hole, hole);
            break;
        case expr_kind::Lambda:
        case expr_kind::Pi:
            children = {emit(binding_domain(e)), emit(binding_body(e))};
            skeleton = mk_binding(e.kind(), binding_name(e), hole, hole, binding_info(e));
            break;
        case expr_kind::Let:
            children = {emit(let_type(e)), emit(let_value(e)), emit(let_body(e))};
            skeleton = mk_let(let_name(e), hole, hole, hole, let_nondep(e));
            break;
        case expr_kind::MData:
            children = {emit(mdata_expr(e))};
            skeleton = mk_mdata(mdata_data(e), hole);
            break;
        case expr_kind::Proj:
            children = {emit(proj_expr(e))};
            skeleton = mk_proj(proj_sname(e), proj_idx(e), hole);
            break;
        default:
            break;
        }
        uint64_t id = ++next_id;
        ids.emplace(e, id);
        std::fprintf(stream, "HGPF_NODE id=%llu kind=%u hash=%llu children=",
            static_cast<unsigned long long>(id), static_cast<unsigned>(e.kind()),
            static_cast<unsigned long long>(hash(e)));
        for (size_t i = 0; i < children.size(); ++i)
            std::fprintf(stream, "%s%llu", i ? "," : "",
                static_cast<unsigned long long>(children[i]));
        std::fprintf(stream, "\n");
        capture_selected_expr(stream, "NODE", skeleton);
        return id;
    }
};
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
struct ca_pair {
    expr left, right;
    bool operator==(ca_pair const & p) const { return left == p.left && right == p.right; }
};
struct ca_pair_hash {
    size_t operator()(ca_pair const & p) const {
        return (static_cast<size_t>(hash(p.left)) << 1) ^ hash(p.right);
    }
};
static thread_local std::unordered_map<ca_pair, uint64_t, ca_pair_hash> ca_pairs;
static thread_local uint64_t ca_next_pair = 0, ca_census_seen = 0, ca_census_capped = 0;
static bool fm_selected_id(char const * list, uint64_t id) {
    if (!list) return false;
    while (*list) {
        char * end = nullptr;
        unsigned long long n = std::strtoull(list, &end, 10);
        if (end == list) return false;
        if (n == id) return true;
        list = end;
        if (*list == ',') ++list;
        else if (*list) return false;
    }
    return false;
}
struct fm_origin {
    unsigned step;
    uint64_t call;
    size_t heartbeats;
    size_t start;
    size_t end;
};
static thread_local unsigned fm_step = 0;
static thread_local unsigned fm_order = 0;
static thread_local uint64_t fm_cross_hits = 0, fm_cross_logged = 0;
static thread_local std::unordered_map<expr_pair, fm_origin, expr_pair_hash, expr_pair_eq> fm_origins;
static thread_local std::unordered_set<expr_pair, expr_pair_hash, expr_pair_eq> fm_logged_keys;
static thread_local std::vector<expr> fm_m1_fvars, fm_m1_types, fm_m1_pair;
static std::FILE * fm_cache_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("DCC_FM_CACHE_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        return popen(command.c_str(), "w");
    }();
    return f;
}
static expr_pair fm_key(expr const & t, expr const & s) {
    return hash(t) <= hash(s) ? mk_pair(t, s) : mk_pair(s, t);
}
static std::FILE * ca_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("DCC_CA_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        return popen(command.c_str(), "w");
    }();
    return f;
}
static std::FILE * ic_census_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("DCC_IC_CENSUS_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        std::FILE * stream = popen(command.c_str(), "w");
        if (stream)
            std::fprintf(stream, "call\tparent\tdepth\tmapRegion\tmajor\tleftHead\trightHead\tleftHash\trightHash\tstart\tend\tinclusive\texclusive\tstrategy\tchildKind\tchildIndex\tcacheHits\tresult\n");
        return stream;
    }();
    return f;
}
static std::FILE * ic_hom_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("DCC_IC_HOM_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        std::FILE * stream = popen(command.c_str(), "w");
        if (stream)
            std::fprintf(stream, "call\tparent\tdepth\texactPairId\tcontextDigest\talphaLeftHash\talphaRightHash\tleftUniverse\trightUniverse\tleftCategory\trightCategory\tleftCategoryInstance\trightCategoryInstance\tleftPreadditive\trightPreadditive\tleftSource\trightSource\tleftTarget\trightTarget\n");
        return stream;
    }();
    return f;
}
static std::FILE * resv_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("RESV_HOM_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        std::FILE * stream = popen(command.c_str(), "w");
        if (stream)
            std::fprintf(stream, "root\tcall\tparent\tdepth\tmaxDepth\tleftHash\trightHash\tleftHead\trightHead\tstartHB\tendHB\tinclusiveHB\tdisjointHB\tinclusiveCalls\tdisjointCalls\tinclusiveNs\tdisjointNs\tchildKind\tchildIndex\targPairs\tparentPath\n");
        return stream;
    }();
    return f;
}
static std::FILE * qlhg_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("QLHG_HOM_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        std::FILE * stream = popen(command.c_str(), "w");
        if (stream)
            std::fprintf(stream, "root\tcall\tcontextId\tcontextHash\tcontextCount\twholeId\tsourceId\ttargetId\tjointId\tcategoryId\tcategoryInstanceId\tpreadditiveId\talphaSourceLeftHash\talphaSourceRightHash\talphaTargetLeftHash\talphaTargetRightHash\trawSourceEq\trawTargetEq\trawCategoryInstanceEq\trawPreadditiveEq\talignedSourceEq\talignedTargetEq\n");
        return stream;
    }();
    return f;
}
static std::FILE * qlhg_frame_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("QLHG_FRAME_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        std::FILE * stream = popen(command.c_str(), "w");
        if (stream)
            std::fprintf(stream, "root\towner\tcall\tparent\tdepth\trole\tleftHead\trightHead\tleftHash\trightHash\tchildKind\tchildIndex\tstrategy\tresult\tchildren\tcacheAttempts\tcacheHits\tinclusiveHB\texclusiveHB\tinclusiveNs\texclusiveNs\treductionNs\n");
        return stream;
    }();
    return f;
}
static std::FILE * qlhg_path_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("QLHG_PATH_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        std::FILE * stream = popen(command.c_str(), "w");
        if (stream)
            std::fprintf(stream, "root\tcall\tparent\tdepth\tleftHead\trightHead\tleftHash\trightHash\tchildKind\tchildIndex\tstrategy\tresult\tchildren\tinclusiveHB\tinclusiveNs\treductionNs\n");
        return stream;
    }();
    return f;
}
static std::FILE * resv_ident_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("RESV_IDENT_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        return popen(command.c_str(), "w");
    }();
    return f;
}
static std::FILE * resv_hash_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("RESV_HASH_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        std::FILE * stream = popen(command.c_str(), "w");
        if (stream)
            std::fprintf(stream, "root\tcall\tleftHash\trightHash\tleftTypeHash\trightTypeHash\tcontextDigest\tcontextCount\tcontextIdentifiers\n");
        return stream;
    }();
    return f;
}
static bool resv_is_hom(expr const & e) {
    static name const target = name(name(name("CategoryTheory"), "Preadditive"), "homGroup");
    expr const & fn = get_app_fn(e);
    return is_constant(fn) && const_name(fn) == target;
}
static std::FILE * ca_type_stream() {
    static std::FILE * f = [] {
        char const * path = std::getenv("DCC_CA_TYPE_LOG");
        if (!path || !*path) return static_cast<std::FILE *>(nullptr);
        std::string command = "zstd -q -T1 -c > '" + std::string(path) + "'";
        return popen(command.c_str(), "w");
    }();
    return f;
}
static void ca_skeleton(expr const & e, unsigned depth, std::string & out) {
    if (out.size() > 16000) return;
    out += head(e);
    if (!depth) {
        out += "#" + std::to_string(hash(e));
    } else if (is_app(e)) {
        buffer<expr> args;
        get_app_args(e, args);
        out += "(";
        for (unsigned i = 0; i < args.size(); ++i) {
            if (i) out += ", ";
            ca_skeleton(args[i], depth - 1, out);
            if (out.size() > 16000) { out += "..."; break; }
        }
        out += ")";
    } else if (is_binding(e)) {
        out += "[" + binding_name(e).to_string() + ": ";
        ca_skeleton(binding_domain(e), depth - 1, out);
        out += "]=>";
        ca_skeleton(binding_body(e), depth - 1, out);
    } else if (is_proj(e)) {
        out += "[" + proj_sname(e).to_string() + "](";
        ca_skeleton(proj_expr(e), depth - 1, out);
        out += ")";
    }
}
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
    comparison * resv_owner = nullptr;
    bool resv_hom = false;
    unsigned resv_max_depth = 0;
    size_t resv_nested_hb = 0;
    uint64_t resv_nested_calls = 0, resv_nested_ns = 0;
    size_t ca_hb_children = 0, qlhg_child_hb = 0, hgpf_path_child_hb = 0;
    uint64_t hgpf_path_child_calls = 0;
    unsigned qlhg_cache_attempts = 0, qlhg_cache_hits = 0, qlhg_role = 0;
    unsigned ca_region = 0, ca_major = 0, ca_cache_hits = 0;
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
        ca_region = parent ? parent->ca_region : 0;
        ca_major = parent ? parent->ca_major : 0;
        if (ca_stream() && root_id() == 1843) {
            if (id == 589656) {
                ca_region = 1;
                ca_major = 1;
            }
            if (id == 14506855) {
                ca_region = 2;
                ca_major = 2;
            }
            if (id == 15290999)
                ca_major = 3;
            if (id == 27835600)
                ca_major = 4;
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
        static bool const resv_enabled = std::getenv("RESV_HOM_LOG") != nullptr;
        if (resv_enabled) {
            resv_hom = resv_is_hom(t) || resv_is_hom(s);
            resv_owner = resv_hom ? this : parent ? parent->resv_owner : nullptr;
            if (resv_owner)
                resv_owner->resv_max_depth = std::max(resv_owner->resv_max_depth, depth);
        }
        if (resv_owner && !resv_hom) {
            qlhg_role = parent ? parent->qlhg_role : 0;
            if (parent == resv_owner && child_kind == "argument") {
                buffer<expr> la, ra;
                get_app_args(resv_owner->left, la);
                get_app_args(resv_owner->right, ra);
                if (la.size() == 5 && ra.size() == 5 && t == la[3] && s == ra[3])
                    qlhg_role = 1;
                else if (la.size() == 5 && ra.size() == 5 && t == la[4] && s == ra[4])
                    qlhg_role = 2;
                else if (head(t) == "Quiver.Hom" && head(s) == "Quiver.Hom")
                    qlhg_role = 3;
                else
                    qlhg_role = 4;
            } else if (parent == resv_owner && child_kind == "function-head") {
                qlhg_role = 6;
            }
        }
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
        if (ca_region) {
            size_t hb_end = get_kernel_heartbeat();
            size_t hb = hb_end >= hb_start ? hb_end - hb_start : 0;
            if (parent && parent->ca_region == ca_region) parent->ca_hb_children += hb;
            if (std::FILE * census = ic_census_stream()) {
                std::fprintf(census, "%llu\t%llu\t%u\t%u\t%u\t%s\t%s\t%llu\t%llu\t%zu\t%zu\t%zu\t%zu\t%s\t%s\t%u\t%u\t%s\n",
                    static_cast<unsigned long long>(id),
                    static_cast<unsigned long long>(parent ? parent->id : 0), depth,
                    ca_region, ca_major, head(left).c_str(), head(right).c_str(),
                    static_cast<unsigned long long>(left_hash),
                    static_cast<unsigned long long>(right_hash), hb_start, hb_end, hb,
                    hb >= ca_hb_children ? hb - ca_hb_children : 0,
                    branch_names[outcome], child_kind.c_str(), child_index, ca_cache_hits,
                    completed && result ? "true" : "false");
            }
            bool comp = head(left) == "CategoryTheory.CategoryStruct.comp" &&
                        head(right) == "CategoryTheory.CategoryStruct.comp";
            if (comp) ++ca_census_seen;
            if (!children && completed && result && left_hash != right_hash) {
                static thread_local unsigned sample_count[5][Count][2] = {};
                unsigned major = std::min(ca_major, 4u);
                unsigned cache = ca_cache_hits ? 1 : 0;
                if (sample_count[major][outcome][cache]++ < 3) {
                    if (std::FILE * f = ca_stream()) {
                        std::string ls, rs;
                        ca_skeleton(left, 1, ls);
                        ca_skeleton(right, 1, rs);
                        std::fprintf(f, "TERMINAL\t%u\t%llu\t%llu\t%u\t%s\t%u\t%llu\t%llu\t%s\t%s\n",
                            ca_region, static_cast<unsigned long long>(id),
                            static_cast<unsigned long long>(parent ? parent->id : 0),
                            major, branch_names[outcome], ca_cache_hits,
                            static_cast<unsigned long long>(left_hash),
                            static_cast<unsigned long long>(right_hash), ls.c_str(), rs.c_str());
                    }
                }
            }
            if (comp || hb >= 100000 || id == 589656 || id == 14506855) {
                uint64_t pair_id = 0;
                if (comp && ca_census_seen <= 250000) {
                    auto result = ca_pairs.emplace(ca_pair{left, right}, ca_next_pair + 1);
                    if (result.second) ++ca_next_pair;
                    pair_id = result.first->second;
                } else if (comp) {
                    ++ca_census_capped;
                }
                if (std::FILE * f = ca_stream()) {
                    std::fprintf(f, "EVENT\t%u\t%llu\t%llu\t%llu\t%s\t%s\t%llu\t%llu\t%zu\t%zu\t%zu\t%llu\t%s\t%s\t%s\t%u\t%u\t%llu\n",
                        ca_region, static_cast<unsigned long long>(id),
                        static_cast<unsigned long long>(parent ? parent->id : 0),
                        static_cast<unsigned long long>(data.calls - id + 1),
                        head(left).c_str(), head(right).c_str(),
                        static_cast<unsigned long long>(left_hash),
                        static_cast<unsigned long long>(right_hash), hb_start, hb_end, hb,
                        static_cast<unsigned long long>(pair_id),
                        branch_names[outcome], child_kind.c_str(),
                        parent ? head(parent->left).c_str() : "none",
                        child_index, ca_cache_hits,
                        static_cast<unsigned long long>(hb >= ca_hb_children ? hb - ca_hb_children : 0));
                    if (comp) {
                        std::vector<comparison const *> chain;
                        for (auto const * p = parent; p && p->ca_region == ca_region; p = p->parent)
                            chain.push_back(p);
                        std::fprintf(f, "ANCESTRY\t%llu\t", static_cast<unsigned long long>(id));
                        for (auto it = chain.rbegin(); it != chain.rend(); ++it)
                            std::fprintf(f, "%llu:%s/", static_cast<unsigned long long>((*it)->id),
                                head((*it)->left).c_str());
                        std::fprintf(f, "%llu:%s\n", static_cast<unsigned long long>(id),
                            head(left).c_str());
                        buffer<expr> la, ra;
                        get_app_args(left, la);
                        get_app_args(right, ra);
                        for (unsigned i = 0; i < la.size() && i < ra.size(); ++i)
                            std::fprintf(f, "ARG\t%llu\t%u\t%s\t%s\t%llu\t%llu\t%s\n",
                                static_cast<unsigned long long>(id), i,
                                head(la[i]).c_str(), head(ra[i]).c_str(),
                                static_cast<unsigned long long>(hash(la[i])),
                                static_cast<unsigned long long>(hash(ra[i])),
                                la[i] == ra[i] ? "equal" : "different");
                    }
                    if (id == 589656 || id == 15290999 || id == 27835600) {
                        std::string ls, rs;
                        ca_skeleton(left, 3, ls);
                        ca_skeleton(right, 3, rs);
                        std::fprintf(f, "OPERAND\t%llu\tLEFT\t%s\nOPERAND\t%llu\tRIGHT\t%s\n",
                            static_cast<unsigned long long>(id), ls.c_str(),
                            static_cast<unsigned long long>(id), rs.c_str());
                    }
                }
            }
        }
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
        static bool const hgpf_path_enabled = std::getenv("HGPF_PATH_COST_LOG") != nullptr;
        size_t const hgpf_path_hb = hgpf_path_enabled ? get_kernel_heartbeat() - hb_start : 0;
        uint64_t const hgpf_path_calls = data.calls - id + 1;
        if (hgpf_path_enabled && enabled && !resv_owner &&
            fm_selected_id(std::getenv("HGPF_PATH_TARGET_ROOTS"), root_id())) {
            static thread_local hgpf_dag path_cost(std::getenv("HGPF_PATH_COST_LOG"));
            if (path_cost.stream)
                std::fprintf(path_cost.stream,
                    "HGPF_PATH root=%llu call=%llu parent=%llu depth=%u left=%s right=%s leftHash=%llu rightHash=%llu childKind=%s childIndex=%u strategy=%s result=%s inclusiveHB=%zu exclusiveHB=%zu inclusiveNs=%llu exclusiveNs=%llu reductionNs=%llu inclusiveCalls=%llu exclusiveCalls=%llu\n",
                    static_cast<unsigned long long>(root_id()),
                    static_cast<unsigned long long>(id),
                    static_cast<unsigned long long>(parent ? parent->id : 0), depth,
                    head(left).c_str(), head(right).c_str(),
                    static_cast<unsigned long long>(left_hash),
                    static_cast<unsigned long long>(right_hash), child_kind.c_str(),
                    child_index, branch_names[outcome], completed && result ? "true" : "false",
                    hgpf_path_hb, hgpf_path_hb >= hgpf_path_child_hb ? hgpf_path_hb - hgpf_path_child_hb : 0,
                    static_cast<unsigned long long>(inclusive),
                    static_cast<unsigned long long>(inclusive >= child_ns ? inclusive - child_ns : 0),
                    static_cast<unsigned long long>(reduce_ns),
                    static_cast<unsigned long long>(hgpf_path_calls),
                    static_cast<unsigned long long>(hgpf_path_calls >= hgpf_path_child_calls ? hgpf_path_calls - hgpf_path_child_calls : 0));
        }
        if (std::getenv("QLHG_PATH_LOG") && fm_selected_id(std::getenv("QLHG_PATH_CALLS"), id)) {
            if (std::FILE * f = qlhg_path_stream())
                std::fprintf(f, "%llu\t%llu\t%llu\t%u\t%s\t%s\t%llu\t%llu\t%s\t%u\t%s\t%s\t%u\t%zu\t%llu\t%llu\n",
                    static_cast<unsigned long long>(root_id()),
                    static_cast<unsigned long long>(id),
                    static_cast<unsigned long long>(parent ? parent->id : 0),
                    depth, head(left).c_str(), head(right).c_str(),
                    static_cast<unsigned long long>(left_hash),
                    static_cast<unsigned long long>(right_hash),
                    child_kind.c_str(), child_index, branch_names[outcome],
                    completed && result ? "true" : "false", children,
                    get_kernel_heartbeat() - hb_start,
                    static_cast<unsigned long long>(inclusive),
                    static_cast<unsigned long long>(reduce_ns));
        }
        if (std::getenv("QLHG_FRAME_LOG")) {
            size_t const end_hb = get_kernel_heartbeat();
            size_t const hb = end_hb >= hb_start ? end_hb - hb_start : 0;
            if (parent) parent->qlhg_child_hb += hb;
            if (resv_owner) {
                if (std::FILE * f = qlhg_frame_stream())
                    std::fprintf(f, "%llu\t%llu\t%llu\t%llu\t%u\t%u\t%s\t%s\t%llu\t%llu\t%s\t%u\t%s\t%s\t%u\t%u\t%u\t%zu\t%zu\t%llu\t%llu\t%llu\n",
                        static_cast<unsigned long long>(root_id()),
                        static_cast<unsigned long long>(resv_owner->id),
                        static_cast<unsigned long long>(id),
                        static_cast<unsigned long long>(parent ? parent->id : 0),
                        depth, qlhg_role, head(left).c_str(), head(right).c_str(),
                        static_cast<unsigned long long>(left_hash),
                        static_cast<unsigned long long>(right_hash),
                        child_kind.c_str(), child_index, branch_names[outcome],
                        completed && result ? "true" : "false", children,
                        qlhg_cache_attempts, qlhg_cache_hits, hb,
                        hb >= qlhg_child_hb ? hb - qlhg_child_hb : 0,
                        static_cast<unsigned long long>(inclusive),
                        static_cast<unsigned long long>(inclusive >= child_ns ? inclusive - child_ns : 0),
                        static_cast<unsigned long long>(reduce_ns));
            }
        }
        if (resv_hom) {
            size_t const end_hb = get_kernel_heartbeat();
            size_t const hb = end_hb >= hb_start ? end_hb - hb_start : 0;
            uint64_t const calls = data.calls - id + 1;
            std::vector<comparison const *> ancestors;
            for (comparison const * p = parent; p; p = p->parent) ancestors.push_back(p);
            std::string parent_path;
            for (auto it = ancestors.rbegin(); it != ancestors.rend(); ++it) {
                if (!parent_path.empty()) parent_path += '/';
                parent_path += std::to_string((*it)->id) + ':' + head((*it)->left);
            }
            buffer<expr> left_args, right_args;
            get_app_args(left, left_args);
            get_app_args(right, right_args);
            std::string arg_pairs;
            for (unsigned i = 0; i < left_args.size() && i < right_args.size(); ++i) {
                if (!arg_pairs.empty()) arg_pairs += ',';
                arg_pairs += std::to_string(hash(left_args[i])) + ':' +
                    std::to_string(hash(right_args[i]));
            }
            if (std::FILE * f = resv_stream())
                std::fprintf(f, "%llu\t%llu\t%llu\t%u\t%u\t%llu\t%llu\t%s\t%s\t%zu\t%zu\t%zu\t%zu\t%llu\t%llu\t%llu\t%llu\t%s\t%u\t%s\t%s\n",
                    static_cast<unsigned long long>(root_id()),
                    static_cast<unsigned long long>(id),
                    static_cast<unsigned long long>(parent ? parent->id : 0),
                    depth, resv_max_depth,
                    static_cast<unsigned long long>(left_hash),
                    static_cast<unsigned long long>(right_hash),
                    head(left).c_str(), head(right).c_str(), hb_start, end_hb, hb,
                    hb >= resv_nested_hb ? hb - resv_nested_hb : 0,
                    static_cast<unsigned long long>(calls),
                    static_cast<unsigned long long>(calls >= resv_nested_calls ? calls - resv_nested_calls : 0),
                    static_cast<unsigned long long>(inclusive),
                    static_cast<unsigned long long>(inclusive >= resv_nested_ns ? inclusive - resv_nested_ns : 0),
                    child_kind.c_str(), child_index, arg_pairs.c_str(), parent_path.c_str());
            for (comparison * p = parent; p; p = p->parent) {
                if (p->resv_hom) {
                    p->resv_nested_hb += hb;
                    p->resv_nested_calls += calls;
                    p->resv_nested_ns += inclusive;
                    p->resv_max_depth = std::max(p->resv_max_depth, resv_max_depth);
                    break;
                }
            }
        }
        if (!parent && std::getenv("RESV_ROOT_LOG"))
            std::fprintf(stderr, "RESV_ROOT root=%llu leftHash=%llu rightHash=%llu hb=%zu calls=%llu wallNs=%llu startNs=%llu endNs=%llu maxDepth=%llu result=%s\n",
                static_cast<unsigned long long>(root_id()),
                static_cast<unsigned long long>(left_hash),
                static_cast<unsigned long long>(right_hash),
                get_kernel_heartbeat() >= hb_start ? get_kernel_heartbeat() - hb_start : 0,
                static_cast<unsigned long long>(data.calls),
                static_cast<unsigned long long>(inclusive),
                static_cast<unsigned long long>(std::chrono::duration_cast<ns>(start.time_since_epoch()).count()),
                static_cast<unsigned long long>(std::chrono::duration_cast<ns>(clock::now().time_since_epoch()).count()),
                static_cast<unsigned long long>(data.max_depth),
                completed && result ? "true" : "false");
        uint64_t exclusive = inclusive > child_ns + reduce_ns ? inclusive - child_ns - reduce_ns : 0;
        if (reduction_child_ns && parent == reduction_owner) *reduction_child_ns += inclusive;
        current = parent;
        if (parent) {
            parent->child_ns += inclusive;
            if (hgpf_path_enabled) {
                parent->hgpf_path_child_hb += hgpf_path_hb;
                parent->hgpf_path_child_calls += hgpf_path_calls;
            }
        }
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
        bool const light = std::getenv("DCC_FM_LIGHT") != nullptr;
        bool const keep_context = !light ||
            anatomy::fm_selected_id(std::getenv("DCC_FM_CONTEXT_CALLS"), call.id);
        std::fprintf(f, "DCC_HB_SELECTED label=%s root=%llu call=%llu parent=%llu counter=%zu leftHash=%llu rightHash=%llu\n",
            label, static_cast<unsigned long long>(anatomy::root_id()),
            static_cast<unsigned long long>(call.id),
            static_cast<unsigned long long>(call.parent ? call.parent->id : 0),
            get_kernel_heartbeat(), static_cast<unsigned long long>(call.left_hash),
            static_cast<unsigned long long>(call.right_hash));
        anatomy::capture_selected_expr(f, "LEFT", call.left);
        anatomy::capture_selected_expr(f, "RIGHT", call.right);
        buffer<expr> left_args, right_args;
        get_app_args(call.left, left_args);
        get_app_args(call.right, right_args);
        std::fprintf(f, "ARGUMENT_COUNT left=%zu right=%zu\n", left_args.size(), right_args.size());
        for (unsigned i = 0; i < left_args.size() && i < right_args.size(); ++i) {
            std::fprintf(f, "ARGUMENT index=%u leftHead=%s rightHead=%s leftHash=%llu rightHash=%llu exactEqual=%s\n",
                i, anatomy::head(left_args[i]).c_str(), anatomy::head(right_args[i]).c_str(),
                static_cast<unsigned long long>(hash(left_args[i])),
                static_cast<unsigned long long>(hash(right_args[i])),
                left_args[i] == right_args[i] ? "true" : "false");
            if (anatomy::head(call.left) == "Quot.lift" ||
                (anatomy::fm_selected_id(std::getenv("DCC_FM_FULL_ARGS_CALLS"), call.id) &&
                 (i == 5 || i == 6))) {
                std::string left_summary, right_summary;
                anatomy::ca_skeleton(left_args[i], 3, left_summary);
                anatomy::ca_skeleton(right_args[i], 3, right_summary);
                std::fprintf(f, "ARG_SKELETON index=%u left=%s right=%s\n",
                    i, left_summary.c_str(), right_summary.c_str());
                anatomy::capture_selected_expr(f, "ARG_LEFT", left_args[i]);
                anatomy::capture_selected_expr(f, "ARG_RIGHT", right_args[i]);
            }
        }
        if (call.parent && keep_context) {
            anatomy::capture_selected_expr(f, "PARENT_LEFT", call.parent->left);
            anatomy::capture_selected_expr(f, "PARENT_RIGHT", call.parent->right);
        }
        if (keep_context) {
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
    if (anatomy::current && anatomy::current->resv_owner && std::getenv("QLHG_FRAME_LOG")) {
        ++anatomy::current->qlhg_cache_attempts;
        if (found) ++anatomy::current->qlhg_cache_hits;
    }
    if (found && anatomy::current && anatomy::current->ca_region)
        ++anatomy::current->ca_cache_hits;
    if (found && anatomy::fm_step) {
        auto it = anatomy::fm_origins.find(anatomy::fm_key(t, s));
        if (it != anatomy::fm_origins.end() && it->second.step < anatomy::fm_step) {
            ++anatomy::fm_cross_hits;
            if (anatomy::fm_cross_logged < 10000 &&
                anatomy::fm_logged_keys.insert(anatomy::fm_key(t, s)).second) {
                ++anatomy::fm_cross_logged;
                std::string left, right;
                anatomy::ca_skeleton(t, 2, left);
                anatomy::ca_skeleton(s, 2, right);
                if (std::FILE * f = anatomy::fm_cache_stream()) {
                    std::fprintf(f, "HIT\t%u\t%u\t%llu\t%llu\t%llu\t%llu\t%zu\t%llu\t%llu\t%s\t%s\n",
                        anatomy::fm_order, anatomy::fm_step,
                        static_cast<unsigned long long>(anatomy::current ? anatomy::current->id : 0),
                        static_cast<unsigned long long>(anatomy::current && anatomy::current->parent ? anatomy::current->parent->id : 0),
                        static_cast<unsigned long long>(it->second.step),
                        static_cast<unsigned long long>(it->second.call), it->second.heartbeats,
                        static_cast<unsigned long long>(hash(t)),
                        static_cast<unsigned long long>(hash(s)), left.c_str(), right.c_str());
                    std::vector<anatomy::comparison const *> chain;
                    for (auto const * p = anatomy::current; p && chain.size() < 32; p = p->parent)
                        chain.push_back(p);
                    std::fprintf(f, "HIT_ANCESTRY\t%u\t%u\t%llu\t",
                        anatomy::fm_order, anatomy::fm_step,
                        static_cast<unsigned long long>(anatomy::current ? anatomy::current->id : 0));
                    for (auto it = chain.rbegin(); it != chain.rend(); ++it)
                        std::fprintf(f, "%llu:%s:%s:%u/",
                            static_cast<unsigned long long>((*it)->id),
                            anatomy::head((*it)->left).c_str(),
                            (*it)->child_kind.c_str(), (*it)->child_index);
                    std::fprintf(f, "\n");
                    std::fprintf(f, "HIT_SOURCE_INTERVAL\t%u\t%u\t%llu\t%zu\t%zu\n",
                        anatomy::fm_order, anatomy::fm_step,
                        static_cast<unsigned long long>(it->second.call),
                        it->second.start, it->second.end);
                    if (anatomy::fm_cross_logged <= 20) {
                        anatomy::capture_selected_expr(f, "CACHE_KEY_LEFT", t);
                        anatomy::capture_selected_expr(f, "CACHE_KEY_RIGHT", s);
                    }
                }
            }
        }
    }
    return found;
}

void type_checker::cache_success(expr const & t, expr const & s) {
    if (hash(t) <= hash(s))
        m_st->m_success.insert(mk_pair(t, s));
    else
        m_st->m_success.insert(mk_pair(s, t));
    if (anatomy::fm_step && std::getenv("DCC_QL_BETA_ORIGIN") && anatomy::current &&
        ((hash(t) == 4193529003ULL && hash(s) == 153009073ULL) ||
         (hash(s) == 4193529003ULL && hash(t) == 153009073ULL))) {
        size_t end = get_kernel_heartbeat();
        size_t start = anatomy::current->hb_start;
        anatomy::fm_origins.emplace(anatomy::fm_key(t, s), anatomy::fm_origin{
            anatomy::fm_step, anatomy::current->id, end - start, start, end});
    }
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
    bool const ql_selected = anatomy::current && std::getenv("DCC_QL_STRATEGY_LOG") &&
        anatomy::fm_selected_id(std::getenv("DCC_QL_STRATEGY_HASHES"), anatomy::current->left_hash);
    struct ql_delta_observer {
        expr & left;
        expr & right;
        uint64_t call;
        size_t before_left;
        size_t before_right;
        size_t start;
        std::string left_head;
        std::string right_head;
        std::string left_hint;
        std::string right_hint;
        char const * output;
        ql_delta_observer(expr & t, expr & s, bool selected, std::string const & th, std::string const & sh):
            left(t), right(s), call(selected && anatomy::current ? anatomy::current->id : 0),
            before_left(selected ? hash(t) : 0), before_right(selected ? hash(s) : 0),
            start(selected ? get_kernel_heartbeat() : 0),
            left_head(selected ? anatomy::head(t) : ""), right_head(selected ? anatomy::head(s) : ""),
            left_hint(th), right_hint(sh),
            output(selected ? std::getenv("DCC_QL_STRATEGY_LOG") : nullptr) {}
        ~ql_delta_observer() {
            if (!output) return;
            if (std::FILE * f = std::fopen(output, "a")) {
                std::fprintf(f, "%llu\t%zu\t%zu\t%s\t%s\t%s\t%s\t%llu\t%llu\t%s\t%s\t%zu\n",
                    static_cast<unsigned long long>(call), before_left, before_right,
                    left_head.c_str(), right_head.c_str(), left_hint.c_str(), right_hint.c_str(),
                    static_cast<unsigned long long>(hash(left)),
                    static_cast<unsigned long long>(hash(right)),
                    anatomy::head(left).c_str(), anatomy::head(right).c_str(),
                    get_kernel_heartbeat() - start);
                std::fclose(f);
            }
        }
    } ql_delta(t_n, s_n, ql_selected,
        ql_selected ? ns_hint(d_t) : "", ql_selected ? ns_hint(d_s) : "");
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
    if (hsf::busy) ++hsf::recursive_calls;
    if (hsf::root_probe) {
        if (anatomy::resv_is_hom(t) || anatomy::resv_is_hom(s)) ++hsf::hom_count;
        expr const & left_head = get_app_fn(t), & right_head = get_app_fn(s);
        static name const quot = name(name("Quot"), "lift");
        static name const functor = name(name(name("CategoryTheory"), "Functor"), "mk");
        if (is_constant(left_head) && is_constant(right_head) &&
            const_name(left_head) == quot && const_name(right_head) == quot)
            ++hsf::quot_count;
        if (is_constant(left_head) && is_constant(right_head) &&
            const_name(left_head) == functor && const_name(right_head) == functor) {
            buffer<expr> left_args, right_args;
            get_app_args(t, left_args);
            get_app_args(s, right_args);
            if (left_args.size() > 5 && right_args.size() > 5)
                hsf::map_pairs[hsf::pair_key(left_args[5], right_args[5])].emplace_back(
                    left_args[5], right_args[5]);
        }
        auto it = hsf::map_pairs.find(hsf::pair_key(t, s));
        if (it != hsf::map_pairs.end())
            for (auto const & pair : it->second)
                if (is_bi_equal(t, pair.first) && is_bi_equal(s, pair.second)) {
                    ++hsf::map_count;
                    break;
                }
    }
    anatomy::comparison anatomy_scope(t, s);
    static std::set<uint64_t> const hsf_pairs{557, 67445, 1766769, 1784688,
        1789986, 1815752, 1833671};
    bool hsf_root = std::getenv("HSF_ROOT_MODE") && anatomy::root_id() == 1843 &&
        anatomy_scope.id == 1;
    bool hsf_pair = std::getenv("HSF_PAIR_MODE") && anatomy::root_id() == 1843 &&
        hsf_pairs.count(anatomy_scope.id);
    if (!hsf::busy && (hsf_root || hsf_pair)) {
        hsf::busy = true;
        anatomy::ic_suppress = true;
        char const * path = std::getenv("HSF_MEASURE_LOG");
        std::FILE * f = path ? std::fopen(path, "a") : nullptr;
        std::FILE * prop = nullptr;
        if (hsf_pair && anatomy_scope.id == 557 && std::getenv("HSF_PROP_LOG"))
            prop = std::fopen(std::getenv("HSF_PROP_LOG"), "w");
        if (f) {
            for (unsigned mask = 0; mask < 4; ++mask) {
                std::FILE * type_log = mask == 3 ? prop : nullptr;
                hsf::variant v = hsf::align(t, s, mask, env(), m_lctx,
                    m_definition_safety, type_log, hsf_root);
                bool structural = is_bi_equal(v.value, s);
                bool result = false;
                size_t hb = 0;
                uint64_t calls = 0, wall = 0;
                if (!std::getenv("HSF_VALIDATE_ONLY") && v.valid && v.typed && v.type_defeq) {
                    type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                    hsf::recursive_calls = 0;
                    hsf::hom_count = hsf::map_count = hsf::quot_count = 0;
                    hsf::map_pairs.clear();
                    hsf::root_probe = hsf_root;
                    size_t start_hb = get_kernel_heartbeat();
                    auto start = std::chrono::steady_clock::now();
                    result = fresh.is_def_eq(v.value, s);
                    wall = std::chrono::duration_cast<std::chrono::nanoseconds>(
                        std::chrono::steady_clock::now() - start).count();
                    hb = get_kernel_heartbeat() - start_hb;
                    calls = hsf::recursive_calls;
                    hsf::root_probe = false;
                }
                std::fprintf(f, "%s\t%s\t%llu\t%u\t%u\t%u\t%s\t%zu\t%llu\t%llu\t%s\t%s\t%s\t%s\t%u\t%u\n",
                    hsf_root ? "root" : "pair", std::getenv("HSF_REPEAT") ? std::getenv("HSF_REPEAT") : "0",
                    static_cast<unsigned long long>(anatomy_scope.id), mask,
                    hash(t), hash(s), result ? "true" : "false", hb,
                    static_cast<unsigned long long>(calls),
                    static_cast<unsigned long long>(wall),
                    structural ? "true" : "false", v.valid ? "true" : "false",
                    v.typed ? "true" : "false", v.type_defeq ? "true" : "false",
                    v.p1, v.p3);
                std::fflush(f);
                if (hsf_root && std::getenv("HSF_ROUTE_LOG"))
                    if (std::FILE * route = std::fopen(std::getenv("HSF_ROUTE_LOG"), "a")) {
                        std::fprintf(route, "%s\t%u\t%llu\t%llu\t%llu\n",
                            std::getenv("HSF_REPEAT") ? std::getenv("HSF_REPEAT") : "0",
                            mask, static_cast<unsigned long long>(hsf::hom_count),
                            static_cast<unsigned long long>(hsf::map_count),
                            static_cast<unsigned long long>(hsf::quot_count));
                        std::fclose(route);
                    }
            }
            std::fclose(f);
        }
        if (prop) std::fclose(prop);
        anatomy::ic_suppress = false;
        hsf::busy = false;
        if (hsf_root || (hsf_pair && anatomy_scope.id == 1833671)) std::exit(0);
    }
    static bool const resv_hash_enabled = std::getenv("RESV_HASH_LOG") != nullptr;
    static thread_local bool resv_hash_busy = false;
    if (resv_hash_enabled && !resv_hash_busy && anatomy_scope.enabled &&
        (anatomy::resv_is_hom(t) || anatomy::resv_is_hom(s))) {
        resv_hash_busy = true;
        if (std::FILE * f = anatomy::resv_hash_stream()) {
            uint64_t digest = 1469598103934665603ULL;
            lean_object * locals = l_Lean_LocalContext_getFVars(m_lctx.to_obj_arg());
            size_t const count = lean_array_size(locals);
            std::string identifiers;
            for (size_t i = 0; i < count; ++i) {
                expr fv(lean_array_cptr(locals)[i], true);
                local_decl decl = m_lctx.get_local_decl(fv);
                uint64_t const name_hash = decl.get_name().hash();
                uint64_t const user_hash = decl.get_user_name().hash();
                uint64_t const type_hash = hash(decl.get_type());
                uint64_t const value_hash = decl.get_value() ? hash(*decl.get_value()) : 0;
                if (i) identifiers += ',';
                identifiers += decl.get_name().to_string() + ':' + decl.get_user_name().to_string() +
                    ':' + std::to_string(type_hash) + ':' + std::to_string(value_hash);
                for (uint64_t item : {name_hash, user_hash, type_hash, value_hash})
                    digest = (digest ^ item) * 1099511628211ULL;
            }
            lean_dec(locals);
            uint64_t left_type_hash = 0, right_type_hash = 0;
            try {
                anatomy::ic_suppress = true;
                type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                left_type_hash = hash(fresh.infer(t));
                right_type_hash = hash(fresh.infer(s));
            } catch (...) {}
            anatomy::ic_suppress = false;
            std::fprintf(f, "%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%zu\t%s\n",
                static_cast<unsigned long long>(anatomy::root_id()),
                static_cast<unsigned long long>(anatomy_scope.id),
                static_cast<unsigned long long>(hash(t)),
                static_cast<unsigned long long>(hash(s)),
                static_cast<unsigned long long>(left_type_hash),
                static_cast<unsigned long long>(right_type_hash),
                static_cast<unsigned long long>(digest), count, identifiers.c_str());
        }
        resv_hash_busy = false;
    }
    static bool const resv_ident_enabled = std::getenv("RESV_IDENT_LOG") != nullptr;
    static uint64_t const resv_ident_first = std::getenv("RESV_IDENT_FIRST") ?
        std::strtoull(std::getenv("RESV_IDENT_FIRST"), nullptr, 10) : 0;
    static uint64_t const resv_ident_last = std::getenv("RESV_IDENT_LAST") ?
        std::strtoull(std::getenv("RESV_IDENT_LAST"), nullptr, 10) : UINT64_MAX;
    static thread_local bool resv_ident_busy = false;
    if (resv_ident_enabled && !resv_ident_busy && anatomy_scope.enabled &&
        ((anatomy_scope.id >= resv_ident_first && anatomy_scope.id <= resv_ident_last &&
          (anatomy::resv_is_hom(t) || anatomy::resv_is_hom(s))) ||
         anatomy::fm_selected_id(std::getenv("QLHG_CAPTURE_CALLS"), anatomy_scope.id))) {
        resv_ident_busy = true;
        if (std::FILE * f = anatomy::resv_ident_stream()) {
            std::fprintf(f, "RESV_IDENT root=%llu call=%llu parent=%llu leftHash=%llu rightHash=%llu\n",
                static_cast<unsigned long long>(anatomy::root_id()),
                static_cast<unsigned long long>(anatomy_scope.id),
                static_cast<unsigned long long>(anatomy_scope.parent ? anatomy_scope.parent->id : 0),
                static_cast<unsigned long long>(anatomy_scope.left_hash),
                static_cast<unsigned long long>(anatomy_scope.right_hash));
            anatomy::capture_selected_expr(f, "LEFT", t);
            anatomy::capture_selected_expr(f, "RIGHT", s);
            lean_object * fvars = l_Lean_LocalContext_getFVars(m_lctx.to_obj_arg());
            std::fprintf(f, "LOCAL_CONTEXT_COUNT=%zu\n", lean_array_size(fvars));
            for (size_t i = 0; i < lean_array_size(fvars); ++i) {
                expr fv(lean_array_cptr(fvars)[i], true);
                local_decl decl = m_lctx.get_local_decl(fv);
                std::fprintf(f, "LOCAL_DECL index=%zu name=%s userName=%s\n",
                    i, decl.get_name().to_string().c_str(), decl.get_user_name().to_string().c_str());
                anatomy::capture_selected_expr(f, "LOCAL_TYPE", decl.get_type());
                if (auto value = decl.get_value())
                    anatomy::capture_selected_expr(f, "LOCAL_VALUE", *value);
            }
            lean_dec(fvars);
            try {
                anatomy::ic_suppress = true;
                type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                expr left_type = fresh.infer(t);
                expr right_type = fresh.infer(s);
                std::fprintf(f, "TYPE_HASHES left=%llu right=%llu\n",
                    static_cast<unsigned long long>(hash(left_type)),
                    static_cast<unsigned long long>(hash(right_type)));
                anatomy::capture_selected_expr(f, "LEFT_TYPE", left_type);
                anatomy::capture_selected_expr(f, "RIGHT_TYPE", right_type);
            } catch (std::exception const & e) {
                std::fprintf(f, "TYPE_ERROR %s\n", e.what());
            } catch (...) {
                std::fprintf(f, "TYPE_ERROR unknown\n");
            }
            anatomy::ic_suppress = false;
            std::fprintf(f, "RESV_IDENT_END\n");
        }
        resv_ident_busy = false;
    }
    static bool const hgpf_enabled = std::getenv("HGPF_DAG_LOG") != nullptr;
    static uint64_t const hgpf_first = std::getenv("HGPF_CAPTURE_FIRST") ?
        std::strtoull(std::getenv("HGPF_CAPTURE_FIRST"), nullptr, 10) : 0;
    static uint64_t const hgpf_last = std::getenv("HGPF_CAPTURE_LAST") ?
        std::strtoull(std::getenv("HGPF_CAPTURE_LAST"), nullptr, 10) : UINT64_MAX;
    static std::set<std::pair<uint64_t, uint64_t>> const hgpf_field_calls = [] {
        std::set<std::pair<uint64_t, uint64_t>> result;
        char const * list = std::getenv("HGPF_FIELD_CAPTURE_KEYS");
        while (list && *list) {
            char * end = nullptr;
            uint64_t root = std::strtoull(list, &end, 10);
            if (end == list || *end != ':') break;
            list = end + 1;
            uint64_t call = std::strtoull(list, &end, 10);
            if (end == list) break;
            result.insert({root, call});
            list = *end == ',' ? end + 1 : end;
            if (*end && *end != ',') break;
        }
        return result;
    }();
    static thread_local bool hgpf_busy = false;
    if (hgpf_enabled && !hgpf_busy && anatomy_scope.enabled &&
        ((anatomy_scope.id >= hgpf_first && anatomy_scope.id <= hgpf_last &&
          (anatomy::resv_is_hom(t) || anatomy::resv_is_hom(s))) ||
         hgpf_field_calls.count({anatomy::root_id(), anatomy_scope.id}))) {
        hgpf_busy = true;
        anatomy::ic_suppress = true;
        static thread_local anatomy::hgpf_dag dag(std::getenv("HGPF_DAG_LOG"));
        if (dag.stream) {
            uint64_t left = dag.emit(t), right = dag.emit(s);
            uint64_t parent_left = anatomy_scope.parent ? dag.emit(anatomy_scope.parent->left) : 0;
            uint64_t parent_right = anatomy_scope.parent ? dag.emit(anatomy_scope.parent->right) : 0;
            uint64_t left_type = 0, right_type = 0, parent_left_type = 0, parent_right_type = 0;
            if (std::getenv("HGPF_CAPTURE_TYPES")) {
                try {
                    type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                    left_type = dag.emit(fresh.infer(t));
                    right_type = dag.emit(fresh.infer(s));
                    if (anatomy_scope.parent) {
                        parent_left_type = dag.emit(fresh.infer(anatomy_scope.parent->left));
                        parent_right_type = dag.emit(fresh.infer(anatomy_scope.parent->right));
                    }
                } catch (...) {
                    std::fprintf(dag.stream, "HGPF_TYPE_ERROR root=%llu call=%llu\n",
                        static_cast<unsigned long long>(anatomy::root_id()),
                        static_cast<unsigned long long>(anatomy_scope.id));
                }
            }
            std::fprintf(dag.stream,
                "HGPF_OCC root=%llu call=%llu parent=%llu left=%llu right=%llu parentLeft=%llu parentRight=%llu leftType=%llu rightType=%llu parentLeftType=%llu parentRightType=%llu\n",
                static_cast<unsigned long long>(anatomy::root_id()),
                static_cast<unsigned long long>(anatomy_scope.id),
                static_cast<unsigned long long>(anatomy_scope.parent ? anatomy_scope.parent->id : 0),
                static_cast<unsigned long long>(left), static_cast<unsigned long long>(right),
                static_cast<unsigned long long>(parent_left),
                static_cast<unsigned long long>(parent_right),
                static_cast<unsigned long long>(left_type),
                static_cast<unsigned long long>(right_type),
                static_cast<unsigned long long>(parent_left_type),
                static_cast<unsigned long long>(parent_right_type));
            lean_object * fvars = l_Lean_LocalContext_getFVars(m_lctx.to_obj_arg());
            for (size_t i = 0; i < lean_array_size(fvars); ++i) {
                expr fv(lean_array_cptr(fvars)[i], true);
                local_decl decl = m_lctx.get_local_decl(fv);
                uint64_t type = dag.emit(decl.get_type());
                uint64_t value = decl.get_value() ? dag.emit(*decl.get_value()) : 0;
                std::fprintf(dag.stream, "HGPF_LOCAL root=%llu call=%llu index=%zu name=%s userName=%s type=%llu value=%llu\n",
                    static_cast<unsigned long long>(anatomy::root_id()),
                    static_cast<unsigned long long>(anatomy_scope.id), i,
                    decl.get_name().to_string().c_str(), decl.get_user_name().to_string().c_str(),
                    static_cast<unsigned long long>(type), static_cast<unsigned long long>(value));
            }
            lean_dec(fvars);
        }
        anatomy::ic_suppress = false;
        hgpf_busy = false;
    }
    static bool const hgpf_ancestor_enabled = std::getenv("HGPF_ANCESTOR_LOG") != nullptr;
    static thread_local bool hgpf_ancestor_busy = false;
    if (hgpf_ancestor_enabled && !hgpf_ancestor_busy && anatomy_scope.enabled &&
        (anatomy::resv_is_hom(t) || anatomy::resv_is_hom(s))) {
        hgpf_ancestor_busy = true;
        static thread_local anatomy::hgpf_dag dag(std::getenv("HGPF_ANCESTOR_LOG"));
        if (dag.stream) {
            std::vector<anatomy::comparison const *> path;
            for (auto const * p = anatomy_scope.parent; p; p = p->parent) path.push_back(p);
            size_t outermost_hom = path.size();
            for (size_t i = 0; i < path.size(); ++i)
                if (anatomy::head(path[i]->left) == "CategoryTheory.Preadditive.homGroup")
                    outermost_hom = i;
            size_t source_start = outermost_hom == path.size() ? 0 : outermost_hom + 1;
            std::fprintf(dag.stream,
                "HGPF_ANCESTRY root=%llu call=%llu depth=%zu sourceStart=%zu\n",
                static_cast<unsigned long long>(anatomy::root_id()),
                static_cast<unsigned long long>(anatomy_scope.id), path.size(), source_start);
            auto emit_anchor = [&](char const * role, anatomy::comparison const * p) {
                if (!p) return;
                uint64_t left = dag.emit(p->left), right = dag.emit(p->right);
                std::fprintf(dag.stream,
                    "HGPF_ANCHOR root=%llu call=%llu role=%s ancestor=%llu ancestorParent=%llu left=%llu right=%llu leftHash=%llu rightHash=%llu\n",
                    static_cast<unsigned long long>(anatomy::root_id()),
                    static_cast<unsigned long long>(anatomy_scope.id), role,
                    static_cast<unsigned long long>(p->id),
                    static_cast<unsigned long long>(p->parent ? p->parent->id : 0),
                    static_cast<unsigned long long>(left), static_cast<unsigned long long>(right),
                    static_cast<unsigned long long>(p->left_hash),
                    static_cast<unsigned long long>(p->right_hash));
            };
            auto find = [&](size_t begin, size_t end, std::function<bool(std::string const &)> test) {
                for (size_t i = begin; i < end; ++i)
                    if (test(anatomy::head(path[i]->left))) return path[i];
                return static_cast<anatomy::comparison const *>(nullptr);
            };
            auto exact = [](char const * name) {
                return [name](std::string const & head) { return head == name; };
            };
            auto source_end = path.size();
            emit_anchor("source_eq", find(source_start, source_end, exact("Eq")));
            emit_anchor("source_proof", find(source_start, source_end,
                [](std::string const & head) { return head.find("._proof_") != std::string::npos; }));
            emit_anchor("source_zero", find(source_start, source_end,
                exact("CategoryTheory.Limits.HasZeroMorphisms.zero")));
            emit_anchor("source_naturality", find(source_start, source_end,
                exact("CategoryTheory.NatTrans.app")));
            emit_anchor("source_map", find(source_start, source_end,
                [](std::string const & head) {
                    return head == "CategoryTheory.Functor.map" ||
                           head.find("Functor.map_comp") != std::string::npos;
                }));
            emit_anchor("source_obj", find(source_start, source_end,
                exact("CategoryTheory.Functor.obj")));
            emit_anchor("nearest_lift", find(source_start, source_end, exact("Quot.lift")));
            for (size_t i = path.size(); i > source_start; --i)
                if (anatomy::head(path[i - 1]->left) == "Quot.lift") {
                    emit_anchor("first_lift", path[i - 1]);
                    break;
                }
            if (outermost_hom < path.size())
                emit_anchor("local_structure", find(0, outermost_hom,
                    [](std::string const & head) {
                        return head == "AddCommGroup.mk" || head == "AddGroup.mk" ||
                               head.find("._proof_") != std::string::npos;
                    }));
        }
        hgpf_ancestor_busy = false;
    }
    static std::set<uint64_t> const hgpf_probe_calls = [] {
        std::set<uint64_t> result;
        char const * list = std::getenv("HGPF_PROBE_CALLS");
        while (list && *list) {
            char * end = nullptr;
            unsigned long long id = std::strtoull(list, &end, 10);
            if (end == list) break;
            result.insert(id);
            list = *end == ',' ? end + 1 : end;
            if (*end && *end != ',') break;
        }
        return result;
    }();
    static thread_local bool hgpf_probe_busy = false;
    if (!hgpf_probe_busy && hgpf_probe_calls.count(anatomy_scope.id) &&
        (anatomy::resv_is_hom(t) || anatomy::resv_is_hom(s))) {
        hgpf_probe_busy = true;
        anatomy::ic_suppress = true;
        char const * path = std::getenv("HGPF_PROBE_LOG");
        if (path) if (std::FILE * f = std::fopen(path, "a")) {
            auto measure = [&](char const * role, expr const & a, expr const & b,
                               type_checker & checker) {
                size_t start_hb = get_kernel_heartbeat();
                auto start = std::chrono::steady_clock::now();
                bool result = checker.is_def_eq(a, b);
                auto elapsed = std::chrono::duration_cast<std::chrono::nanoseconds>(
                    std::chrono::steady_clock::now() - start).count();
                std::fprintf(f, "%llu\t%llu\t%s\t%llu\t%llu\t%s\t%zu\t%lld\t%s\t%s\n",
                    static_cast<unsigned long long>(anatomy::root_id()),
                    static_cast<unsigned long long>(anatomy_scope.id), role,
                    static_cast<unsigned long long>(hash(a)),
                    static_cast<unsigned long long>(hash(b)),
                    result ? "true" : "false", get_kernel_heartbeat() - start_hb,
                    static_cast<long long>(elapsed), anatomy::head(a).c_str(),
                    anatomy::head(b).c_str());
            };
            type_checker cold(env(), m_lctx, nullptr, m_definition_safety);
            measure("cold-original", t, s, cold);
            measure("warm-original", t, s, cold);
            type_checker left_control(env(), m_lctx, nullptr, m_definition_safety);
            measure("identical-left", t, t, left_control);
            type_checker right_control(env(), m_lctx, nullptr, m_definition_safety);
            measure("identical-right", s, s, right_control);
            if (anatomy_scope.parent) {
                expr const & a = anatomy_scope.parent->left;
                expr const & b = anatomy_scope.parent->right;
                try {
                    type_checker typed(env(), m_lctx, nullptr, m_definition_safety);
                    bool valid = typed.is_def_eq(typed.infer(a), typed.infer(b));
                    if (valid) {
                        type_checker projection(env(), m_lctx, nullptr, m_definition_safety);
                        measure("parent-projection", a, b, projection);
                    } else {
                        std::fprintf(f, "%llu\t%llu\tparent-projection-ill-typed\n",
                            static_cast<unsigned long long>(anatomy::root_id()),
                            static_cast<unsigned long long>(anatomy_scope.id));
                    }
                } catch (...) {
                    std::fprintf(f, "%llu\t%llu\tparent-projection-type-error\n",
                        static_cast<unsigned long long>(anatomy::root_id()),
                        static_cast<unsigned long long>(anatomy_scope.id));
                }
            }
            try {
                type_checker exposure(env(), m_lctx, nullptr, m_definition_safety);
                size_t start_hb = get_kernel_heartbeat();
                auto start = std::chrono::steady_clock::now();
                expr a = exposure.whnf(t), b = exposure.whnf(s);
                auto elapsed = std::chrono::duration_cast<std::chrono::nanoseconds>(
                    std::chrono::steady_clock::now() - start).count();
                std::fprintf(f, "%llu\t%llu\tconstructor-exposure\t%llu\t%llu\ttrue\t%zu\t%lld\t%s\t%s\n",
                    static_cast<unsigned long long>(anatomy::root_id()),
                    static_cast<unsigned long long>(anatomy_scope.id),
                    static_cast<unsigned long long>(hash(a)),
                    static_cast<unsigned long long>(hash(b)),
                    get_kernel_heartbeat() - start_hb, static_cast<long long>(elapsed),
                    anatomy::head(a).c_str(), anatomy::head(b).c_str());
                bool valid = exposure.is_def_eq(exposure.infer(a), exposure.infer(b));
                if (valid) {
                    if (char const * graph_path = std::getenv("HGPF_PROBE_DAG_LOG")) {
                        static thread_local anatomy::hgpf_dag graph(graph_path);
                        if (graph.stream) {
                            uint64_t left = graph.emit(a), right = graph.emit(b);
                            uint64_t left_type = graph.emit(exposure.infer(a));
                            uint64_t right_type = graph.emit(exposure.infer(b));
                            std::fprintf(graph.stream,
                                "HGPF_EXPOSED root=%llu call=%llu left=%llu right=%llu leftType=%llu rightType=%llu\n",
                                static_cast<unsigned long long>(anatomy::root_id()),
                                static_cast<unsigned long long>(anatomy_scope.id),
                                static_cast<unsigned long long>(left),
                                static_cast<unsigned long long>(right),
                                static_cast<unsigned long long>(left_type),
                                static_cast<unsigned long long>(right_type));
                        }
                    }
                    type_checker constructor(env(), m_lctx, nullptr, m_definition_safety);
                    measure("exposed-constructor", a, b, constructor);
                } else {
                    std::fprintf(f, "%llu\t%llu\texposed-constructor-ill-typed\n",
                        static_cast<unsigned long long>(anatomy::root_id()),
                        static_cast<unsigned long long>(anatomy_scope.id));
                }
            } catch (...) {
                std::fprintf(f, "%llu\t%llu\texposed-constructor-type-error\n",
                    static_cast<unsigned long long>(anatomy::root_id()),
                    static_cast<unsigned long long>(anatomy_scope.id));
            }
            std::fclose(f);
        }
        anatomy::ic_suppress = false;
        hgpf_probe_busy = false;
    }
    static thread_local bool ql_h_types_busy = false;
    if (!ql_h_types_busy && dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        anatomy_scope.id == 9998490) {
        if (char const * output = std::getenv("DCC_QL_H_TYPES_LOG")) {
            ql_h_types_busy = true;
            buffer<expr> left_args, right_args;
            get_app_args(t, left_args);
            get_app_args(s, right_args);
            if (left_args.size() == 3 && right_args.size() == 3) {
                std::string command = "zstd -q -T1 -c > '" + std::string(output) + "'";
                if (std::FILE * f = popen(command.c_str(), "w")) {
                    std::fprintf(f, "H_EQ_EVENT call=%llu leftHash=%llu rightHash=%llu\n",
                        static_cast<unsigned long long>(anatomy_scope.id),
                        static_cast<unsigned long long>(hash(t)),
                        static_cast<unsigned long long>(hash(s)));
                    for (unsigned i = 1; i <= 2; ++i) {
                        expr left_type = infer_type(left_args[i]);
                        expr right_type = infer_type(right_args[i]);
                        std::fprintf(f, "MAP_TYPE index=%u leftExprHash=%llu rightExprHash=%llu leftTypeHash=%llu rightTypeHash=%llu\n",
                            i, static_cast<unsigned long long>(hash(left_args[i])),
                            static_cast<unsigned long long>(hash(right_args[i])),
                            static_cast<unsigned long long>(hash(left_type)),
                            static_cast<unsigned long long>(hash(right_type)));
                        std::string ll = std::string("MAP") + std::to_string(i) + "_LEFT_TYPE";
                        std::string rr = std::string("MAP") + std::to_string(i) + "_RIGHT_TYPE";
                        anatomy::capture_selected_expr(f, ll.c_str(), left_type);
                        anatomy::capture_selected_expr(f, rr.c_str(), right_type);
                    }
                    pclose(f);
                }
            }
            ql_h_types_busy = false;
        }
    }
    static thread_local bool ql_gate_busy = false;
    if (!ql_gate_busy && dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        anatomy_scope.id == 589679) {
        if (char const * output = std::getenv("DCC_QL_GATE_LOG")) {
            ql_gate_busy = true;
            buffer<expr> la, ra, na, nb, ma, mb;
            get_app_args(t, la);
            get_app_args(s, ra);
            if (la.size() > 6 && ra.size() > 6) {
                get_app_args(la[5], na);
                get_app_args(ra[5], nb);
                if (na.size() > 6 && nb.size() > 6) {
                    get_app_args(na[6], ma);
                    get_app_args(nb[6], mb);
                    if (ma.size() > 4 && mb.size() > 4) {
                        std::string command = "zstd -q -T1 -c > '" + std::string(output) + "'";
                        if (std::FILE * f = popen(command.c_str(), "w")) {
                            std::fprintf(f, "GATE_EVENT call=%llu leftHash=%llu rightHash=%llu\n",
                                static_cast<unsigned long long>(anatomy_scope.id),
                                static_cast<unsigned long long>(hash(t)),
                                static_cast<unsigned long long>(hash(s)));
                            auto emit = [&](char const * label, expr const & e) {
                                expr ty = infer_type(e);
                                std::string es, ts;
                                anatomy::ca_skeleton(e, 3, es);
                                anatomy::ca_skeleton(ty, 3, ts);
                                std::fprintf(f, "GATE_ITEM label=%s exprHash=%llu typeHash=%llu\nEXPR_SKELETON %s\nTYPE_SKELETON %s\n",
                                    label, static_cast<unsigned long long>(hash(e)),
                                    static_cast<unsigned long long>(hash(ty)), es.c_str(), ts.c_str());
                                anatomy::capture_selected_expr(f, label, e);
                                std::string type_label = std::string(label) + "_TYPE";
                                anatomy::capture_selected_expr(f, type_label.c_str(), ty);
                            };
                            emit("F_LEFT", ma[4]);
                            emit("F_RIGHT", mb[4]);
                            emit("MAP_LEFT", na[6]);
                            emit("MAP_RIGHT", nb[6]);
                            emit("APP_LEFT", la[5]);
                            emit("APP_RIGHT", ra[5]);
                            emit("SECOND_LEFT", la[6]);
                            emit("SECOND_RIGHT", ra[6]);
                            pclose(f);
                        }
                    }
                }
            }
            ql_gate_busy = false;
        }
    }
    static thread_local bool ic_probe_busy = false;
    if (!ic_probe_busy && dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        anatomy::fm_selected_id(std::getenv("DCC_IC_PROBE_CALLS"), anatomy_scope.id)) {
        if (char const * output = std::getenv("DCC_IC_PROBE_LOG")) {
            ic_probe_busy = true;
            anatomy::ic_suppress = true;
            if (std::FILE * f = std::fopen(output, "a")) {
                auto emit = [&](char const * role, expr const & a, expr const & b,
                                type_checker & checker) {
                    size_t start = get_kernel_heartbeat();
                    bool result = checker.is_def_eq(a, b);
                    std::fprintf(f, "%llu\t%s\t%llu\t%llu\t%s\t%zu\n",
                        static_cast<unsigned long long>(anatomy_scope.id), role,
                        static_cast<unsigned long long>(hash(a)),
                        static_cast<unsigned long long>(hash(b)),
                        result ? "true" : "false", get_kernel_heartbeat() - start);
                };
                std::fprintf(f, "# call=%llu parent=%llu left=%s right=%s\n",
                    static_cast<unsigned long long>(anatomy_scope.id),
                    static_cast<unsigned long long>(anatomy_scope.parent ? anatomy_scope.parent->id : 0),
                    anatomy::head(t).c_str(), anatomy::head(s).c_str());
                type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                emit("cold-replay", t, s, fresh);
                emit("warm-replay", t, s, fresh);
                type_checker same(env(), m_lctx, nullptr, m_definition_safety);
                emit("identical-frame", t, t, same);
                if (anatomy_scope.id == 1766461 &&
                    anatomy::head(t) == "Quot.lift" && anatomy::head(s) == "Quot.lift") {
                    buffer<expr> la, ra;
                    get_app_args(t, la);
                    get_app_args(s, ra);
                    if (la.size() == 6 && ra.size() == 6) {
                        for (unsigned i = 0; i < 6; ++i) {
                            char const * only_index = std::getenv("DCC_IC_PERTURB_INDEX");
                            if (only_index && i != std::strtoul(only_index, nullptr, 10)) continue;
                            expr changed = get_app_fn(t);
                            for (unsigned j = 0; j < 6; ++j)
                                changed = mk_app(changed, i == j ? ra[j] : la[j]);
                            try {
                                type_checker typed(env(), m_lctx, nullptr, m_definition_safety);
                                expr original_type = typed.infer(t);
                                expr changed_type = typed.infer(changed);
                                bool valid = typed.is_def_eq(original_type, changed_type);
                                anatomy::divergence_info div;
                                anatomy::mprwe_first_divergence(changed, s, "root", div);
                                std::fprintf(f, "# perturb index=%u valid=%s changedHash=%llu firstDivergence=%s\n",
                                    i, valid ? "true" : "false",
                                    static_cast<unsigned long long>(hash(changed)), div.path.c_str());
                                if (valid) {
                                    type_checker perturbed(env(), m_lctx, nullptr, m_definition_safety);
                                    emit("perturbed-cold", changed, s, perturbed);
                                }
                            } catch (exception const &) {
                                std::fprintf(f, "# perturb index=%u valid=false reason=kernel-type-error\n", i);
                            }
                            std::fflush(f);
                        }
                    }
                }
                std::fclose(f);
            }
            anatomy::ic_suppress = false;
            ic_probe_busy = false;
            if (std::getenv("DCC_IC_STOP_AFTER_PROBE")) std::exit(0);
        }
    }
    static thread_local bool ql_in_sequence = false;
    if (!ql_in_sequence && dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        anatomy_scope.id == 1766461) {
        char const * sequences = std::getenv("DCC_QL_SEQUENCES");
        char const * output = std::getenv("DCC_QL_SEQUENCE_LOG");
        if (sequences && output) {
            buffer<expr> left_args, right_args;
            get_app_args(t, left_args);
            get_app_args(s, right_args);
            if (left_args.size() == 6 && right_args.size() == 6) {
                ql_in_sequence = true;
                if (std::FILE * f = std::fopen(output, "w")) {
                    std::fprintf(f, "# originalRoot=1843 event=1766461 leftHash=%llu rightHash=%llu\n",
                        static_cast<unsigned long long>(hash(t)),
                        static_cast<unsigned long long>(hash(s)));
                    lean_object * fvars = l_Lean_LocalContext_getFVars(m_lctx.to_obj_arg());
                    std::fprintf(f, "# localContextCount=%zu", lean_array_size(fvars));
                    for (size_t i = 0; i < lean_array_size(fvars); ++i) {
                        expr fv(lean_array_cptr(fvars)[i], true);
                        std::fprintf(f, " %llu:%llu",
                            static_cast<unsigned long long>(hash(fv)),
                            static_cast<unsigned long long>(hash(m_lctx.get_local_decl(fv).get_type())));
                    }
                    std::fprintf(f, "\n");
                    lean_dec(fvars);
                    std::fprintf(f, "sequence\tstep\targument\tindex\tleftHash\trightHash\tresult\theartbeats\trecursiveCalls\tpositiveCacheHits\tnegativeCacheHits\n");
                    std::string list(sequences);
                    size_t begin = 0;
                    unsigned sequence_number = 10;
                    while (begin < list.size()) {
                        size_t end = list.find(',', begin);
                        if (end == std::string::npos) end = list.size();
                        std::string order = list.substr(begin, end - begin);
                        type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                        anatomy::fm_origins.clear();
                        anatomy::fm_logged_keys.clear();
                        anatomy::fm_cross_hits = 0;
                        anatomy::fm_cross_logged = 0;
                        anatomy::fm_order = sequence_number++;
                        for (unsigned step = 0; step < order.size(); ++step) {
                            char role = order[step];
                            unsigned index = role == 'B' ? 2 : role == 'H' ? 4 : role == 'P' ? 3 : 6;
                            if (index == 6) break;
                            anatomy::fm_step = step + 1;
                            size_t start = get_kernel_heartbeat();
                            uint64_t calls = anatomy::data.calls;
                            uint64_t positive = anatomy::data.cache_success;
                            uint64_t negative = anatomy::data.cache_failure;
                            bool result = fresh.is_def_eq(left_args[index], right_args[index]);
                            std::fprintf(f, "%s\t%u\t%c\t%u\t%llu\t%llu\t%s\t%zu\t%llu\t%llu\t%llu\n",
                                order.c_str(), step + 1, role, index,
                                static_cast<unsigned long long>(hash(left_args[index])),
                                static_cast<unsigned long long>(hash(right_args[index])),
                                result ? "true" : "false", get_kernel_heartbeat() - start,
                                static_cast<unsigned long long>(anatomy::data.calls - calls),
                                static_cast<unsigned long long>(anatomy::data.cache_success - positive),
                                static_cast<unsigned long long>(anatomy::data.cache_failure - negative));
                            std::fflush(f);
                        }
                        anatomy::fm_step = 0;
                        anatomy::fm_order = 0;
                        anatomy::fm_origins.clear();
                        anatomy::fm_logged_keys.clear();
                        begin = end + 1;
                    }
                    std::fclose(f);
                }
                ql_in_sequence = false;
            }
        }
    }
    if (dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        anatomy_scope.id == 589679 && std::getenv("DCC_FM_SEQUENCE")) {
        lean_object * fvars = l_Lean_LocalContext_getFVars(m_lctx.to_obj_arg());
        if (lean_array_size(fvars) == 12) {
            anatomy::fm_m1_fvars.clear();
            anatomy::fm_m1_types.clear();
            anatomy::fm_m1_pair = {t, s};
            for (size_t i = 0; i < lean_array_size(fvars); ++i) {
                expr fv(lean_array_cptr(fvars)[i], true);
                anatomy::fm_m1_fvars.push_back(fv);
                if (i >= 9)
                    anatomy::fm_m1_types.push_back(m_lctx.get_local_decl(fv).get_type());
            }
        }
        lean_dec(fvars);
    }
    static thread_local bool fm_in_arg_replay = false;
    char const * fm_replay_call = std::getenv("DCC_FM_ARG_REPLAY_CALL");
    if (!fm_in_arg_replay && fm_replay_call && dcc_hb_target_active() &&
        anatomy::root_id() == 1843 &&
        anatomy_scope.id == std::strtoull(fm_replay_call, nullptr, 10)) {
        char const * index_str = std::getenv("DCC_FM_ARG_REPLAY_INDEX");
        char const * output = std::getenv("DCC_FM_ARG_REPLAY_LOG");
        if (index_str && output) {
            buffer<expr> left_args, right_args;
            get_app_args(t, left_args);
            get_app_args(s, right_args);
            unsigned index = std::strtoul(index_str, nullptr, 10);
            if (index < left_args.size() && index < right_args.size()) {
                fm_in_arg_replay = true;
                type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                size_t start = get_kernel_heartbeat();
                uint64_t calls = anatomy::data.calls, hits = anatomy::data.cache_success;
                bool result = fresh.is_def_eq(left_args[index], right_args[index]);
                if (std::FILE * f = std::fopen(output, "w")) {
                    std::fprintf(f, "call\tindex\tleftHash\trightHash\tresult\theartbeats\trecursiveCalls\tpositiveCacheHits\n");
                    std::fprintf(f, "%llu\t%u\t%llu\t%llu\t%s\t%zu\t%llu\t%llu\n",
                        static_cast<unsigned long long>(anatomy_scope.id), index,
                        static_cast<unsigned long long>(hash(left_args[index])),
                        static_cast<unsigned long long>(hash(right_args[index])),
                        result ? "true" : "false", get_kernel_heartbeat() - start,
                        static_cast<unsigned long long>(anatomy::data.calls - calls),
                        static_cast<unsigned long long>(anatomy::data.cache_success - hits));
                    std::fclose(f);
                }
                fm_in_arg_replay = false;
            }
        }
    }
    static thread_local bool ca_in_order_probe = false;
    if (!ca_in_order_probe && !std::getenv("DCC_FM_SEQUENCE") &&
        dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        anatomy_scope.id == 14506896) {
        if (char const * path = std::getenv("DCC_CA_ORDER_LOG")) {
            buffer<expr> la, ra;
            get_app_args(t, la);
            get_app_args(s, ra);
            if (la.size() == 3 && ra.size() == 3) {
                ca_in_order_probe = true;
                if (std::FILE * f = std::fopen(path, "w")) {
                    std::fprintf(f, "sequence\tstep\tpair\tleftHash\trightHash\tresult\theartbeats\trecursiveCalls\tcacheSuccessHits\n");
                    for (unsigned order = 0; order < 2; ++order) {
                        anatomy::fm_order = order;
                        type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                        unsigned sequence[3] = {order ? 2u : 1u, order ? 1u : 2u, order ? 2u : 1u};
                        for (unsigned step = 0; step < 3; ++step) {
                            unsigned arg = sequence[step];
                            anatomy::fm_step = step + 1;
                            size_t hb_before = get_kernel_heartbeat();
                            uint64_t calls_before = anatomy::data.calls;
                            uint64_t hits_before = anatomy::data.cache_success;
                            bool result = fresh.is_def_eq(la[arg], ra[arg]);
                            std::fprintf(f, "%s\t%u\t%s\t%llu\t%llu\t%s\t%zu\t%llu\t%llu\n",
                                order ? "rhs-lhs" : "lhs-rhs", step + 1, arg == 1 ? "lhs" : "rhs",
                                static_cast<unsigned long long>(hash(la[arg])),
                                static_cast<unsigned long long>(hash(ra[arg])),
                                result ? "true" : "false", get_kernel_heartbeat() - hb_before,
                                static_cast<unsigned long long>(anatomy::data.calls - calls_before),
                                static_cast<unsigned long long>(anatomy::data.cache_success - hits_before));
                            if (std::FILE * cache = anatomy::fm_cache_stream()) {
                                std::fprintf(cache, "STEP\t%u\t%u\t%u\t%zu\t%llu\t%zu\n",
                                    order, step + 1, arg, get_kernel_heartbeat() - hb_before,
                                    static_cast<unsigned long long>(anatomy::fm_cross_hits),
                                    anatomy::fm_origins.size());
                            }
                            std::fflush(f);
                        }
                        anatomy::fm_step = 0;
                        anatomy::fm_order = 0;
                        anatomy::fm_origins.clear();
                        anatomy::fm_logged_keys.clear();
                        anatomy::fm_cross_hits = 0;
                        anatomy::fm_cross_logged = 0;
                    }
                    std::fclose(f);
                }
                ca_in_order_probe = false;
            }
        }
    }
    static thread_local bool fm_in_sequence = false;
    if (!fm_in_sequence && dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        anatomy_scope.id == 14506896) {
        char const * letters = std::getenv("DCC_FM_SEQUENCE");
        char const * path = std::getenv("DCC_FM_SEQUENCE_LOG");
        if (letters && path) {
            buffer<expr> la, ra, ca, cb;
            get_app_args(t, la);
            get_app_args(s, ra);
            if (la.size() == 3 && ra.size() == 3) {
                get_app_args(la[2], ca);
                get_app_args(ra[2], cb);
                if (ca.size() == 7 && cb.size() == 7) {
                    expr aligned_left = ca[5], aligned_right = cb[5];
                    bool aligned = false;
                    if (anatomy::fm_m1_fvars.size() == 12 &&
                        anatomy::fm_m1_types.size() == 3 && anatomy::fm_m1_pair.size() == 2) {
                        lean_object * fvars = l_Lean_LocalContext_getFVars(m_lctx.to_obj_arg());
                        if (lean_array_size(fvars) == 14) {
                            std::vector<expr> proof_fvars;
                            for (size_t i = 0; i < lean_array_size(fvars); ++i)
                                proof_fvars.emplace_back(lean_array_cptr(fvars)[i], true);
                            bool outer = true;
                            for (size_t i = 0; i < 9; ++i)
                                outer = outer && anatomy::fm_m1_fvars[i] == proof_fvars[i];
                            auto align = [&](expr const & e) {
                                return replace(e, [&](expr const & sub) -> optional<expr> {
                                    if (sub == anatomy::fm_m1_fvars[9]) return optional<expr>(proof_fvars[9]);
                                    if (sub == anatomy::fm_m1_fvars[10]) return optional<expr>(proof_fvars[10]);
                                    if (sub == anatomy::fm_m1_fvars[11]) return optional<expr>(proof_fvars[12]);
                                    return none_expr();
                                });
                            };
                            aligned = outer &&
                                anatomy::fm_m1_types[0] == m_lctx.get_local_decl(proof_fvars[9]).get_type() &&
                                anatomy::fm_m1_types[1] == m_lctx.get_local_decl(proof_fvars[10]).get_type() &&
                                align(anatomy::fm_m1_types[2]) == m_lctx.get_local_decl(proof_fvars[12]).get_type();
                            if (aligned) {
                                aligned_left = align(anatomy::fm_m1_pair[0]);
                                aligned_right = align(anatomy::fm_m1_pair[1]);
                            }
                        }
                        lean_dec(fvars);
                    }
                    fm_in_sequence = true;
                    type_checker fresh(env(), m_lctx, nullptr, m_definition_safety);
                    if (std::FILE * f = std::fopen(path, "w")) {
                        std::fprintf(f, "# M1 context aligned=%s leftHash=%llu rightHash=%llu M3ExactLeft=%s M3ExactRight=%s\n",
                            aligned ? "true" : "false",
                            static_cast<unsigned long long>(hash(aligned_left)),
                            static_cast<unsigned long long>(hash(aligned_right)),
                            aligned_left == ca[5] ? "true" : "false",
                            aligned_right == cb[5] ? "true" : "false");
                        std::fprintf(f, "sequence\tstep\tpair\tleftHash\trightHash\tresult\theartbeats\trecursiveCalls\tpositiveCacheHits\tnegativeCacheHits\n");
                        for (unsigned step = 0; letters[step] && step < 3; ++step) {
                            char name = letters[step];
                            expr const * left = name == 'A' ? &la[1] : name == 'C' ? &la[2] :
                                name == 'D' ? &ca[5] : name == 'E' ? &ca[6] :
                                name == 'F' && aligned ? &aligned_left : nullptr;
                            expr const * right = name == 'A' ? &ra[1] : name == 'C' ? &ra[2] :
                                name == 'D' ? &cb[5] : name == 'E' ? &cb[6] :
                                name == 'F' && aligned ? &aligned_right : nullptr;
                            if (!left || !right) break;
                            anatomy::fm_step = step + 1;
                            anatomy::fm_order = 2;
                            size_t start = get_kernel_heartbeat();
                            uint64_t calls = anatomy::data.calls;
                            uint64_t pos = anatomy::data.cache_success;
                            uint64_t neg = anatomy::data.cache_failure;
                            bool result = fresh.is_def_eq(*left, *right);
                            std::fprintf(f, "%s\t%u\t%c\t%llu\t%llu\t%s\t%zu\t%llu\t%llu\t%llu\n",
                                letters, step + 1, name,
                                static_cast<unsigned long long>(hash(*left)),
                                static_cast<unsigned long long>(hash(*right)),
                                result ? "true" : "false", get_kernel_heartbeat() - start,
                                static_cast<unsigned long long>(anatomy::data.calls - calls),
                                static_cast<unsigned long long>(anatomy::data.cache_success - pos),
                                static_cast<unsigned long long>(anatomy::data.cache_failure - neg));
                            std::fflush(f);
                        }
                        std::fclose(f);
                    }
                    anatomy::fm_step = 0;
                    anatomy::fm_order = 0;
                    anatomy::fm_origins.clear();
                    anatomy::fm_logged_keys.clear();
                    anatomy::fm_cross_hits = 0;
                    anatomy::fm_cross_logged = 0;
                    fm_in_sequence = false;
                    if (std::getenv("DCC_IC_STOP_AFTER_FM_SEQUENCE")) std::exit(0);
                }
            }
        }
    }
    if (dcc_hb_target_active() && anatomy::root_id() == 1843 &&
        anatomy::head(t) == "CategoryTheory.Preadditive.homGroup") {
        if (std::FILE * f = anatomy::ic_hom_stream()) {
            buffer<expr> la, ra;
            get_app_args(t, la);
            get_app_args(s, ra);
            if (la.size() == 5 && ra.size() == 5) {
                lean_object * locals = l_Lean_LocalContext_getFVars(m_lctx.to_obj_arg());
                uint64_t digest = 1469598103934665603ULL;
                std::vector<expr> original_locals, canonical_locals;
                for (size_t i = 0; i < lean_array_size(locals); ++i) {
                    expr fv(lean_array_cptr(locals)[i], true);
                    original_locals.push_back(fv);
                    canonical_locals.push_back(mk_fvar(name(name("_dcc_ic"), static_cast<unsigned>(i))));
                    digest = (digest ^ hash(fv)) * 1099511628211ULL;
                    digest = (digest ^ hash(m_lctx.get_local_decl(fv).get_type())) * 1099511628211ULL;
                }
                lean_dec(locals);
                auto alpha = [&](expr const & e) {
                    return replace(e, [&](expr const & sub) -> optional<expr> {
                        if (!is_fvar(sub)) return none_expr();
                        for (size_t i = 0; i < original_locals.size(); ++i)
                            if (sub == original_locals[i]) return optional<expr>(canonical_locals[i]);
                        return none_expr();
                    });
                };
                expr alpha_left = alpha(t), alpha_right = alpha(s);
                auto const & lc = get_app_fn(t);
                auto const & rc = get_app_fn(s);
                auto pair = anatomy::ca_pairs.emplace(anatomy::ca_pair{t, s}, anatomy::ca_next_pair + 1);
                if (pair.second) ++anatomy::ca_next_pair;
                std::fprintf(f, "%llu\t%llu\t%u\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu",
                    static_cast<unsigned long long>(anatomy_scope.id),
                    static_cast<unsigned long long>(anatomy_scope.parent ? anatomy_scope.parent->id : 0),
                    anatomy_scope.depth, static_cast<unsigned long long>(pair.first->second),
                    static_cast<unsigned long long>(digest),
                    static_cast<unsigned long long>(hash(alpha_left)),
                    static_cast<unsigned long long>(hash(alpha_right)),
                    static_cast<unsigned long long>(hash(lc)),
                    static_cast<unsigned long long>(hash(rc)));
                for (unsigned i = 0; i < 5; ++i)
                    std::fprintf(f, "\t%llu\t%llu",
                        static_cast<unsigned long long>(hash(la[i])),
                        static_cast<unsigned long long>(hash(ra[i])));
                std::fprintf(f, "\n");
            }
        }
    }
    if (anatomy::resv_is_hom(t) && anatomy::resv_is_hom(s)) {
        if (std::FILE * f = anatomy::qlhg_stream()) {
            buffer<expr> left_args, right_args;
            get_app_args(t, left_args);
            get_app_args(s, right_args);
            if (left_args.size() == 5 && right_args.size() == 5) {
                lean_object * locals = l_Lean_LocalContext_getFVars(m_lctx.to_obj_arg());
                std::vector<expr> original, canonical;
                for (size_t i = 0; i < lean_array_size(locals); ++i) {
                    original.emplace_back(lean_array_cptr(locals)[i], true);
                    canonical.push_back(mk_fvar(name(name("_qlhg"), static_cast<unsigned>(i))));
                }
                auto align = [&](expr const & e) {
                    return replace(e, [&](expr const & sub) -> optional<expr> {
                        if (!is_fvar(sub)) return none_expr();
                        for (size_t i = 0; i < original.size(); ++i)
                            if (sub == original[i]) return optional<expr>(canonical[i]);
                        return none_expr();
                    });
                };
                auto exact_id = [&](expr const & l, expr const & r) {
                    auto result = anatomy::ca_pairs.emplace(anatomy::ca_pair{l, r}, anatomy::ca_next_pair + 1);
                    if (result.second) ++anatomy::ca_next_pair;
                    return result.first->second;
                };
                auto identity_pair = [&](expr const & l, expr const & r) {
                    return mk_app(mk_app(mk_const(name("QLHG.identityPair")), l), r);
                };
                expr context = mk_const(name("QLHG.context.empty"));
                for (expr const & fv : original) {
                    local_decl decl = m_lctx.get_local_decl(fv);
                    expr value = decl.get_value() ? align(*decl.get_value()) :
                        mk_const(name("QLHG.context.noValue"));
                    context = identity_pair(context, identity_pair(align(decl.get_type()), value));
                }
                std::vector<expr> l, r;
                for (unsigned i = 0; i < 5; ++i) {
                    l.push_back(align(left_args[i]));
                    r.push_back(align(right_args[i]));
                }
                uint64_t whole = exact_id(align(t), align(s));
                uint64_t source = exact_id(l[3], r[3]);
                uint64_t target = exact_id(l[4], r[4]);
                uint64_t joint = exact_id(identity_pair(l[3], l[4]), identity_pair(r[3], r[4]));
                uint64_t category = exact_id(l[0], r[0]);
                uint64_t category_instance = exact_id(l[1], r[1]);
                uint64_t preadditive = exact_id(l[2], r[2]);
                std::fprintf(f, "%llu\t%llu\t%llu\t%llu\t%zu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%u\t%u\t%u\t%u\t%u\t%u\n",
                    static_cast<unsigned long long>(anatomy::root_id()),
                    static_cast<unsigned long long>(anatomy_scope.id),
                    static_cast<unsigned long long>(exact_id(context, context)),
                    static_cast<unsigned long long>(hash(context)), original.size(),
                    static_cast<unsigned long long>(whole),
                    static_cast<unsigned long long>(source),
                    static_cast<unsigned long long>(target),
                    static_cast<unsigned long long>(joint),
                    static_cast<unsigned long long>(category),
                    static_cast<unsigned long long>(category_instance),
                    static_cast<unsigned long long>(preadditive),
                    static_cast<unsigned long long>(hash(l[3])),
                    static_cast<unsigned long long>(hash(r[3])),
                    static_cast<unsigned long long>(hash(l[4])),
                    static_cast<unsigned long long>(hash(r[4])),
                    left_args[3] == right_args[3], left_args[4] == right_args[4],
                    left_args[1] == right_args[1], left_args[2] == right_args[2],
                    l[3] == r[3], l[4] == r[4]);
                lean_dec(locals);
            }
        }
    }
    static thread_local bool ca_in_type_capture = false;
    static thread_local std::unordered_set<uint64_t> ql_type_seen;
    bool const ql_type_target = !ca_in_type_capture && dcc_hb_target_active() &&
        anatomy::root_id() == 1843 && anatomy::ca_type_stream() &&
        anatomy::fm_selected_id(std::getenv("DCC_QL_TYPE_HASHES"), anatomy_scope.left_hash) &&
        ql_type_seen.insert(anatomy_scope.left_hash).second;
    bool const ca_type_target = !ca_in_type_capture && dcc_hb_target_active() &&
        anatomy::root_id() == 1843 && anatomy::ca_type_stream() &&
        (ql_type_target || (std::getenv("DCC_FM_TYPE_CALLS") ?
         anatomy::fm_selected_id(std::getenv("DCC_FM_TYPE_CALLS"), anatomy_scope.id) :
         (anatomy_scope.id == 589656 || anatomy_scope.id == 15290999 ||
          anatomy_scope.id == 27835600)));
    if (ca_type_target) {
        ca_in_type_capture = true;
        expr left_type = infer_type(t);
        expr right_type = infer_type(s);
        std::string left_summary, right_summary;
        anatomy::ca_skeleton(left_type, 3, left_summary);
        anatomy::ca_skeleton(right_type, 3, right_summary);
        if (std::FILE * f = anatomy::ca_type_stream()) {
            std::fprintf(f, "TYPE_EVENT call=%llu leftHash=%llu rightHash=%llu leftTypeHash=%llu rightTypeHash=%llu\n",
                static_cast<unsigned long long>(anatomy_scope.id),
                static_cast<unsigned long long>(anatomy_scope.left_hash),
                static_cast<unsigned long long>(anatomy_scope.right_hash),
                static_cast<unsigned long long>(hash(left_type)),
                static_cast<unsigned long long>(hash(right_type)));
            bool const type_skeleton_only = std::getenv("DCC_FM_TYPE_SKELETON_ONLY") != nullptr;
            bool const full_ql_type = ql_type_target &&
                anatomy::fm_selected_id(std::getenv("DCC_QL_FULL_TYPE_HASHES"), anatomy_scope.left_hash);
            if ((!std::getenv("DCC_FM_TYPE_SKIP_ROOT_REPR") && !type_skeleton_only) || full_ql_type) {
                std::fprintf(f, "LEFT_TYPE_SKELETON %s\nRIGHT_TYPE_SKELETON %s\n",
                    left_summary.c_str(), right_summary.c_str());
                anatomy::capture_selected_expr(f, "LEFT_TYPE", left_type);
                anatomy::capture_selected_expr(f, "RIGHT_TYPE", right_type);
            }
            if (anatomy::head(t) == "Quot.lift" || ql_type_target ||
                anatomy::fm_selected_id(std::getenv("DCC_FM_TYPE_ARGS"), anatomy_scope.id)) {
                buffer<expr> left_args, right_args;
                get_app_args(t, left_args);
                get_app_args(s, right_args);
                unsigned first_arg = std::getenv("DCC_FM_TYPE_ARG_START") ?
                    std::strtoul(std::getenv("DCC_FM_TYPE_ARG_START"), nullptr, 10) : 0;
                for (unsigned i = 0; i < left_args.size() && i < right_args.size(); ++i) {
                    if (i < first_arg) continue;
                    expr left_arg_type = infer_type(left_args[i]);
                    expr right_arg_type = infer_type(right_args[i]);
                    std::fprintf(f, "ARG_TYPE index=%u leftHash=%llu rightHash=%llu leftTypeHash=%llu rightTypeHash=%llu\n",
                        i, static_cast<unsigned long long>(hash(left_args[i])),
                        static_cast<unsigned long long>(hash(right_args[i])),
                        static_cast<unsigned long long>(hash(left_arg_type)),
                        static_cast<unsigned long long>(hash(right_arg_type)));
                    if (type_skeleton_only) {
                        std::string ls, rs;
                        anatomy::ca_skeleton(left_arg_type, 4, ls);
                        anatomy::ca_skeleton(right_arg_type, 4, rs);
                        std::fprintf(f, "ARG_TYPE_SKELETON index=%u left=%s right=%s\n",
                            i, ls.c_str(), rs.c_str());
                    } else {
                        anatomy::capture_selected_expr(f, "ARG_LEFT_TYPE", left_arg_type);
                        anatomy::capture_selected_expr(f, "ARG_RIGHT_TYPE", right_arg_type);
                    }
                }
            }
        }
        ca_in_type_capture = false;
    }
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
        anatomy::fm_selected_id(std::getenv("DCC_HB_CAPTURE_CALL"), anatomy_scope.id))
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
    size_t fm_start = anatomy::fm_step ? get_kernel_heartbeat() : 0;
    uint64_t fm_call = anatomy::fm_step ? anatomy::data.calls + 1 : 0;
    bool r = is_def_eq_core(t, s);
    if (r)
        cache_success(t, s);
    if (r && anatomy::fm_step && get_kernel_heartbeat() >= fm_start + 1000)
        anatomy::fm_origins.emplace(anatomy::fm_key(t, s),
            anatomy::fm_origin{anatomy::fm_step, fm_call,
                get_kernel_heartbeat() - fm_start, fm_start, get_kernel_heartbeat()});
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
