# Slow Derived Tensor amplification: fresh M0 experiments

## Scope and evidence

This pass ran new Lean 4.33.1 processes on the historical M0 comparison. M0 is
the inferred-versus-declared type comparison for the slow derived tensor
consumer, not the later Lean 4.35.0 Root 540, 2181, or 556. The producer is the
canonical/shortcut `MonoidalCategory` expression mismatch; `whiskerRight` and
`NatTrans.app` transmit it into the uncurried functor; dependent target Hom
types, equality endpoints, and Kernel comparison strategy amplify it. An
API-level control changes the construction being compared even when its new
term is kernel-valid. Child replay timings overlap and are never summed as
exclusive root charges.

The consumer revision is `bdab171985a5e6c6e44fc3920386b89fc5627ca3`,
Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`, Lean is 4.33.1,
and the pinned Kernel source is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
One detached worktree used packages from a tree at that identical Mathlib
revision; only the required tensor import cone was rebuilt. A stale copied
build initially produced a different root, 559 with 6,267,703 calls. That
capture is excluded. Rebuilding the import cone restored the historical
identity below. The workspace stayed below the 10 GB scratch budget and the
filesystem had 165 GB available during the runs.

## WS0: exact root identity

The rebuilt fresh counters run returns `true` at root 557 with **6,239,533**
recursive DefEq calls, depth 95, 26,192.510 ms comparison-exclusive and
19,861.596 ms reduction-exclusive time. The surrounding exact-root call
reported 51,745 ms. The old pinned capture has the same root and call count.
The fresh inferred/declared expression hashes are **707426742/65806873**,
matching the old selected-call capture; their tree sizes are 5,361/18,817.
The fresh traced run again has 6,239,533 calls. Counter, trace, and selected
capture wall times differ because the observer work differs. The complete
compressed event pass has terminal coverage **6,239,533/6,239,533** calls and
**16,938,205** events; its zstd integrity check passed. Its observer-heavy
root took 100,103.921 ms and is not a baseline performance comparison.

The separate 4.35.0 evidence retains its own identities: direct Root 540,
adapter Root 2181, and shortcut/shortcut Root 556. None is substituted for
M0. The [identity ledger](sdtamp/root-identity.tsv) records the revisions.

## WS5: reuse, binders, and expression size

The trace captured the first **5,000,000** exact comparison pairs: 3,333,873
distinct exact pairs and 1,666,127 repeats (33.32% repeats), with 2,513,280
structurally distinct pairs. All 78,836 captured proposition pairs are
distinct; 78,834 are structurally distinct. These are observer pair counts,
not entries in the Kernel success cache. The same M0 run records 1,431,294
successful cache lookups, 6,266,891 successful-cache misses, 115,568
failure-cache misses, and zero failure-cache hits. It makes 365,398 binder
instantiations, timed at 390.411 ms inside the observer, with 46,254 Pi-domain
comparisons. The measured substitution time is small relative to the 67,069
ms instrumented root, while substituted expressions expose large repeated
comparison work.

The exact pinned cache key is an ordered pair of full `expr` values, sorted by
`hash(expr)`; equal-hash keys are searched in both orientations. See
`type_checker.cpp:941-977`. No separate local-context identifier or
alpha-normalized shape is part of that key. The 12 selected M0 frames record
the root expression hashes and their local declarations: root entry has zero
locals, nine early chain frames have 12, and two later chain frames have 24.
The local context supplies free-variable identities in the compared
expressions; a hash pair alone is only a diagnostic and cannot identify a
cache entry. The JSONL `context` field is an observer fingerprint of the
expression pair and category, not a local-context ID or part of the Kernel
cache key. The complete selected expressions and declarations are in the
compressed archive.

The DAG probe opens the same five `map_comp` binders on both sides. Each
domain is pointer-shared and compares in under 1 ms: three `Prod` domains have
156 distinct structural DAG nodes per side and two `Quiver.Hom` domains have
180. The opened equality has tree sizes 2,096,151/1,805,739 but only
690/570 structural DAG nodes. Its carrier has 555/435 nodes; LHS 623/503;
RHS 642/522. Before opening, the uncurried map field has tree sizes
565,629/487,437 and DAG nodes 620/501; map_comp has tree sizes
77,697/66,519 and DAG nodes 555/435. Thus the large tree-size increase after
binder instantiation mainly repeats shared subexpressions; DAG counts grow
much less. The DAG count is structural `Expr` equality, not pointer count or
allocated-node bytes. The [reuse ledger](sdtamp/binder-reuse.tsv) and
[DAG ledger](sdtamp/dag.tsv) retain the measurements.

## H6: exact Kernel path

The M0 trace follows the generated `HasLeftDerivedFunctor₂` proposition type
to `Functor.mk`, then its `map` and `map_comp` fields. The `map_comp` path
passes through five binder bodies to an `Eq`; its RHS
`CategoryStruct.comp` subtree takes 24,002 ms in the traced root and its LHS
takes 19,950 ms. The map field subtree takes 20,260 ms. These are same-root
subtree times, including descendants, and should not be added.

In pinned `type_checker.cpp:1171-1231`, `is_def_eq_core` first tries quick
equality, then cheap WHNF that avoids reducing projections, proof
irrelevance, lazy delta, paired-projection comparison, second WHNF, and
application congruence. The M0 trace records 3,348,128 quick exits; 78,836
proof-irrelevance exits; 145,821 lazy-delta exits; 1,099,014 projection exits;
308,994 second-WHNF exits; and 1,258,740 application exits. Projection
accounts for 20,015 ms comparison-exclusive time, application for 14,841 ms
comparison-exclusive plus 13,973 ms reduction-exclusive time. These branch
counts and source order tie the strategy to the dominant map/map_comp frames.
In the complete event stream, initial cheap WHNF changed both operands 74,928
times and only the left 129 times; the later projection-permitting WHNF changed
both operands 308,994 times. It left both unchanged 1,258,740 times before
application comparison. These are reduction-event outcomes, not extra branch
charges.

`lazy_delta_reduction_step` (`type_checker.cpp:999-1055`) first tries a
projection on the opposite side when only one side is delta reducible. With
two delta candidates it compares reducibility hints and unfolds the selected
side; equal regular hints for the same definition first try argument DefEq,
then unfold both if that fails. `lazy_delta_proj_reduction` and the paired
projection branch (`type_checker.cpp:1123-1139,1216-1221`) compare projection
sources before forcing the projection. The trace establishes aggregate branch
costs but does not record the exact first delta candidate, its hint pair, or
which side unfolded in each `map` or `map_comp` frame. These specific choices
remain unmeasured, not inferred from the source alone.

## Factorial controls and map_comp split

The source mismatch × outer `whiskerRight` matrix is now complete at the
API level. With original source and outer field, the historical U child takes
6,239,463 calls (45.878 s median). With original source and aligned outer
field, U takes 617,758 calls (4.424 s); map/map_comp take 168,438/337,275
calls. With aligned source and original outer field, U/map/map_comp take
4/1/2 ms. The new aligned-source plus aligned-outer construction is
kernel-valid and returns `true` in **9/3/5 ms** for U/map/map_comp. The last
three cells change the original obligation. Source alignment largely
collapses the outer mismatch, so millisecond timing noise prevents a useful
numeric interaction estimate. There is still no measured type-preserving
alternative target representation; this is an exact missing measurement,
not a claim that every possible alternative is ill-typed.

The new `map_comp` comparison splits its five opened binder domains, Eq
carrier, LHS, and RHS in the same local context. All five domains are
pointer-shared and compare `true` in 0 ms. The Eq carrier compares `true` in
764 ms. The LHS compares `true` in **16,022 ms and 1,902,432 calls**; the RHS
compares `true` in **29,190 ms and 3,301,411 calls**. Both are
`CategoryStruct.comp`-headed. This obligation-preserving child replay
isolates the endpoints; its times overlap the full root. The RHS has two
transported map occurrences inside the final target composition, consistent
with its larger cost and tree size. The [factorial ledger](sdtamp/factorial.tsv)
and [split ledger](sdtamp/map-comp-split.tsv) give each cell and evidence type.

## H1-H11 verdicts

| Hypothesis | Verdict and measured basis | Exact remaining measurement |
|---|---|---|
| H1 dependent Hom/type propagation | Supported: carrier 764 ms; endpoints 16,022/29,190 ms | Per-node type/value split within the selected `NatTrans.app` |
| H2 `DerivedMonoidal` conditional amplifier | Conditional support: wrapper exposure is cheap; dependent target Hom is costly | Type-preserving alternate-target factorial cell |
| H3 higher-order `NatTrans.app` | Supported: old outer-app replay 13,116 ms versus inner map 629 ms; outer alignment reduces U calls | Original-root-preserving field intervention |
| H4 binder instantiation/reuse | Supported as pressure, not dominant substitution time: 365,398 instantiations; 3,333,873 distinct and 1,666,127 repeated pairs | Alpha-normalized reuse and per-frame cache-entry hit counts |
| H5 repeated expansion/sharing | Supported: RHS 3,301,411 calls versus LHS 1,902,432; opened Eq tree sizes exceed 1.8 million with under 700 DAG nodes | Non-overlapping same-root partition of the two RHS maps |
| H6 strategy/projection | Supported for aggregate M0 path: 1,099,014 projection exits and 1,258,740 application exits; source decisions match observed frames | First delta hint pair and selected unfolding side per dominant frame |
| H7 proof irrelevance/dependent propositions | Supported: 78,836 M0 proposition comparisons; proof bodies skipped, Eq endpoints costly | Provider-only charge inside M0 |
| H8 target composition | Conditional support: comp head is cheap; RHS transported args cost 29,190 ms | Type-preserving alternate composition representation |
| H9 object fields | Small direct effect; old `tensorObj` alignment leaves 6,043,673 U calls | Same-root indirect object endpoint partition |
| H10 universe/provider/localization | No independent effect in tested M0 controls | Same-typed provider-only M0 intervention |
| H11 coherence fields | Not observed on the M0 critical path | Direct M0 projection path, if one exists |

The [verdict ledger](sdtamp/hypotheses.tsv) distinguishes direct root evidence,
child replay, source inspection, API-level counterfactual, inference, and
unknown measurements. No Kernel defect is claimed.

## Artifacts and reproduction

[`sdtamp/`](sdtamp/) holds path-neutral summary ledgers, the fresh bounded
counter/trace/probe outputs, and the probe and observer source diff. The full
root event stream and selected-expression capture are compressed in the
external study archive; [`sdtamp/CAPTURE-SHA256.tsv`](sdtamp/CAPTURE-SHA256.tsv)
contains their checksums. Every published file is below 5 MB. The worktree
was removed after resolving its path; no commit or push was made.
