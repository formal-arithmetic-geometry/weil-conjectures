# Slow Derived Tensor: dependent target and transported-map experiments

## Scope and identity

This round ran new Lean 4.33.1 processes on the historical M0 obligation. The
consumer revision is `bdab171985a5e6c6e44fc3920386b89fc5627ca3`, Mathlib
is `0df444a360eaa60ab8c11dca51a86af692955474`, and the Lean source is
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. A detached consumer worktree
shared packages only with a tree at that Mathlib revision; only the needed
tensor import cone was built. The M0 probe left the original theorem unchanged.
Its fresh counter run returned `true`, root **557**, operand hashes
**707426742/65806873**, **6,239,533** recursive calls, and depth 95. It
charged 28,713.695 ms comparison-exclusive and 20,692.281 ms
reduction-exclusive time. The fresh complete trace covered
**6,239,533/6,239,533** calls and 16,938,205 events. Trace overhead raised
the corresponding exclusive charges to 76,159.001/26,947.472 ms; no timing
from that run is compared to the counter run as a speedup. The separate Lean
4.35.0 roots retain their prior identities and are not mixed with M0.

The [identity ledger](sdtnr/root-identity.tsv),
[trace partition](sdtnr/map-comp-rhs-partition.tsv), and
[archive checksums](sdtnr/CAPTURE-SHA256.tsv) identify the measurements.
Compressed full event and selected-expression captures stay in the external
archive because their publication copies would exceed the artifact budget.
The [artifact index](sdtnr/README.md) gives the reproduction inputs.

## A. Target factorial

The 2x2 experiment varied the canonical/shortcut source mismatch and replaced
occurrences of the `DerivedMonoidal` target type with its direct `D` type. All
four rebuilt controls kernel-checked. The target replacement **changes the
compared API-level obligation**; it does not preserve M0. It deliberately
leaves `instCategoryDerivedMonoidal` category instances in place. Consequently
the experiment tests type-wrapper replacement at that boundary, not every
possible target representation or category instance.

| Cell | Source | Target type | U calls / ms | map calls / ms | map_comp calls / ms |
| --- | --- | --- | ---: | ---: | ---: |
| T11 | mismatch | `DerivedMonoidal` | 6,239,463 / 64,980 | 1,902,433 / 17,567 | 4,196,948 / 40,359 |
| T10 | mismatch | direct `D` | 6,239,457 / 64,060 | 1,902,433 / 17,400 | 4,196,948 / 40,549 |
| T01 | aligned | `DerivedMonoidal` | 1,484 / 13 | 352 / 5 | 984 / 8 |
| T00 | aligned | direct `D` | 1,478 / 10 | 352 / 4 | 984 / 7 |

These are **independent child replays**, with overlap between U, map, and
map_comp. The call interaction `T11-T10-T01+T00` is zero in all three tested
children. Timing interactions are 917, 166, and -191 ms respectively, small
against these observer-heavy runs. The direct target type gets materially
smaller as an Expr but does not reduce recursive work in these cells. This
weakens the proposed amplifier **for this replacement**; a type-preserving
alternative that changes the target category instance was not constructed,
so that wider hypothesis is open.

Focused replays agree: T11/T10 carrier comparisons both take 112,002 calls;
LHS both 1,902,432; RHS both 3,301,411. Their times are 838/824 ms,
18,218/17,653 ms, and 31,828/31,627 ms. Aligned T01/T00 take 54, 351,
and 698 calls at the same three endpoints. The inferred RHS map Hom type is
about 0.8 s with the mismatch and 1-2 ms in the aligned controls. The
[factorial ledger](sdtnr/target-factorial.tsv) and
[dependent-type ledger](sdtnr/target-dependent-types.tsv) give exact paths and
type sizes. The standalone type comparisons are child replays, not charges
from the original root.

## B. RHS decomposition

The opened `map_comp` conclusion is an `Eq`; its RHS is the outer
`CategoryStruct.comp` with `arg5 = map f` and `arg6 = map g`. The Kernel visits
the application arguments in reverse order, so `map g` appears first in the
root trace. Selected full Expr captures identify `g` as opened FVar
`_kernel_fresh.249637` in call 3,944,975 and `f` as
`_kernel_fresh.249636` in call 5,343,920. Both selected frames have the same
17 local declarations. Each transported map itself is an internal
`CategoryStruct.comp`: `arg5` is `NatTrans.app` and `arg6` is an inner
`Functor.map`. The `NatTrans.app.arg6` path is the outer `F.map`; the inner
map uses the target `DerivedMonoidal` at `arg2` and its category instance at
`arg3`. The [path ledger](sdtnr/map-comp-rhs-paths.tsv) records these AST
paths and trace IDs. The [selected-frame summary](sdtnr/selected-summary.tsv)
retains the FVar occurrence counts used to distinguish the two maps.

The complete parent-child trace gives a **non-overlapping, same-root**
partition:

| Region | Calls | Comparison-exclusive ms | Reduction-exclusive ms |
| --- | ---: | ---: | ---: |
| RHS `map g` | 1,398,945 | 17,043.883 | 6,735.416 |
| RHS `map f` | 895,554 | 9,445.535 | 3,322.104 |
| RHS composition outside both maps | 9 | 0.105 | 0.056 |
| LHS | 1,790,391 | 22,541.887 | 8,079.244 |
| `Eq` carrier | 111,953 | 1,380.013 | 500.777 |
| Eq/root surrounding | 2,042,681 | 25,747.578 | 8,309.875 |

The two RHS maps account for **2,294,499 of 2,294,508** RHS calls. RHS
exceeds LHS by 504,117 calls and 5,925.968 comparison-exclusive ms in this
same-root trace. The final composition frame itself contributes only nine
calls. Its arguments, including their dependent obligations, dominate; the
trace does not separately tag every dependent Hom comparison *inside* the map
intervals. Thus the partition proves where the cost lands, while a finer
value-versus-type split within those intervals remains open. The entries
sum to 6,239,533 calls and the trace's 76,159.001/26,947.472 ms charges.

Independent fresh replays of the two maps each take 1,902,432 calls, at
16,357/17,101 ms. The two `NatTrans.app` values take about 1,846,115 calls
and 16,462/16,644 ms; their inferred types take about 112,002 calls and
0.8 s. Inner `Functor.map` values take about 112,288 calls and 814/818 ms.
These replays overlap and cannot be summed or substituted for the same-root
partition.

## C and F. Natural-transformation and projection path

The [type/value ledger](sdtnr/nattrans-type-value.tsv) separates the outer
`NatTrans.app` value from its inferred type. The value is expensive in the
independent replay, while the isolated Hom type costs about 0.8 s. This
establishes a **replay-level** asymmetry, not an original-root allocation of
the value and type costs. The inner `Functor.map` is near the Hom type's cost.
The exact outer/inner projection-source comparison was not fully isolated.

On the original root, call 194 enters as a `MonoidalCategoryStruct.whiskerRight`
pair, hashes 2685485674/1447973046. Its initial cheap WHNF leaves that pair
unchanged. The subsequent projection WHNF sees a
`MonoidalCategoryStruct.proj` pair, hashes 4154418779/3053970311, and exposes
`Sheaf.monoidalCategory._aux_5`, hashes 2767524639/4059679355. Call 194 itself
takes only two calls and about 0.117 ms, so this is a transmission path, not
evidence that the projection source comparison is the dominant charge. The
[projection ledger](sdtnr/whiskerRight-projection.tsv) separates the phases.
The earlier `whiskerRight` field-alignment result remains an **API-level
counterfactual**. No original-obligation-preserving local intervention was
constructed here. Whether the source structure, field value, dependent type,
or downstream Hom causes its large downstream effect remains open.

## D. Kernel strategy

The copied observer records actual lazy-delta choices without changing
Kernel decisions. At the RHS frame 3,944,972,
`CategoryStruct.comp/CategoryStruct.comp` has `abbrev/abbrev` hints and both
sides unfold to `DFunLike.coe`; the subsequent `DFunLike.coe`,
`EquivLike.coe`, and `Equiv.toFun` pairs likewise unfold symmetrically.
`Equiv.proj/Equiv.proj` has no delta candidates at that point. At frame
3,944,974, the `CategoryStruct.comp` pair unfolds to
`MorphismProperty.instCategoryLocalization._aux_5` on both sides; its
`regular:4/regular:4` pair selects argument comparison. The later map frame
5,343,941 repeats this choice. The
[strategy ledger](sdtnr/kernel-dominant-frames.tsv) ties the selected choices
to call IDs and inclusive subtree charges. It is a selected-frame sample, not
a histogram of all 1,403,273 projections or 10,590,784 delta calls.

## E. Sharing, binders, and cache

The opened RHS has only **642/522 structural DAG nodes** despite tree sizes
1,364,295/1,174,407, yet its root subtree executes 2,294,508 comparisons.
Each transported map has **604/484** structural nodes and tree sizes
560,819/482,627. The `map f` and `map g` occurrences are neither pointer
identical nor structurally equal within either side; their opened FVars differ.
The DAG counts use structural `Expr` equality and are not pointer-node counts
or allocated-byte measurements. See the [DAG ledger](sdtnr/dag-visit-counts.tsv).

The own observer records 320,909 success-cache hits and 1,405,086 misses in
the first RHS map interval, versus 205,450 hits and 899,351 misses in the
second. Each has an approximately 18.6% success-hit fraction; a markedly
better second-map cache hit fraction does not explain its lower cost. The
root records 1,431,294 success hits, 6,266,891 success misses, 115,568
failure misses, and no failure hits. In the fresh trace's first five million
pairs, 3,333,873 are exact unique observer pairs and 1,666,127 are observer
repeats. These pair repeats are **not** Kernel cache hits. The selected RHS
frames retain the five opened binder identities `X,Y,Z,f,g` and 17 local
declarations. The [cache/context ledger](sdtnr/binder-cache-context.tsv)
records these separate observations. Per-node partner counts and offline
alpha-normalized pair classes remain unmeasured, so the complete reason for
every visit cannot yet be classified.

## Chain verdict

The canonical/shortcut source mismatch and its entry into the curried map are
established by the existing producer trace and the fresh exact M0 root. The
original-root path through `whiskerRight` to the natural-transformation and
functor-map structure is supported by traced reduction and exact child ASTs;
the causal split of projection source, field, and dependent type is open.
Dependent target Hom and composition types are reached directly in the opened
`map_comp` equality; their independent replay costs are measured. The
`map_comp` RHS splits into two disjoint transported-map subtrees by exact root
events, and these account for essentially all RHS calls. Selected projection,
application, and lazy-delta choices are established; the complete allocation
among their dependent subcomparisons is open. Small structural DAGs, distinct
opened morphisms, millions of visits, and cache misses are observed together;
the precise per-node partner and alpha-context explanation is still open.

The tested direct target-type replacement produces **zero call interaction**.
It supplies no evidence for a large conditional amplification from that
wrapper alone, while leaving other type-preserving target interventions
unresolved. The [hypothesis ledger](sdtnr/hypotheses.tsv) applies the stated
evidence standard to each claim. Full archives retain the raw stream and
selected full expressions; publication artifacts are bounded and path-neutral.
