# Round 35 A: complete direct Kernel conversion trace

Evidence labels: **[S35]** pinned source/build; **[K35]** executed Kernel event; **[L35]** exhaustive expression-lineage scan; **[R34]** prior exact raw Type; **[G]** observation boundary. All call IDs below belong to the explicit type-conversion root 540. The [DAG manifest](sdtr35/DAG-MANIFEST.md) specifies the lossless expression and event capture; the linked readable slices are indexes into it.

## Root and independent operations

**[S35,R34]** The direct `curriedTensor D` source, with both shortcut instances and only `IsLeftDerivedFunctor₂` restored to `abbrev`, is [Direct.lean](sdtr35/data/Direct.lean). Its SHA-256 is `941730067661777abf9b433a8f657a0964c4dc8c45d5a6a985653378f2113d09`. The pinned source revision is `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`, Lean v4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The unmodified initial expressions, including ten binder domains, 21 proposition arguments, universes and local instances, are the [stored Type](sdtr34/data/A-expected.raw.gz), [proof](sdtr34/data/A-proof.raw.gz), [Meta-inferred Type](sdtr34/data/A-meta-inferred.raw.gz), and [Kernel-inferred Type](sdtr34/data/A-kernel-inferred.raw.gz). The new DAG records their actual root nodes without truncation.

**[R34,K35]** The ten binder domains match structurally and the 21 original proposition arguments are preserved in their raw captures. The structural DAG contains no metavariable expression node, so this measured root has no metavariable assignment to record; all referenced free variables have local-declaration rows (540,815 each). [Round 34 inventory](EXPERIMENTS-SDT-R34A.md), [DAG](sdtr35/DAG-MANIFEST.md).

**[S35,K35]** Source elaboration compiled the direct declaration, independent of proof checking. `Kernel.check` of its proof returned successfully in 2 ms; explicit `Kernel.isDefEq` of inferred and stored Types returned `true` in 66,914 ms in the plain replay. Stored, inferred and proof hashes are respectively `2598789972`, `2428420326`, `844185037`: see [plain replay](sdtr35/data/root-counter.out), [source](sdtr35/data/Kernel35.lean), and [full replay](sdtr35/data/final-replay.out). These are distinct operations; the conversion trace begins only at root 540.

**[K35]** The uncapped parented observer recorded 8,090,168 entries and exits, 21,937,593 JSON events, and complete root coverage. The [complete event stream](sdtr35/DAG-MANIFEST.md) preserves every call's operands, parent, depth, branch and result. Its root exits `true`; the observational overhead changes elapsed time, not the expressions, call count or outcome. The [event graph](sdtr35/KERNEL-EVENT-GRAPH.md) gives the selected call paths.

## Actual outer order and provider demand

**[K35,R34]** Call 1 compares the two ten-binder Pi Types; call 2 enters their `IsLeftDerivedFunctor₂` bodies. After the abbreviation exposes `IsLeftDerivedFunctor`, the first dependent `Functor.obj` child is index 6 at call 38 (original proposition argument 10, target `curriedTensor D`). The second is index 7 at call 1245 (original argument 11, source containing `curriedTensor K`). Child index 8 (`Functor.prod`) is call 6,199,672; index 9 (`DFunLike.coe`) is call 6,199,687 (original argument 14, `μNatTrans` transport). Thus the actual demand order for the three requested original arguments is **10 -> 11 -> 14**. [Event stream](sdtr35/DAG-MANIFEST.md), [root slice](sdtr35/data/call-2.raw.gz), [round-34 argument inventory](EXPERIMENTS-SDT-R34A.md).

**[K35]** The 12 recursively compared arguments of call 2 appear in the following executed order. `Same?` uses the observer's structural comparison, not equality of 32-bit hashes. Every row's [DAG](sdtr35/DAG-MANIFEST.md) `E`/`R`/`X` records hold its complete checked/stored operands, first comparison-level reduction (if any), subsequent children and final result.

| Evidence | Child index | Call and checked/stored head | Same? | First comparison-level reduction | DefEq and lossless pair |
|---|---:|---|---|---|---|
| [K35] | 0 | 4 `Prod` / `Prod` | no | initial WHNF, then projection WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 1 | 13 `Prod` / `Prod` | no | initial WHNF, then projection WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 2 | 17 `DerivedCategory` / `DerivedCategory` | yes | none | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 3 | 18 `prod'` / `prod'` | no | initial WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 4 | 28 `prod'` / `prod'` | no | initial WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 5 | 37 `instCategoryDerivedCategory` / same head | no | none | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 6 | 38 `Functor.obj` / `Functor.obj` | no | initial WHNF, then projection WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 7 | 1245 `Functor.obj` / `Functor.obj` | no | initial WHNF, then projection WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 8 | 6199672 `Functor.prod` / `Functor.prod` | no | initial WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 9 | 6199687 `DFunLike.coe` / `DFunLike.coe` | no | initial WHNF, then projection WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 10 | 8090119 `MorphismProperty.prod` / same head | no | initial WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |
| [K35] | 11 | 8090160 `IsLocalization.prod` / same head | no | initial WHNF | true; [DAG](sdtr35/DAG-MANIFEST.md) |

**[K35]** The final replay counters record 24,067,168 WHNF calls, 13,747,815 delta calls, 12,417,435 beta reductions, 16 iota reductions, 272,380 zeta reductions, 2,015,439 projections, 3,689,234 proof-irrelevance attempts, and 1,885,807 successful cache hits. The DAG records actual before/after expressions and reducibility checks; the counter totals summarize the wider reducer activity. [Final counters](sdtr35/data/dag-final-replay.err), [DAG](sdtr35/DAG-MANIFEST.md).

**[K35]** The first demand for `MC-D.tensorObj` is the `MonoidalCategoryStruct.tensorObj` projection at call 48, via `1 -> 2 -> 38 -> 39 -> 45 -> 47 -> 48`. The projection's checked and stored returns are complete `DerivedCategory.instMonoidalCategory._aux_1` applications with hashes `1049406585` and `3123447159`; call 49 compares those applications and exits `true`. The exact before/after expression IDs are in the DAG `R` and `I` events at call 48. [Call 48](sdtr35/data/call-48.raw.gz), [call 49](sdtr35/data/call-49.raw.gz).

**[K35]** The subsequent source `Functor.obj` at call 1245 reaches the source K shortcut delta events at call 1274. The later `DFunLike.coe` comparison at 6,199,687 contains a nested `Functor.comp`, but it is the `Functor.prod` branch from the original proposition, not the STM tensor composition. [Call 1245](sdtr35/data/call-1245.raw.gz), [call 1274](sdtr35/data/k-call-1274.raw.gz), [call 6,199,687](sdtr35/data/call-6199687.raw.gz).

## Compared pairs selected for this stage

Each row links the exact lossless [DAG capture](sdtr35/DAG-MANIFEST.md); readable slices include full operands and are for navigation.

| Evidence | Root call and compared pair | Result | Readable capture |
|---|---|---|---|
| [K35] | 1: complete inferred/stored Pi Types | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 1](sdtr35/data/call-1.raw.gz) |
| [K35] | 2: `IsLeftDerivedFunctor₂` body applications | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 2](sdtr35/data/call-2.raw.gz) |
| [K35] | 38: first target `Functor.obj` | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 38](sdtr35/data/call-38.raw.gz) |
| [K35] | 48: `MC-D.tensorObj` projections | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 48](sdtr35/data/call-48.raw.gz) |
| [K35] | 49: paired specialized `_aux_1` applications | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 49](sdtr35/data/call-49.raw.gz) |
| [K35] | 1245: source `Functor.obj` | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 1245](sdtr35/data/call-1245.raw.gz) |
| [K35] | 1274: source K shortcut projection path | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 1274](sdtr35/data/k-call-1274.raw.gz) |
| [K35] | 6199687: later `DFunLike.coe` with nested `Functor.comp` | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 6199687](sdtr35/data/call-6199687.raw.gz) |

**[G]** The trace is a complete record of the explicit `Kernel.isDefEq` root, not an elaborator tactic trace. Inferred types are recorded when the Kernel actually calls `infer_type_core`; no extra inference was manufactured for each reduction. [Observer source](sdtr35/data/type_checker.cpp), [provenance](sdtr35/PROVENANCE.md).
