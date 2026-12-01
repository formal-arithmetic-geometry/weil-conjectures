# Round 35 D: original type conversion to STM execution map

Evidence labels: **[K35]** executed Kernel event; **[L35]** exhaustive expression-lineage scan; **[V34]** prior compiled-value replay; **[R34]** prior aligned STM comparison; **[G]** unclosed expression-transfer edge. The [DAG capture](sdtr35/DAG-MANIFEST.md) supplies exact original-root expressions.

## Execution boundary

**[K35,L35]** The original conversion compares `IsLeftDerivedFunctor₂` Types at root 540 and enters the specialized `MC-D` field applications `_aux_1`, `_aux_3`, and `_aux_5`. The latest confirmed generic-provider argument is `DerivedCategory.hasDerivedMonoidalCategory` at `_aux_1` child call 52 and `_aux_3` child call 515; this is a provider *argument*, not an unfolded generic proof field. No actual expression in compared operands, comparison-level results, intermediate results or inferred-type returns contains the generic `curriedTensor_hasLeftDerivedFunctor₂` application. [Call 52](sdtr35/data/call-52.raw.gz), [call 510](sdtr35/data/call-510.raw.gz), [lineage](sdtr35/data/lineage-final.raw.gz).

**[K35,L35]** `Functor.comp` first occurs nested in a reduction result at call 2, and first in compared operands at call 6,199,687. That latter call belongs to outer child index 9 and has `Functor.comp` argument 6 equal to `Functor.prod`; it is not the STM source composition. Neither STM's `D'` target nor a generic derivedness field is present in any scanned expression. [Call 2](sdtr35/data/call-2.raw.gz), [call 6199687](sdtr35/data/call-6199687.raw.gz), [lineage](sdtr35/data/lineage-final.raw.gz).

**[V34,R34]** Separately, compiled proof-value replay produces a concrete ten-argument `Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂` application. Its argument 4 is MC-K-canonical. In an aligned context, its source `Functor.comp` is structurally different from both STM expressions but Kernel DefEq is `true` to each. STM left uses canonical K, STM right shortcut K; their comparison belongs to the prior replay, not to root 540. [Round 34 C](EXPERIMENTS-SDT-R34C.md), [specialized source](sdtr34/data/C-specialized-source.raw.gz), [STM left](sdtr34/data/C-aligned-stm-left.raw.gz), [STM right](sdtr34/data/C-aligned-stm-right.raw.gz), [match result](sdtr34/data/match34.out).

**[G]** The unclosed edge is the step from a successfully compared specialized `_aux_*` *type* application to unfolding its proof *value* and beta-applying the generic field. No such delta/beta event executes in root 540. Consequently the original type conversion constructs neither STM source functor; exact or definitional correspondence to an original-root source expression is inapplicable. The independent compiled-value source has definitional correspondence only. [DAG](sdtr35/DAG-MANIFEST.md), [event graph](sdtr35/KERNEL-EVENT-GRAPH.md).

## Compared pairs selected for this stage

Each original-root row has a [lossless DAG record](sdtr35/DAG-MANIFEST.md); the separate aligned comparison has its own raw operands.

| Evidence | Relevant pair | Result | Capture |
|---|---|---|---|
| [K35] | Call 2: original `IsLeftDerivedFunctor₂` bodies, with nested `Functor.comp` after reduction | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 2](sdtr35/data/call-2.raw.gz) |
| [K35] | Call 6199687: outer `DFunLike.coe` operands, nested `Functor.prod` composition | true | [DAG](sdtr35/DAG-MANIFEST.md), [call 6199687](sdtr35/data/call-6199687.raw.gz) |
| [R34,V34] | Compiled specialized source / aligned STM left | structurally false; Kernel DefEq true | [source](sdtr34/data/C-specialized-source.raw.gz), [left](sdtr34/data/C-aligned-stm-left.raw.gz), [result](sdtr34/data/match34.out) |
| [R34,V34] | Compiled specialized source / aligned STM right | structurally false; Kernel DefEq true | [source](sdtr34/data/C-specialized-source.raw.gz), [right](sdtr34/data/C-aligned-stm-right.raw.gz), [result](sdtr34/data/match34.out) |
