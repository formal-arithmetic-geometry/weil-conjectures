# Round 35 status

Evidence labels: **[S35]** pinned source/build; **[K35]** executed Kernel event; **[L35]** exhaustive nested-expression scan; **[R34]** prior raw expression/control; **[V34]** compiled-value replay; **[G]** explicit observation boundary. See [provenance](PROVENANCE.md) and [capture manifest](DAG-MANIFEST.md).

**[S35,K35]** Complete direct `curriedTensor D` root at pinned revision, Lean v4.35.0, both shortcut instances and `IsLeftDerivedFunctor₂` abbreviation. Source elaboration succeeds, `Kernel.check` succeeds, and explicit type conversion returns `true` at root 540 with stored/inferred/proof hashes `2598789972` / `2428420326` / `844185037` and 8,090,168 recursive calls. [Source](data/Direct.lean), [plain replay](data/root-counter.out), [final replay](data/dag-final-replay.out).

**[K35]** Complete uncapped parented JSON stream: 21,937,593 events with 8,090,168 of 8,090,168 calls. Structural DAG: 159,758,011 expression nodes, 540,815 referenced local declarations, 8,090,168 entries and exits, 5,757,257 comparison-level reductions, 29,128,403 inner reductions, 15,851,803 actual type returns, 34,642,590 delta eligibility checks and 13,747,815 reducibility-hint retrievals. [DAG manifest](DAG-MANIFEST.md).

**[K35]** First `MC-D.tensorObj` demand call 48 returns paired specialized `_aux_1` applications compared at 49. `whiskerLeft` projects at 509 to `_aux_3` at 510; `whiskerRight` projects at 542 to `_aux_5` at 543. None of these auxiliaries is itself unfolded. [Event graph](KERNEL-EVENT-GRAPH.md), [stage B](../EXPERIMENTS-SDT-R35B.md).

**[L35]** D', MC-D', generic auxiliaries, `toDerivedMonoidal`, and generic derivedness field have zero nested occurrences in all captured operand, comparison-level reduction, inner reduction and actual inferred-type classes. Canonical K appears transiently in 16 inner results and five inferred types, but zero compared operands and zero comparison-level results. [Lineage](data/lineage-final.raw.gz), [stage B](../EXPERIMENTS-SDT-R35B.md).

**[K35]** Call 1274 unfolds two source K shortcut applications and then their canonical compiled bodies. No canonical/shortcut K2 operand pair occurs in this root. [K delta capture](data/k-ops-final.raw.gz), [stage C](../EXPERIMENTS-SDT-R35C.md).

**[V34,G]** The generic field with canonical K argument 4 and aligned STM source functors are known only from separate compiled-value and STM replays; the original conversion stops at specialized provider applications. [Stage D](../EXPERIMENTS-SDT-R35D.md).

**[S35]** Reports A-D, event graph, provenance, raw captures and checksums are packaged without repository commit. The isolated build worktree was removed after trace validation. [Capture hashes](CAPTURE-SHA256.tsv).
