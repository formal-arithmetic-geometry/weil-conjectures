# Round 36 A: Lean 4.35 Direct cost baseline

Evidence labels: **[P36]** pinned source/build; **[O36]** fresh compiled-expression or timing observation; **[K36]** fresh original Kernel root 540; **[L36]** exhaustive fresh root lineage; **[G36]** remaining gap. Raw expressions use lossless `Lean.Expr.repr` compressed with zstd. The [capture manifest](sdtr36/DAG-MANIFEST.md) identifies the archived full event graph.

## Fixed root and separate timings

**[P36]** Lean v4.35.0, Weil revision `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The direct consumer is `Round17.directTensorControl`, with `curriedTensor (DerivedCategory (Sheaf X.smallEtaleTopology A))` and proof `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor ...`. Its source SHA256 is `941730067661777abf9b433a8f657a0964c4dc8c45d5a6a985653378f2113d09`. Both shortcut instances are retained. Only `IsLeftDerivedFunctor₂` is restored to `abbrev`; the [patch](sdtr36/data/r36-abbrev.patch) records this. [Source](sdtr36/data/Direct.lean), [build log](sdtr36/data/cone-build.out).

**[O36]** Source elaboration completed in 63.94 s wall time, separately from proof checking. The compiled Type has ten binders and a 21-argument `IsLeftDerivedFunctor₂`; its WHNF is `IsLeftDerivedFunctor`. The proof value is the ten-argument adapter application. Complete stored Type, inferred Type, and value, including all universes and instances: [stored](sdtr36/data/r36-stored.raw.zst), [inferred](sdtr36/data/r36-inferred.raw.zst), [value](sdtr36/data/r36-value.raw.zst). [Elaboration timing](sdtr36/data/source-time.txt), [field extraction](sdtr36/data/field-open.out).

| Evidence | Separate run | Result | Capture |
|---|---|---:|---|
| [K36] | `Kernel.check` of the original proof value | 1 ms plain; 3 ms counted | [root probe](sdtr36/data/r36-kernel-root.lean), [counted result](sdtr36/data/root-counter.out) |
| [K36] | Explicit `Kernel.isDefEq` of inferred and stored Types, plain | true, 62.502 s | [root probe](sdtr36/data/r36-kernel-root.lean), [raw operands](sdtr36/data/r36-stored.raw.zst) and [inferred](sdtr36/data/r36-inferred.raw.zst) |
| [K36] | Same root with counters | true, 73.473 s, 8,090,168 calls | [result](sdtr36/data/root-counter.out), [counters](sdtr36/data/root-counter.err) |
| [K36] | Same root with path instrumentation | true, 87.400 s, 8,090,168 calls | [path trace](sdtr36/data/root-path.err) |
| [K36] | Same root with full DAG instrumentation | true, 239.358 s, 8,090,168 calls | [DAG result](sdtr36/data/root-dag.out), [archive manifest](sdtr36/DAG-MANIFEST.md) |

**[K36]** Stored Type hash `2598789972`, inferred Type hash `2428420326`, proof-value hash `844185037`; stored and inferred are structurally unequal and Kernel DefEq returns true. The direct Type conversion enters source argument 7 as `Functor.obj`, reduces it to `Functor.mk`, and compares its fields. In the path run, the source subtree accounts for 64.375 s; its `map` subtree 19.300 s and `map_comp` subtree 43.764 s. These are same-root subtree times, not independently replayed timings. The `map_comp` Eq endpoints account for 19.402 s (LHS) and 23.206 s (RHS); the `map` path contains costly `NatTrans.app` projections. [Path trace](sdtr36/data/root-path.err), [full `map_comp` Eq](sdtr36/data/r36-stored-mapcomp-eq.raw.zst) and [inferred Eq](sdtr36/data/r36-inferred-mapcomp-eq.raw.zst).

**[O36,K36]** The original source operand at call 1245 is an uncurried `Functor.obj`; call 1246 exposes `Functor.mk`. The exact extracted `Functor.mk` values are [stored](sdtr36/data/r36-stored-source-mk.raw.zst) and [inferred](sdtr36/data/r36-inferred-source-mk.raw.zst). This extraction uses Meta WHNF for readable fields; the independent original Kernel event confirms the transition. The complete [root DAG](sdtr36/DAG-MANIFEST.md) retains before/after operations. No reconstructed STM equality was used.

## Compared pairs selected for A

| Evidence | Original-root pair | Result | Lossless capture |
|---|---|---|---|
| [K36] | Root 540, call 1: inferred versus stored Type | DefEq true | [inferred](sdtr36/data/r36-inferred.raw.zst), [stored](sdtr36/data/r36-stored.raw.zst), [DAG](sdtr36/DAG-MANIFEST.md) |
| [K36] | Call 1245 to 1246: source `Functor.obj` to exposed `Functor.mk` | compared, structurally unequal | [stored source](sdtr36/data/r36-stored-source-mk.raw.zst), [inferred source](sdtr36/data/r36-inferred-source-mk.raw.zst), [DAG](sdtr36/DAG-MANIFEST.md) |
| [K36] | `Functor.mk` argument 5: `map` | compared, costly subtree | [stored map](sdtr36/data/r36-stored-field5.raw.zst), [inferred map](sdtr36/data/r36-inferred-field5.raw.zst) |
| [K36] | `Functor.mk` argument 7: `map_comp` | compared, costly subtree | [stored field](sdtr36/data/r36-stored-field7.raw.zst), [inferred field](sdtr36/data/r36-inferred-field7.raw.zst), [DAG](sdtr36/DAG-MANIFEST.md) |

**[G36]** The full event graph preserves precise call parentage and operations in the archive. The reduced repository copy does not duplicate the 2.9 GB split graph.
