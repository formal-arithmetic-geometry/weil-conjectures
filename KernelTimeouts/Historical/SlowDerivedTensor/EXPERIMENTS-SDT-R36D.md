# Round 36 D: original Kernel lineage and K2 decision

Evidence labels: **[K36]** fresh full original-root DAG; **[L36]** exhaustive fresh lineage scan; **[O36]** exact extracted Expr; **[H35]** historical slice of an identical event stream; **[G36]** absent transition. [Archive manifest](sdtr36/DAG-MANIFEST.md) records full node/event checksums and reconstruction.

## Entry and operations

**[K36,O36]** Root 540 starts with inferred/checked Type versus stored/expected Type (hashes `2428420326`/`2598789972`). At source `root/binder_body[10]/argument[7]`, call 1245 compares `Functor.obj`; the original Kernel WHNF step exposes `Functor.mk` at call 1246. Its argument 5 is the generated `map`; argument 7 is the five-binder `map_comp` proof, whose inferred proposition is an `Eq` with two `CategoryStruct.comp` endpoints. The complete pre-entry Types, post-WHNF functors, fields, and Eq are linked below. [Types](sdtr36/data/r36-inferred.raw.zst) and [stored](sdtr36/data/r36-stored.raw.zst), [source inferred](sdtr36/data/r36-inferred-source-mk.raw.zst) and [stored](sdtr36/data/r36-stored-source-mk.raw.zst), [DAG](sdtr36/DAG-MANIFEST.md).

**[K36,L36]** The DAG records beta, delta, projection, WHNF, zeta, iota and dependent instantiation with root/call/parent/event IDs, side, before/after node IDs, and transparency data. A full scan of 8,090,168 compared operand pairs and 5,757,257 comparison-level reduction results found **zero canonical K occurrences**; shortcut K occurred in 1,101 operand expressions and 1,042 comparison-level results. In 29,128,403 inner reductions, canonical occurred 16 times and shortcut 5,190 times, but these are not paired canonical/shortcut operands. In 15,851,803 inferred-type returns, canonical occurred five times and shortcut 486 times. `D'` and generic derivedness fields occurred zero times in all these classes. [Lineage archive](sdtr36/DAG-MANIFEST.md), [root DAG result](sdtr36/data/root-dag.out).

**[K36,H35]** Canonical appears transiently inside a provider body, including the shortcut provider's canonical call after delta at call 1274; it is not a change of one source `curriedTensor K` operand's head. The fresh event/node stream hashes match the earlier round-35 stream byte for byte, allowing the [historical readable call-1274 slice](sdtr35/data/k-call-1274.raw.gz) to index the fresh archive. [Fresh archive hashes](sdtr36/DAG-MANIFEST.md).

## Separate field timelines

| Evidence | Original path | Entry K heads | Kernel path and cost | Lossless capture |
|---|---|---|---|---|
| [K36,O36] | `Functor.mk` argument 5, `map` | shortcut/shortcut, K1 | Three binder bodies lead to target composition and natural-transformation application; 19.300 s subtree | [L](sdtr36/data/r36-stored-field5.raw.zst), [R](sdtr36/data/r36-inferred-field5.raw.zst), [path trace](sdtr36/data/root-path.err) |
| [K36,O36] | `Functor.mk` argument 7, `map_comp` | shortcut/shortcut, K1 | Five binders lead to `Eq`; LHS 19.402 s, RHS 23.206 s, total 43.764 s subtree | [L Eq](sdtr36/data/r36-stored-mapcomp-eq.raw.zst), [R Eq](sdtr36/data/r36-inferred-mapcomp-eq.raw.zst), [path trace](sdtr36/data/root-path.err) |

**[L36,G36]** The last symmetric checkpoint is the actual entry and all subsequently compared operands with K present. There is no first asymmetric K2 checkpoint, so no operation can be named as its cause in this root. This is a bounded negative over the complete original-root event stream, not merely an outer-Type snapshot. Both costly fields were reached on that same root, and their exact operands preserve the shortcut/shortcut head. [Full lineage](sdtr36/DAG-MANIFEST.md), [map capture](sdtr36/data/r36-stored-field5.raw.zst), [Eq capture](sdtr36/data/r36-stored-mapcomp-eq.raw.zst).

## Compared pairs selected for D

| Evidence | Pair | Finding | Lossless capture |
|---|---|---|---|
| [K36] | Root 540, call 1 Type pair | shortcut/shortcut at entry | [checked](sdtr36/data/r36-inferred.raw.zst), [stored](sdtr36/data/r36-stored.raw.zst), [DAG](sdtr36/DAG-MANIFEST.md) |
| [K36] | Calls 1245/1246 source pair | shortcut/shortcut after Kernel WHNF | [checked](sdtr36/data/r36-inferred-source-mk.raw.zst), [stored](sdtr36/data/r36-stored-source-mk.raw.zst), [DAG](sdtr36/DAG-MANIFEST.md) |
| [K36] | `map_comp` Eq endpoints | K1 in both endpoints | [LHS](sdtr36/data/r36-stored-mapcomp-arg1.raw.zst), [RHS](sdtr36/data/r36-stored-mapcomp-arg2.raw.zst), [checked Eq](sdtr36/data/r36-inferred-mapcomp-eq.raw.zst) |
