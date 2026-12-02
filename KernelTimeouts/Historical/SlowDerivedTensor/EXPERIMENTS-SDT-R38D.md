# Round 38 D: D and D' in the actual lineage

**[KERNEL-DEFEQ]** The paired adapter comparison is root 2181/call 1/event 7787. Both complete `Functor.IsLeftDerivedFunctor₂/21` operands have `DerivedCategory/4` at arguments 2, 3, and 4; their source K applications are at the same `arg11.arg5` path. The left K instance is canonical/19, the right is shortcut/8. [Complete operands](sdtr38/data/adapter-first-pair-full.txt), [argument and path extraction](sdtr38/data/adapter-paths.txt), [lossless DAG](sdtr38/data/adapter-first-pair-nodes.tsv).

| Role in event 7787 | Left exact node/head | Right exact node/head | Relationship and capture |
|---|---|---|---|
| [KERNEL-DEFEQ] D target | `arg2-4 = 29927`, `DerivedCategory/4` | `arg2-4 = 4101`, `DerivedCategory/4` | Same target category kind on both sides. [Nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] MC-D | `arg10 = 29962`, `curriedTensor D/3`; `.arg2 = 29961`, `DerivedCategory.instMonoidalCategory/11` | `arg10 = 4910`, `curriedTensor D/3`; `.arg2 = 4665`, `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory/10` | Distinct compiled D providers occur alongside the K difference. [Nodes](sdtr38/data/adapter-first-pair-nodes.tsv), [specialized provider](sdtr38/data/r38-target-value.raw.zst), [wrapper](sdtr38/data/r38-mc-d-wrapper-value.raw.zst) |
| [KERNEL-DEFEQ] Source MC-K | `arg11.arg5 = 30236`, `curriedTensor K/3`; `.arg2 = 30235`, canonical/19 | `arg11.arg5 = 4938`, `curriedTensor K/3`; `.arg2 = 4651`, shortcut/8 | Corresponding source positions already differ at entry. [Nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |

**[KERNEL-CHECK]** No node in the complete adapter declaration-check DAG contains `CategoryTheory.DerivedMonoidal`, `CategoryTheory.toDerivedMonoidal`, or `CategoryTheory.DerivedMonoidal.instMonoidalCategory`. Thus D' and MC-D' have no first exposure event in root 2181, no operand there, and no reduction there that supplies a K instance. The [D' scan](sdtr38/data/adapter-dprime.json), [scanner source](sdtr38/probes/scan_dprime.py), and full [archive hashes](sdtr38/STREAM-SHA256.tsv) give this bounded negative.

**[COMPILED, RECONSTRUCTED]** D' does occur earlier in the proof construction's compiled generic field and D' derivedness declarations. In the concrete generic field proposition, [source `Functor.comp`](sdtr38/data/r38-source-comp.raw.zst) has [canonical `curriedTensor K`](sdtr38/data/r38-source-arg-6.raw.zst) at `arg6` and a [D' `whiskeringRight`/`toDerivedMonoidal` transport](sdtr38/data/r38-source-arg-7.raw.zst) at `arg7`; that transport contains no MC-D' head. The separate [D' derivedness Type](sdtr38/data/r38-dprime-decl-type.raw.zst) does contain MC-D'. These are complete compiled/proposition captures, not operands of adapter root 2181.

**[KERNEL-CHECK, KERNEL-DEFEQ]** The generic field's own declaration check first exposes D' on both sides at event 191/root 14447, after its declared-Type snapshot at event `D 1`; it has no MC-D' occurrence. The D' derivedness declaration check has D' and MC-D' in its declared Type snapshot `D 1`; MC-D' first appears in actual DefEq operands on both sides at event 814/root 39834. Neither check has a canonical/shortcut source pair. [Generic field nodes](sdtr38/data/generic-field-nodes.tsv.zst), [events](sdtr38/data/generic-field-events.tsv.zst), [D' scan](sdtr38/data/generic-field-dprime.json); [derivedness nodes](sdtr38/data/dprime-derivedness-nodes.tsv.zst), [events](sdtr38/data/dprime-derivedness-events.tsv.zst), [D' scan](sdtr38/data/dprime-check-dprime.json).

**[UNKNOWN]** The presence of D' or MC-D' in earlier compiled declarations does not establish that either causes the two K heads at adapter event 7787. At that paired entry both K arguments and both MC-D arguments were already fixed in compiled expressions; the Kernel performs no fresh instance search. [Bridge Type](sdtr38/data/r38-bridge-decl-type.raw.zst), [adapter Type](sdtr38/data/r38-adapter-decl-type.raw.zst), [event 7787](sdtr38/data/adapter-first-pair-events.tsv).

## Stage D compared pairs

| Evidence | Pair relevant to D/D' | Finding | Lossless capture |
|---|---|---|---|
| [KERNEL-DEFEQ] | Adapter root 2181/call 1 `arg10` | MC-D specialized / MC-D wrapper, both at D | [operand DAG](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] | Adapter root 2181/call 1 `arg11.arg5` | Canonical / shortcut K at corresponding source positions | [operand DAG](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] | Generic field root 14447/event 191 | D'/D' in its own check | [nodes](sdtr38/data/generic-field-nodes.tsv.zst), [events](sdtr38/data/generic-field-events.tsv.zst) |
| [KERNEL-DEFEQ] | D' derivedness root 39834/event 814 | MC-D'/MC-D' in its own check | [nodes](sdtr38/data/dprime-derivedness-nodes.tsv.zst), [events](sdtr38/data/dprime-derivedness-events.tsv.zst) |
