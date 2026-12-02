# Round 38 B: declaration Kernel checks

**[KERNEL-CHECK]** The [observer patch](sdtr38/probes/observer-r38.patch) records declaration entry/exit, declared Type, value, inferred Type, the `Kernel.check` phase, and the following inferred-vs-declared DefEq phase. The [trace runner](sdtr38/probes/trace_decls.sh) recompiles each original module with its Lake-generated setup and a declaration-name DAG filter. The [archive manifest](sdtr38/CAPTURE-SHA256.tsv) and [stream hashes](sdtr38/STREAM-SHA256.tsv) identify full traces; the report-linked reduced traces preserve complete Expr nodes, universe levels, local declarations, DefEq operands, results, and parent IDs.

**[KERNEL-CHECK, KERNEL-DEFEQ]** In each row, `E` is the number of actual DefEq-entry events inside the named declaration check. The zero/positive result scans corresponding source `curriedTensor K` applications in every `E` operand; the [scanner source](sdtr38/probes/scan_dag.py) distinguishes these from mere instance-constant co-occurrence. Each check compiled successfully.

| Source declaration and location | Check roots | E entries | Cross-source entries | Lossless check capture |
|---|---:|---:|---:|---|
| [KERNEL-CHECK] Bifunctor-counit generated proof, `Monoidal/Derived.lean:111` | 9338-9631 | 1,261 | 0 | [nodes](sdtr38/data/bifunctor-generated-proof-nodes.tsv.zst), [events](sdtr38/data/bifunctor-generated-proof-events.tsv.zst) |
| [KERNEL-CHECK] `DerivedMonoidal.instIsLeftDerivedFunctor₂BifunctorCounit`, line 111 | 9632-9894 | 657 | 0 | [nodes](sdtr38/data/bifunctor-counit-nodes.tsv.zst), [events](sdtr38/data/bifunctor-counit-events.tsv.zst) |
| [KERNEL-CHECK] Generic field `curriedTensor_hasLeftDerivedFunctor₂`, line 144 | 14400-14532 | 161 | 0 | [nodes](sdtr38/data/generic-field-nodes.tsv.zst), [events](sdtr38/data/generic-field-events.tsv.zst) |
| [KERNEL-CHECK] Generated D' helper, enclosing line 338 | 39462-39680 | 521 | 0 | [nodes](sdtr38/data/generated-helper-nodes.tsv.zst), [events](sdtr38/data/generated-helper-events.tsv.zst) |
| [KERNEL-CHECK] D' derivedness instance, line 338 | 39681-39889 | 234 | 0 | [nodes](sdtr38/data/dprime-derivedness-nodes.tsv.zst), [events](sdtr38/data/dprime-derivedness-events.tsv.zst) |
| [KERNEL-CHECK] Generated specialized-bridge proof, `DerivedCategory/Monoidal.lean:45` | 18045-18690 | 1,887 | 0 | [nodes](sdtr38/data/generated-bridge-nodes.tsv.zst), [events](sdtr38/data/generated-bridge-events.tsv.zst) |
| [KERNEL-CHECK] Specialized bridge instance, line 45 | 18691-19337 | 842 | 0 | [nodes](sdtr38/data/specialized-bridge-nodes.tsv.zst), [events](sdtr38/data/specialized-bridge-events.tsv.zst) |
| [KERNEL-CHECK] Direct adapter, `Instances/DerivedCategory.lean:45` | 1692-2182 | 102,992 | 153, all in root 2181 | [first-pair nodes](sdtr38/data/adapter-first-pair-nodes.tsv), [events](sdtr38/data/adapter-first-pair-events.tsv), [full archive](sdtr38/CAPTURE-SHA256.tsv) |
| [KERNEL-CHECK] Direct consumer, `Direct.lean:22` | 1-556 | 8,091,397 | 0 | [root 556 nodes](sdtr38/data/direct-control-nodes.tsv), [events](sdtr38/data/direct-control-events.tsv), [full archive](sdtr38/CAPTURE-SHA256.tsv) |

**[KERNEL-CHECK, KERNEL-DEFEQ]** The first source-paired entry is the adapter's root 2181, call 1, event 7787: left node 30296 and right node 30352, both `Functor.IsLeftDerivedFunctor₂/21`. Its complete operands are in the [full call capture](sdtr38/data/adapter-first-pair-full.txt); their structural paths and heads are in the [node DAG](sdtr38/data/adapter-first-pair-nodes.tsv) and [path extraction](sdtr38/data/adapter-paths.txt). The entry is inside `Kernel.check` of the adapter value: `P 1686` begins value checking, while `D 1224695` records its inferred Type and `P 1224696` begins the later declared-Type DefEq. [Event stream](sdtr38/data/adapter-first-pair-events.tsv), [declaration markers](sdtr38/data/adapter-decl-events.tsv).

**[KERNEL-DEFEQ]** Root 2180, call 1/event 2908, earlier in that same adapter value check, contains shortcut and canonical instance constants; its call 7/event 2932 compares the two concrete K applications. Neither root 2180 operand contains a source `curriedTensor K` application. [Complete operands](sdtr38/data/adapter-root2180-full.txt), [DAG and event entries](sdtr38/data/adapter-first-pair-nodes.tsv), [scan](sdtr38/data/adapter-scan.json).

**[KERNEL-CHECK, KERNEL-DEFEQ]** Adapter root 2182, call 1/event 1224697, is the later inferred-vs-declared Type comparison; both source applications are shortcut/shortcut. The actual Direct final Type comparison is root 556, call 1/event 6490, also shortcut/shortcut. The Direct full check scan found zero cross-head `E` operands, even without restricting to source tensors. [Adapter complete operands](sdtr38/data/adapter-root2182-full.txt), [adapter scan](sdtr38/data/adapter-scan.json), [Direct complete DAG operands](sdtr38/data/direct-control-nodes.tsv), [Direct event](sdtr38/data/direct-control-events.tsv), [Direct path extraction](sdtr38/data/direct-control-paths.txt), [Direct declaration markers](sdtr38/data/direct-decl-events.tsv), [Direct scan](sdtr38/data/direct-scan.json).

## Stage B compared pairs

| Evidence | Pair | Finding | Lossless capture |
|---|---|---|---|
| [KERNEL-DEFEQ] | Adapter root 2180/call 7 K applications | Shortcut/canonical before any source pair | [full operands](sdtr38/data/adapter-root2180-full.txt), [nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] | Adapter root 2181/call 1 source tensors | Canonical/shortcut at corresponding `arg11.arg5` | [full operands](sdtr38/data/adapter-first-pair-full.txt), [nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] | Adapter root 2182/call 1 Types | Shortcut/shortcut | [full operands](sdtr38/data/adapter-root2182-full.txt) |
| [KERNEL-DEFEQ] | Direct root 556/call 1 Types | Shortcut/shortcut | [nodes](sdtr38/data/direct-control-nodes.tsv), [events](sdtr38/data/direct-control-events.tsv) |

**[REPLAY]** The older Root 540 diagnostic `Kernel.isDefEq` belongs to a separate invocation and is not assigned any of the root IDs above. [Historical manifest](sdtr36/DAG-MANIFEST.md).
