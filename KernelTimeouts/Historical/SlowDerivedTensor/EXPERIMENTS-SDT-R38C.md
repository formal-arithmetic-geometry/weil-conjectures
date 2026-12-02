# Round 38 C: first canonical/shortcut source comparison

**[KERNEL-CHECK, KERNEL-DEFEQ]** The first paired source entry is inside the actual compilation check of `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor`, not a separately authored equality. `Kernel.check` of its value starts at event `P 1686`; root 2180 first checks K-related arguments, then root 2181/call 1 enters at event `E 7787`. The later inferred-vs-declared Type comparison does not start until `P 1224696`. [Complete first operands](sdtr38/data/adapter-first-pair-full.txt), [event DAG](sdtr38/data/adapter-first-pair-events.tsv), [declaration markers](sdtr38/data/adapter-decl-events.tsv).

**[KERNEL-DEFEQ]** At `E 7787`, the complete left operand is DAG node `30296` (Expr hash `2436605107`) and the complete right operand is node `30352` (hash `3061275108`). Both are `CategoryTheory.Functor.IsLeftDerivedFunctor₂/21`. Their corresponding `arg11` values are `Functor.obj/6`; `arg11.arg5` is the complete source `curriedTensor K` application, node `30236` on the left and `4938` on the right. The source instance at `.arg2` is canonical/19, node `30235`, versus shortcut/8, node `4651`. The complete Exprs, levels, and 119 recorded local declarations are in the [lossless node DAG](sdtr38/data/adapter-first-pair-nodes.tsv); [path extraction](sdtr38/data/adapter-paths.txt) shows both identical structural paths. Stable occurrence IDs are `C1` = node 30236 and `S1` = node 4938, with enclosing proposition IDs `P1L` = 30296 and `P1R` = 30352.

**[KERNEL-DEFEQ]** The key argument spines at comparison entry are exact DAG references, not reconstructed substitutions:

| Position | Left node and head | Right node and head | Lossless capture |
|---|---|---|---|
| [KERNEL-DEFEQ] `arg0, arg1` | `29920` `HomotopyCategory/5` | `4095` `HomotopyCategory/5` | [operand DAG](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] `arg2, arg3, arg4` | `29927` `DerivedCategory/4` | `4101` `DerivedCategory/4` | [operand DAG](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] `arg10` | `29962` `curriedTensor D/3` | `4910` `curriedTensor D/3` | [operand DAG](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] `arg11` | `30237` `Functor.obj/6` | `4939` `Functor.obj/6` | [operand DAG](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] `arg11.arg5` | `30236` `curriedTensor K/3`, canonical `arg2=30235` | `4938` `curriedTensor K/3`, shortcut `arg2=4651` | [operand DAG](sdtr38/data/adapter-first-pair-nodes.tsv) |

**[KERNEL-DEFEQ]** The differing heads are present at entry `E 7787`, before any reduction in root 2181. Root 2180/call 7/event 2932 had already compared the concrete K instance applications alone; its operands have no source `curriedTensor K`. The canonical application is fixed in the compiled [specialized bridge Type/value](sdtr38/data/r38-bridge-decl-type.raw.zst); the shortcut application is fixed in the compiled [adapter Type/value](sdtr38/data/r38-adapter-decl-type.raw.zst). The adapter [value](sdtr38/data/r38-adapter-decl-value.raw.zst) consumes the bridge. This is the first confirmed parent declaration edge supplying the two sides, not a Kernel instance-synthesis event.

**[DELTA, BETA, PROJECTION, KERNEL-DEFEQ]** Subsequent reductions expose deeper paired representations. Every before/after node below resolves to a complete Expr in the [node DAG](sdtr38/data/adapter-first-pair-nodes.tsv); all parent IDs, `T` inferred-type events, `M` mode, `H` reducibility-hint, `C` delta checks, and outcomes are in the [event DAG](sdtr38/data/adapter-first-pair-events.tsv).

| Events / call | Operation and complete before/after node IDs | Paired checkpoint |
|---|---|---|
| [DELTA, BETA] 7797-7802 / root 2181 call 1 | Left `30296 -> 31299 -> 31662`; right `30352 -> 31683 -> 32046` | `IsLeftDerivedFunctor₂/21` unfolds and beta-reduces to `IsLeftDerivedFunctor/12` on both sides. [Nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] 9291 / child call 97, parent 1 | `31390` / `31774`, both `Functor.obj/6` | Source tensors remain paired at `arg5.arg5`. [Nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [DELTA, BETA, PROJECTION] 9302-9317 / call 97 | Left `31390 -> 39477 -> 39479 -> 40705`; right `31774 -> 39485 -> 39487 -> 40754`; projection `39478 -> 40366` | Event 9319/child 98 compares two `Functor.mk/8` values. [Events](sdtr38/data/adapter-first-pair-events.tsv), [nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [DELTA, BETA, PROJECTION] 9355-9459 / call 105, then 9471-9482 / call 106 | Each individual before/after pair is recorded without omission in the linked `I` events; the final paired inputs are `43693` and `43883` | Event 9488/child call 108, parent 106. [Events](sdtr38/data/adapter-first-pair-events.tsv), [nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |

**[KERNEL-DEFEQ]** The narrowest cross-source DefEq operand pair by Expr-node size is event 9488, root 2181/call 108: left node `43693`, right node `43883`, both `Functor.obj/6`. Their six argument IDs are respectively `(29920,29936,29920,29936,42546,40898)` and `(29920,29936,29920,29936,43792,40903)`. `arg4` is another `Functor.obj/6`, and `arg4.arg4` is `C1` versus `S1`. This is the smallest actual paired enclosing expression found by the [complete candidate scan](sdtr38/data/adapter-scan.json); the [lossless DAG](sdtr38/data/adapter-first-pair-nodes.tsv) defines every listed node. No DefEq entry directly compares two bare `curriedTensor K` applications (`exact_source_pairs = 0`).

**[KERNEL-DEFEQ, RECONSTRUCTED]** The recorded parent-call chain from the first paired entry to that narrowest pair is `1 -> 97 -> 98 -> 104 -> 105 -> 106 -> 108`, all within root 2181. The actual first paired path encloses the source tensor in `Functor.obj/6` and `IsLeftDerivedFunctor₂/21`; the `F_C` `Functor.comp/8` belongs to the separately reconstructed generic-field proposition and is not assigned an occurrence ID in this paired operand. [Parent IDs](sdtr38/data/adapter-first-pair-events.tsv), [actual paths](sdtr38/data/adapter-paths.txt), [generic-field proposition](sdtr38/data/r38-field-inferred-proposition.raw.zst).

**[KERNEL-DEFEQ, UNKNOWN]** Root 2181/call 1 succeeds at event `X 1224693`. The first source-paired operands already differ, so no beta, delta, projection, zeta, or recursor operation creates the head divergence. The recorded later beta/delta/projection operations only expose structures supplied by compiled expressions. The trace does not identify an earlier compile-time typeclass-search choice, which lies outside this round's Kernel scope. [First entry and operations](sdtr38/data/adapter-first-pair-events.tsv), [full check archive hashes](sdtr38/STREAM-SHA256.tsv).

## Stage C compared pairs

| Evidence | Pair | Role | Lossless capture |
|---|---|---|---|
| [KERNEL-DEFEQ] | Adapter root 2180/call 7 | Earlier K-only comparison | [complete operands](sdtr38/data/adapter-root2180-full.txt) |
| [KERNEL-DEFEQ] | Adapter root 2181/call 1 | First canonical/shortcut source pair | [complete operands](sdtr38/data/adapter-first-pair-full.txt), [nodes](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] | Adapter root 2181/call 108 | Narrowest paired `Functor.obj/6` context | [nodes](sdtr38/data/adapter-first-pair-nodes.tsv), [event](sdtr38/data/adapter-first-pair-events.tsv) |
| [REPLAY] | R34 `STM:stm-k` | Separate historical equality probe; not this original check | [left](sdtr34/data/stm-k-left.raw.gz), [right](sdtr34/data/stm-k-right.raw.gz) |
