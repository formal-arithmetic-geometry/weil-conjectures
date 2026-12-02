# Round 38 paired-expression lineage

**[COMPILED, KERNEL-DEFEQ]** The arrows show the two compiled inputs and the actual adapter check that receives them; source occurrence IDs and all Exprs are in the [first-pair DAG](data/adapter-first-pair-nodes.tsv).

```mermaid
flowchart LR
  Bridge["Bridge Type/value: canonical K"] --> KOnly["Adapter value check: root 2180 K-only pair"]
  Adapter["Adapter Type/value: shortcut K"] --> KOnly
  KOnly --> First["Root 2181/call 1: IsLeftDerivedFunctor2/21 pair"]
  First --> Child["Root 2181/call 108: Functor.obj/6 pair"]
  First --> Final["Adapter root 2182: shortcut/shortcut Type pair"]
  Final --> Direct["Direct root 556: shortcut/shortcut Type pair"]
```

**[KERNEL-DEFEQ]** At root 2181/call 1, `C1=30236` and `S1=4938` occupy `arg11.arg5`; their instance arguments are `30235` canonical and `4651` shortcut. At call 108 the same occurrences occupy `arg4.arg4` inside paired `Functor.obj/6` operands `43693` and `43883`. [Events](data/adapter-first-pair-events.tsv), [paths](data/adapter-paths.txt).

**[KERNEL-CHECK, UNKNOWN]** The adapter check contains no D' or MC-D' node, and the graph makes no claim about an earlier elaborator selection event. [D' scan](data/adapter-dprime.json), [compiled bridge](data/r38-bridge-decl-type.raw.zst), [compiled adapter](data/r38-adapter-decl-type.raw.zst).
