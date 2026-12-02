# Round 38 E: lineage boundary disposition

**[KERNEL-DEFEQ]** Stage E's negative-result branch is not needed: the canonical and shortcut source applications meet in the original adapter declaration check at root 2181/call 1/event 7787, with corresponding path `arg11.arg5`. The complete [operands](sdtr38/data/adapter-first-pair-full.txt), [node DAG](sdtr38/data/adapter-first-pair-nodes.tsv), and [event entry](sdtr38/data/adapter-first-pair-events.tsv) close the previously unresolved boundary.

**[KERNEL-CHECK, COMPILED]** The last separate compiled branches are the canonical [specialized bridge Type/value](sdtr38/data/r38-bridge-decl-type.raw.zst) and the shortcut [adapter Type/value](sdtr38/data/r38-adapter-decl-type.raw.zst). The adapter [value](sdtr38/data/r38-adapter-decl-value.raw.zst) consumes the bridge; while the adapter value is Kernel-checked, root 2180 compares K instances alone and root 2181 first pairs their source tensors. The declaration-check [graph](sdtr38/DECLARATION-CHECK-GRAPH.md) and [paired-expression graph](sdtr38/PAIRED-LINEAGE-GRAPH.md) record these edges.

**[KERNEL-DEFEQ]** The adapter's subsequent root 2182 and the Direct consumer's root 556 compare shortcut/shortcut source applications. The complete Direct check has zero canonical/shortcut DefEq operand entries across 8,091,397 entries, while the adapter root 2181 has 153 cross-source entries and no bare-tensor entry. These are bounded observations of the rebuilt chain, not a claim about every project declaration. [Adapter scan](sdtr38/data/adapter-scan.json), [root 2182 operands](sdtr38/data/adapter-root2182-full.txt), [Direct scan](sdtr38/data/direct-scan.json), [Direct root 556 nodes](sdtr38/data/direct-control-nodes.tsv).

**[REPLAY, UNKNOWN]** The R34 `STM:stm-k` pair remains a separate equality-probe result; it is not needed to establish the original adapter comparison. The compiled expressions show where the two heads were supplied, but the earlier elaboration-time instance-selection events are outside this Kernel-only round. [Historical STM left](sdtr34/data/stm-k-left.raw.gz), [right](sdtr34/data/stm-k-right.raw.gz), [bridge Type](sdtr38/data/r38-bridge-decl-type.raw.zst), [adapter Type](sdtr38/data/r38-adapter-decl-type.raw.zst).

## Stage E compared pairs

| Evidence | Pair | Boundary conclusion | Lossless capture |
|---|---|---|---|
| [KERNEL-DEFEQ] | Adapter root 2181/call 1 | Original source pair found; no next uninspected boundary is required for the central question | [full operands](sdtr38/data/adapter-first-pair-full.txt), [DAG](sdtr38/data/adapter-first-pair-nodes.tsv) |
| [KERNEL-DEFEQ] | Direct root 556/call 1 | Later shortcut/shortcut control | [nodes](sdtr38/data/direct-control-nodes.tsv), [events](sdtr38/data/direct-control-events.tsv) |
| [REPLAY] | R34 `STM:stm-k` | Historical pair excluded from the original-check lineage | [left](sdtr34/data/stm-k-left.raw.gz), [right](sdtr34/data/stm-k-right.raw.gz) |
