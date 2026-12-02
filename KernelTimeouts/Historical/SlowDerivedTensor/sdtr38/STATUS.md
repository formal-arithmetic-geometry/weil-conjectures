# Round 38 status

**[COMPILED]** The pinned environment is Lean v4.35.0, Weil `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The direct consumer compiled with both shortcut monoidal instances present and only the recorded `IsLeftDerivedFunctor₂` abbrev restoration. [Sources](probes/Direct.lean), [patch](probes/abbrev-restoration.patch), [probe log](data/probe.out).

**[KERNEL-CHECK, KERNEL-DEFEQ]** Stages A-D are complete. The first original canonical/shortcut source pair occurs inside the adapter value check, root 2181/call 1/event 7787. Both heads are present at entry; the narrowest paired context is root 2181/call 108. The earlier seven declaration checks have no cross-source entry. [Stage B](../EXPERIMENTS-SDT-R38B.md), [Stage C](../EXPERIMENTS-SDT-R38C.md), [complete scan](data/adapter-scan.json).

**[KERNEL-CHECK]** The actual Direct check completed with 8,090,168 calls in its final root 556 and 8,091,397 DefEq entries across all 556 roots; no entry has a canonical/shortcut cross-head operand pair. The adapter's final root 2182 is shortcut/shortcut. [Direct scan](data/direct-scan.json), [root 556 operands](data/direct-control-nodes.tsv), [adapter final pair](data/adapter-root2182-full.txt).

**[KERNEL-CHECK]** D' and MC-D' are absent from the entire paired adapter check DAG; they occur in earlier, separate compiled declaration checks. [Adapter D' scan](data/adapter-dprime.json), [Stage D](../EXPERIMENTS-SDT-R38D.md).

**[COMPILED]** The full Direct and adapter node/event streams and the complete expression snapshots remain in the archive. Five reconstructed stream SHA256 values match their raw sources; every archive part is below 5 MB. The reduced report-linked files and probe sources are in this directory. No commit or push was made. [Archive manifest](CAPTURE-SHA256.tsv), [stream hashes](STREAM-SHA256.tsv), [reduced checksums](REDUCED-SHA256.tsv).
