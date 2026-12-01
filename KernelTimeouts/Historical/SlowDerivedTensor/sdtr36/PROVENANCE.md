# Round 36 provenance

Evidence labels: **[P36]** pinned source/build, **[O36]** compiled Expr inspection, **[K36]** original Kernel event, **[L36]** exhaustive original-root scan, **[H35]** checksum-matched historical slice, **[G36]** gap, **[NA36]** conditional control not run.

**[P36]** The Direct consumer is the unchanged `Round17.directTensorControl` source, compiled against a private import-cone build at Weil revision `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with Lean v4.35.0. The only source alteration in that private cone is the recorded `IsLeftDerivedFunctor₂` `def` to `abbrev` restoration. [Direct](data/Direct.lean), [patch](data/r36-abbrev.patch), [build](data/cone-build.out).

**[O36,K36]** The stored Type is the direct consumer's compiled Type. The inferred Type is returned by `Kernel.check` on its original proof value. Root 540 is an explicit `Kernel.isDefEq` on those exact Types. Meta WHNF was used only to export readable field captures; root 540 independently reaches the same `Functor.mk` at calls 1245/1246. The raw captures preserve the full `Lean.Expr.repr`, universes, and support arguments. [Root probe](data/r36-kernel-root.lean), [field probe](data/r36-field-open.lean), [DAG](DAG-MANIFEST.md).

**[K36,L36]** The full DAG event and node streams record original-root parentage, before/after nodes, operation, side, and reducibility context. The lineage stream was scanned exhaustively, rather than sampling pairs. The exact fresh raw stream SHA256 values match round 35's original root, so existing readable historical call slices can index the fresh archive without reclassifying historical timing as fresh timing. [Archive manifest](DAG-MANIFEST.md), [checksums](CAPTURE-SHA256.tsv).

**[G36]** The historical search-order trace is unavailable; local instance selection is reconstructed from source and compiled declaration Exprs. No canonical/shortcut pair is present in original-root compared operands, so a K2 origin event and a K2 alignment effect are not claimed. [Provider probe](data/r36-provider-audit.lean), [provider log](data/provider-audit.out), [lineage](DAG-MANIFEST.md).

**[P36]** Full split traces remain outside the repository archive; only the report-linked raw expressions, logs, probe sources, and checksums are published. No committed file contains a host address or machine path. [Reduced checksums](REDUCED-SHA256.tsv).
