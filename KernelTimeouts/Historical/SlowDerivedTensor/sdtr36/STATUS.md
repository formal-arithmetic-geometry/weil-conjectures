# Round 36 status

**[P36]** Pinned environment: Lean v4.35.0, Weil `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; Direct source SHA256 `941730067661777abf9b433a8f657a0964c4dc8c45d5a6a985653378f2113d09`. Both shortcut instances remain. Only `IsLeftDerivedFunctor₂` was restored to `abbrev`. The import-cone build and Direct compilation succeeded. [Source](data/Direct.lean), [patch](data/r36-abbrev.patch), [build log](data/cone-build.out).

**[K36]** Original root 540: `Kernel.check` 1-3 ms, plain Type DefEq 62.502 s, counted Type DefEq 73.473 s and 8,090,168 calls; path trace 87.400 s, full DAG trace 239.358 s. Path trace assigns 19.300 s to `map` and 43.764 s to `map_comp`. [Counter](data/root-counter.out), [path](data/root-path.err), [DAG](DAG-MANIFEST.md).

**[L36,O36]** Final classification is K1 at actual cost-bearing entries: shortcut/shortcut, distinct supporting arguments/universes. Exhaustive original-root lineage has no paired canonical/shortcut compared operand and no `D'` source composition. [Inventory](../EXPERIMENTS-SDT-R36B.md), [lineage](DAG-MANIFEST.md).

**[NA36,G36]** Source alignment, restoration, field-specific controls, and target-only controls were not run because Stage E's original-K2 precondition failed. The source-instance causal intervention from earlier STM roots is not re-established for this Direct root. [Decision](../EXPERIMENTS-SDT-R36E.md), [frontier](FRONTIER.tsv).

**[X36]** An initial audit imported a stale Direct artifact before the pinned cone rebuild. It was discarded and is not in the published captures. The corrected Direct artifact and all results above were produced after the rebuild. [Probe](data/r36-direct-audit.lean), [corrected log](data/r36-direct-audit.out).

**[P36]** Full DAG is archived as <=4.8 MB split parts; reduced report-linked captures total about 2 MB. No commit or push was made. [Archive checksums](CAPTURE-SHA256.tsv), [reduced checksums](REDUCED-SHA256.tsv).
