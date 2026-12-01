# Round 34 status

**[S]** Pinned source: `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3` in an isolated worktree, Lean v4.35.0 observational build. Direct source SHA-256: `941730067661777abf9b433a8f657a0964c4dc8c45d5a6a985653378f2113d09`. Both shortcut monoidal instances were kept.

**[R,M]** A: direct consumer compiled; fresh `Meta.inferType` and `Kernel.check` agree structurally and differ from stored expected Type. Ten binder domains and all 21 result arguments were captured. The actual source elaboration trace has two outer `IsLeftDerivedFunctor₂` comparisons and nested DefEq calls.

**[M,V,N]** B: the first relevant Meta path projects MC-D through `tensorObj` into `DerivedCategory.instMonoidalCategory._aux_1` and a DefEq delta call. The compiled auxiliary value is `DerivedMonoidal.tensorObjAux`. No compared D'/MC-D' or generic field head was observed. The imported proof-value chain separately reaches the generic field.

**[V,T,D]** C: a compiled value replay instantiated the generic field with canonical K and extracted its `Functor.comp` source. An aligned local-context check against the two STM references returned structural false/false and Kernel DefEq true/true. STM right uses shortcut K. This is a compiled proof-value correspondence; actual original type-checking demand of that field remains unproved.

**[K,G]** Fresh Kernel replay: `Kernel.check` 3 ms; explicit DefEq true in 87,444 ms. Root hashes match the round 33 indexed run with 8,090,168 calls. The fresh replay emitted no anatomy counter; the earlier indexed root remains the call-count evidence.

**[R,M,K,T]** Published four reports, provenance/frontier ledgers, 226 checksum-verified captures, and a 10,204-row compared-pair appendix. All report and appendix links resolve; each file is under 5 MB. No commit or push.

**[S]** The worktree was removed after `readlink -f` confirmed its location. Disk displayed 90% briefly during a separate build, then returned to 89% after removal. No more Lean/Lake runs were started after that threshold.
