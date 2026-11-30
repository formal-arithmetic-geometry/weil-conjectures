# Iterative asymmetry investigation: live status

Last completed investigative round: 18. Round 19 is a resource checkpoint. Stop state: incomplete under the disk rule; no further build or trace while `df -h /` reports 90%.

## Pinned baseline

[Direct raw inspection] Current master `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`, Lean v4.35.0, sorry-free class provider, isolated `abbrev IsLeftDerivedFunctor₂` overlay. Exact direct consumer source is `probe17.lean`, SHA-256 `43499f10fe1434b51dfb7f50cf1ec7489d3be489f1ec79c004874a369a832d4d`; the declaration is the Round 16 Control C statement/proof with only the namespace changed. The declaration prefix is byte-for-byte identical to `Direct.lean`, SHA-256 `941730067661777abf9b433a8f657a0964c4dc8c45d5a6a985653378f2113d09`, which compiled to `Direct.olean`. Stored type SHA-256 `790bab137d8e6e90dfed81b1cdbfeb721837833dc027dfc52d94a2674e1b04a2`, inferred type `04c685c9a7453da797c782476d79b23147f3502a03dc2ccca97ba670778fb758`, proof value `31f61400aaaeea4a9e53f19d14b89a8cc10cc1fcd6387dd9847b6dda6e886041`. Round 18 repeated the same raw Expr hashes. The ten binder domains are structurally equal. `Kernel.check` succeeds; explicit Kernel DefEq is `true` in 61,643 ms. The exact raw Expr captures are `round17-{stored,inferred,value}.raw.gz`.

## Questions

- A: [Direct raw inspection] Established at the initial direct boundary as structurally unequal outer `IsLeftDerivedFunctor₂/21` applications. In the matched K shortcut/8 pair, argument 3 is the first non-universe unequal top-level argument: stored `Sheaf.instHasColimitsOfSize/7`, checked `DerivedCategory.instHasColimitsOfSize_weilConjectures/4`. The pair was inserted before explicit DefEq. [Unknown] Exact source/compiled selection that supplied each argument and direct Kernel exposure of this edge.
- K1: [Direct raw inspection] Established at initial matched `curriedTensor K` argument 2 and `μNatTrans` argument 2: both carry shortcut/8, with stored universes `[u + 1, max (u + 1) u']` and inferred `[u + 1, max (max u' (u + 1)) u]`. The two raw shortcut applications differ in argument 3 as above; all other seven actual arguments are structurally equal. Within each side the tensor and μ K arguments are structurally identical. Instantiated formal binder types differ syntactically through universe levels. [Unknown] Transfer into a later projected source tensor.
- K2: [Direct raw inspection] No canonical/shortcut pair at the two matched raw K roles; both are shortcut. [Unknown] Complete pre-uncurrying direct-root outcome. The complete prior head scan does not cover nested operand roles.

[Independent diagnostic replay] STM-current reproduces canonical-left/shortcut-right under both declaration forms, in a distinct diagnostic root. [Unknown] Correspondence to Direct is unverified; no STM event number bounds Direct.

## Frontier and next experiment

The smallest unresolved edge is the raw shortcut argument-3 origin and its transfer into the direct root's first `_aux_1` pair. After disk use is below the threshold, run `probe19.lean` using the compiled `Direct.olean` and observational binary: first identify its root ID with counters, then capture full direct call-48 projection operands, call-49 auxiliary arguments and the first matched K role by semantic path. Follow the nested source-tensor instance through that edge, and audit the compiled/source selection for each colimits support. Required inputs: `Direct.lean`, `Direct.olean`, `probe19.lean`, `round18.out`, Round 16 `control-c-prefix.jsonl`, and the existing observer.

[Resource blocker] Disk reached a reported 90% before the focused replay. The three round-17 raw captures were compressed and verified before duplicate originals were removed. Older duplicate scratch expressions were likewise compressed and verified; an unused bootstrap build was removed. `df -h /` still reported 90% after cleanup. No round-19 observer invocation was started. One investigation Lean process ran at a time, each under the 3,600 s cap. No commit or push.
