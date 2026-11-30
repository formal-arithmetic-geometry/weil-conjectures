# Slow derived tensor: iterative asymmetry investigation, incomplete

## Stop reason

[Resource blocker] After rounds 17 and 18, `df -h /` reported 90%. Lossless compressed raw captures were validated and duplicate scratch removed; cleanup of an unused bootstrap build did not restore a reported value below 90%. The round-19 focused observer replay was therefore not started under the investigation's disk rule. No claim of a complete direct-root K2 negative result follows from this stop.

## Direct baseline and Stage I

[Direct raw inspection] The pinned, sorry-free current-master direct consumer has ten structurally equal binder domains. Its stored and Kernel-inferred result types are structurally unequal `IsLeftDerivedFunctor₂/21` applications. The proof passes `Kernel.check`; explicit inferred-versus-stored Kernel DefEq returns `true` in 61,643 ms. Exact source and expression fingerprints are in `STATUS.md`, with lossless raw Expr captures in `round17-{stored,inferred,value}.raw.gz`.

[Direct raw inspection] The first verified non-universe difference in the matched raw K-instance spine is shortcut argument 3, its `HasColimitsOfSize.{0,0}` support: stored `CategoryTheory.Sheaf.instHasColimitsOfSize/7`, checked `DerivedCategory.instHasColimitsOfSize_weilConjectures/4`. Arguments 0-2 and 4-7 are structurally equal. The outer applications and K instances also differ in universe syntax; the instantiated shortcut binder-domain types differ accordingly. The support difference is already present in the elaborated stored and inferred expressions, before explicit DefEq. [Source audit] A local colimits instance precedes the specialized `isLeftDerivedFunctor₂CurriedTensor` declaration and is a candidate origin for the checked proof. [Unknown] Its exact source search/compiled substitution, the earliest relevant difference elsewhere in the outer application, and the direct Kernel operation exposing this specific support remain unverified. Stage I is therefore partial.

[Actual Kernel event, prior direct control] The earlier Direct root 1085 call 48 projected paired `tensorObj` operands to `_aux_1`; call 49 compared their applications; call 52 had `DerivedCategory.hasDerivedMonoidalCategory` on both sides. The full argument and projection-substitution chain needed to map raw argument 3 into that path was not captured. This direct control confirms that the wrapped root's `_proof_9` head mismatch is unnecessary for the slow conversion; it does not settle the later K lineage.

## Stage II

[Direct raw inspection] The earliest verified direct K1 witness is at the initial, matched `curriedTensor K` argument 2. Both sides have shortcut/8, with stored levels `[u + 1, max (u + 1) u']` and checked levels `[u + 1, max (max u' (u + 1)) u]`; argument 3 differs as above. The `μNatTrans` argument-2 K expression is structurally identical to the tensor K expression within each side. Thus the K1 witness is already in the raw curried source tensor, but its transfer through later projected source-functor expressions is [Unknown]. Independent Kernel DefEq of the isolated K arguments was not run.

[Independent diagnostic replay] STM-current has a canonical-left/shortcut-right K2 pair in extracted source bifunctors under both `abbrev` and regular `def`; its focused uncurried comparison costs 50.7 s and 6,200,398 calls under `abbrev`. [Unknown] The STM diagnostic pair has no verified parent/expression correspondence to the direct consumer. At the direct raw boundary the matched K heads are shortcut/shortcut. The prior complete direct head log excludes a direct `curriedTensor K` comparison head under its head-only predicate, while nested operands and substitution windows remain uninspected. Direct K2 is unresolved, not excluded.

## Rounds and resume frontier

- Round 17 [Direct raw inspection]: exact direct baseline, raw K1 universe witness, complete ten-binder and outer-head inventory, compressed Expr captures, successful DefEq.
- Round 18 [Direct raw inspection]: all eight matched shortcut arguments and instantiated formal binder-domain heads; first non-universe difference at colimits argument 3; tensor/μ K identity within each side.
- Round 19 [Compiled source audit; resource blocker]: byte-identical direct declaration prefix compiled into `Direct.olean`; prepared `probe19.lean`; observer replay blocked by the 90% disk check.

[Unknown] The smallest next edge is raw shortcut argument 3 through the direct root's `tensorObj -> _aux_1` projection and onward to any instantiated generic-field K argument or nested `curriedTensor K` source factor. First verify disk margin, then run `probe19.lean` with counters to identify its run-local root and a targeted full-operand capture. Audit exact source selection and compiled substitutions; do not use STM event numbers as Direct bounds. `STATUS.md`, `FRONTIER.tsv`, and `PROVENANCE.md` contain the current search state.
