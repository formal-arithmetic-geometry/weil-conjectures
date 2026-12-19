# DCC: whisker-factor divergence to the selected `Quot.lift`

## Scope and replay

Pinned source `9ba4d01f55cd` and pinned imports were used. A fresh consumer `.olean` reproduced root 1843 with expression hashes `1400702302/2936456747`. An independent unchanged replay reached the cost-bearing six-argument `Quot.lift` at call 1766461; its argument stream was byte-identical to the previous round (SHA-256 `afff24ff448da21b32909e2e2fb44f27bd8375224b9157fcf7661dae8deb4221`). Capture stops at the applied lift, without entering its body, quotient morphism bodies, or `map_comp` internals.

The new factor window begins at the nested `Functor.mk.map` field 589656 and the pre-reduction `CategoryStruct.comp` comparison 589679. The complete left/right composition, each operand, each inferred Type, side-specific hashes, and binder-aware marker paths are in `wfdq/dcc-factor-boundary-ledger.tsv`. The full expressions are in the checksummed compressed captures named there.

| Semantic factor | Boundary operand | Left/right kernel hashes | Shape |
|---|---:|---|---|
| `factor.right = (F.map f1).app X2` | 5 | `3653115026/344979719` | `NatTrans.app` of the curried Tensor map, `whiskerRight`-shaped |
| `factor.left = (F.obj Y1).map f2` | 6 | `3843023359/3051878691` | `Functor.map` of the object functor, `whiskerLeft`-shaped |

The selected `NatTrans.app` at 1766345 has the exact operand-5 hash pair. Its dynamic parent chain continues through `Functor.map` 1766346, `NatTrans.app` 1766459, `NatTrans.proj` 1766460, and lift 1766461. This identifies the selected lift's **structural factor as `factor.right`** (claim 2). It does not by itself map a proof occurrence through the reductions.

## Source tokens and origins

The first proof-family mismatches are 589988 (`DCC.proof1.left` `_proof_1` versus `DCC.proof1.right` `hasSheafify_of_essentiallySmall`) and 607907 (`DCC.proof3.left` `_proof_3` versus `DCC.proof3.right` `instIsGrothendieckAbelianModuleCat`). Their source comparison expressions, inferred Types, initial binder-aware paths, and context digests are in `wfdq/dcc-whisker-factor-divergence-provenance.jsonl`; full source records are in the new archive.

Single-marker passes show every one of the four provider names in **both** boundary factor values and dependent Types on its comparison side. This is a static boundary occurrence, not a unique source-to-factor origin: the source mismatches are descendants of the shared composition, while many repeated proof occurrences make delta edges ambiguous. The complete early factor capture has 39/39 origin events, 41 confirmed local projection edges, 170 ambiguous edges, and no proof-irrelevance closure. None of those events records a within-event `_proof_1` disappearance. No claim that a named whisker carries a particular source proof follows from a matching declaration name.

The later selected window has 90/90 fully rendered origin events, 84 confirmed local edges, 536 ambiguous edges, and no proof-irrelevance closure. Its first local `_proof_1` marker loss is beta 1766346.27: value and Type occurrences both go from eight to zero. That event has no origin edge, and the name occurs again at the lift; it is not a demonstrated discharge of the initial source proof. Across the selected captures, all 208 origin records and all 24 phase reductions have complete expression blocks and no Type capture error. This selective count replaces the previous broad index's 779 unrendered reductions; it does not assert that all 852 broad-index events lie in the selected factor window. The phase and origin rows in the JSONL distinguish complete major/result expressions, value and Type token paths, confirmed local field edges, ambiguous delta edges, and the dynamic lift route.

## Six lift operands

`wfdq/dcc-token-to-factor-to-lift.tsv` has all six left/right expressions and inferred-Type digests. The structural route is `factor.right`; the table keeps earliest source/Type attribution separate from that route.

| Argument | Role | Exact marker occurrence at lift | Factor attribution |
|---:|---|---|---|
| 0 | source `Quiver.Hom` | `_proof_1` and right providers in a Type-valued expression | independent source/Type within the right-factor route; static-only source origin |
| 1 | relation | `_proof_1` and right providers in value and Type | right-factor structural context; static-only source origin |
| 2 | target Tensor `Quiver.Hom` | `_proof_1`, `_proof_3`, and right providers in a Type-valued expression | independent source/Type within the right-factor route; static-only source origin |
| 3 | lifting lambda | `_proof_1`, `_proof_3`, and right providers in value and Type | right-factor structural context; static-only source origin |
| 4 | respect proof | `_proof_1`, `_proof_3`, and right providers in value and Type | right-factor structural context; static-only source origin |
| 5 | quotient morphism | `_proof_1` and right providers in value and Type; left `_proof_3` absent | right-factor structural context; static-only source origin |

For arguments 0 and 2 the expression itself denotes a Type; a printed proof name there is not a runtime proof payload. A name in an operand or its inferred Type is not promoted to claim 4 without a source-specific origin chain.

## Whiskers, disappearance, and controls

`wfdq/dcc-whisker-event-classification.tsv` retains each named whisker event, its result-token set, map-field ancestry, parent stack, and lift targets. Named `whiskerLeft` and `whiskerRight` result events that share only the map field are `sibling-only`. Delta reductions on the selected route that remove a printed whisker name are `local-unfolding-only`; they demonstrate unfolding into bifunctor map/app form, not a result-to-lift edge. No direct or erased carrier is inferred from the name disappearing.

`wfdq/dcc-first-disappearance.tsv` separates the value and Type channels for all four source tokens. The proof names are retained in both channels at the factor boundary. The first recorded local `_proof_1` loss is beta 1766346.27 in both channels; no source-to-event edge establishes its relation to mismatch 589988. For the other three tokens, no within-event loss is established in their marked boundary passes. No proof-irrelevance closure was captured; a proof with proposition Types not yet definitionally aligned cannot be declared discharged by proof irrelevance. Local disappearance without a confirmed source edge remains unresolved, not early elimination.

`wfdq/dcc-independent-replay-and-controls.tsv` records the passing fresh root and byte-identical unchanged lift replay. Earlier proof replacements did not preserve the exact proposition Types or dependent provider domains, so they are explicitly excluded as non-type-preserving controls. No validated local wrapper was available for an `abstractNestedProofs` or whisker intervention.

**Conclusion:** claim 2 is structurally confirmed for `factor.right`. Claims 3 and 4 remain **unresolved** for the four source tokens: boundary and lift occurrences are exact, but an unambiguous source-to-factor-to-operand origin chain is not established. Claim 5, necessity for the dominant cost, is **not inferred**.

The compact event index, factor-boundary ledger, token-to-factor-to-lift table, whisker classification, first-disappearance table, independent replay/control table, conclusion classification, and archive checksum manifest are in `wfdq/`. The cross-lane account is `../SlowDerivedTensor/EXPERIMENTS-DCC-SDT-WHISKER-FACTOR-DIVERGENCE-TO-QUOT-LIFT.md`.
