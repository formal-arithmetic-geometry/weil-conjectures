# DCC MonoidalCategory divergence provenance to `Quot.lift`

## Scope and capture

Pinned DCC source `9ba4d01f55cd` and pinned imports were used. A fresh consumer `.olean` reproduced root 1843 (left/right expression hashes `1400702302`/`2936456747`, 718,647,936 heartbeat units, 43,909,377 calls). The new provenance observer stopped at the selected six-argument `Quot.lift`; it did not enter the lift body, quotient morphism bodies, or `map_comp` internals. The independent unchanged replay reached the same event and produced a byte-identical argument stream, SHA-256 `afff24ff448da21b32909e2e2fb44f27bd8375224b9157fcf7661dae8deb4221`.

`mdpv/dcc-monoidal-divergence-provenance.jsonl` indexes side-specific source tokens, complete saved comparison expressions and Types, dynamic parent stacks, selected reductions, token paths, inferred Types, and origin-edge status. The compressed `mdpv-archive/` captures hold the full saved comparison expressions, six lift arguments, and the reduction stream; `mdpv/CAPTURE-SHA256.tsv` supplies the checksums. The compact JSONL points to available full expression blocks by capture basename, byte count, and SHA-256. Of 852 indexed reduction records, 779 high-multiplicity records omit their huge full before/after renderings but retain hashes, token paths, and edge status. Those omissions fail the plan's complete-expression criterion for the affected reductions; no omitted record is counted as a complete-expression origin proof.

## Source, projection, and map

The first selected proof-family mismatch is comparison 589988, within the nested map subtree: left `HistoricalR2.realInlineCone._proof_1`, right `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall`. The next family is comparison 607907: left `_proof_3`, right `instIsGrothendieckAbelianModuleCat`; event 613256 repeats that provider mismatch. Side-specific value and dependent Type subpaths and local-context digests are in the JSONL source-token rows. The first Monoidal structure exposure is a confirmed `MonoidalCategoryStruct` projection at reduction 44.23, selecting field 0 from a constructor argument. The nested `Functor.mk` map field is constructor application argument 5 at comparison 589656. The proof-family mismatches are descendants of that map-field comparison; the map-field value and dependent Type already contain the exact proof/provider subexpressions.

The selected dynamic route is `tensorLeft` 35 -> outer `Functor.mk` 36 -> `tensorObj` 44 -> nested `Functor.mk` 197548 -> map field 589656 -> `Functor.map` 1766346 -> `NatTrans.app` 1766459 -> `NatTrans.proj` 1766460 -> lift 1766461. The app receiver is the captured side-specific `Functor.map` term. The projection major is a serialized `Functor.map` expression; no separately compared `NatTrans.mk` field is inferred. `mdpv/dcc-monoidal-divergence-route-ledger.tsv` gives every selected parent, constructor field, and observed reduction kind.

The observer records structure projection as selected constructor field -> result; constructor-field identity is checked at the `Functor.mk` map argument. It records beta, zeta, iota, delta, and proof-irrelevance events with binder-aware token paths. No proof-irrelevance closure event was emitted in this selected window, so no proof value is labelled discharged by that rule. In DCC the same proof constant appears at many paths. A delta edge with multiple matching occurrences is `ambiguous`, even when the name and expression hash match. Confirmed field-selection edges establish local projection provenance, but the index does not supply a unique uninterrupted origin chain from either mismatch event to every later lift argument. Static occurrence and dynamic ancestry below therefore remain separate from a claim of direct value or Type carriage.

## Six actual lift arguments

| Argument | Exact saved proof-family occurrence | Evidence class relative to mismatch source |
| ---: | --- | --- |
| 0 source `Quiver.Hom` | `_proof_1` and right-side providers in Type-valued argument; inferred Type is the common sort | Type-valued static occurrence |
| 1 `HomRel.CompClosure` | `_proof_1` and right-side providers in expression and dependent Type | Static value/Type occurrence |
| 2 target Tensor `Quiver.Hom` | `_proof_1`, `_proof_3`, and right-side providers in Type-valued argument; inferred Type is the common sort | Type-valued static occurrence |
| 3 lifting `Functor.map` lambda | Both left proofs and right providers in expression and inferred Type | Static value/Type occurrence |
| 4 respect proof | Both families in supplied proof and proposition Type | Static value/Type occurrence |
| 5 supplied quotient morphism | `_proof_1` and providers in implicit expression parameters and dependent Type; `_proof_3` absent on left | Static occurrence; no computational-use claim |

These are the six operands of lift 1766461, not an arbitrary earlier syntactic lift. Per-side full argument and Type SHA-256, earliest captured argument event, and channel classification are in `mdpv/dcc-six-argument-provenance.tsv`. The source proof-family names occur exactly in later expressions, but no entry is promoted from static occurrence to a source-origin claim solely by name or ancestry.

## Whisker reverse slice and controls

The reverse slice begins at those six operands, passes through the lifting `Functor.map` lambda and nested constructor map field, then checks all observed `whiskerLeft` and `whiskerRight` result events. The prior complete call ledger contains 58 left and 47 right whisker events; 50/105 lie below the shared map-field comparison, but none is on the selected app/proj/lift descendant chain. Local whisker results can contain `_proof_1`, `_proof_3`, or their right providers. `mdpv/dcc-whisker-reverse-slice.tsv` records each event's result-token set, map-field ancestry, lift argument targets, local origins, and classification.

The separate route-focused replay records 112 whisker-marked reductions in `mdpv/dcc-whisker-route-reductions.tsv` and reproduces the baseline lift-argument bytes. It finds `whiskerRight` in the selected map/app comparison, with one value token before and none after each delta at 1766346.17, 1766346.41, 1766459.3, and 1766459.4. No whisker name occurs in any of the complete six lift operands or their Types. These are confirmed **local unfoldings and disappearance of the printed whisker constant**, but no origin edge links a particular whisker result event to a lift argument. The result events are classified `map-sibling`; the map-local unfolding cannot be promoted to a direct or erased result carrier without that missing cross-event edge.

| Control | Type-preserving status | Result |
| --- | --- | --- |
| Independent unchanged baseline | yes | Same route through 1766461 and byte-identical six-argument stream |
| Divergence-aligned proof replacement | no validated local replacement | Prior `_proof_1`/`_proof_3` replacements had non-equal proposition Types or changed dependent provider domains; no necessity inference |
| `abstractNestedProofs` disabled | no type-preserving local harness | not run |
| Whisker intervention | no type-preserving local wrapper | not run |

`mdpv/dcc-replay-controls.tsv` gives the exact replay hashes and control status. An untyped or broader replacement cannot establish route influence or necessity.

## Five distinct claims

| Claim | Verdict | Evidence class |
| --- | --- | --- |
| 1. Tensor `map` reaches selected `Quot.lift` | Confirmed | Dynamic map/app/proj/lift ancestry, exact receiver, independent byte-identical replay |
| 2. A Monoidal divergence reaches Tensor `map` | Confirmed at the nested map field | Both first proof-family mismatch comparisons are within map field 589656, whose saved value and Type contain the exact side-specific tokens; constructor-field boundary observed |
| 3. The divergence reaches an actual lift argument or its Type | Exact tokens occur in arguments 0-5 as specified above; strict source-origin carriage remains unresolved | Static occurrence plus dynamic common map ancestry, with ambiguous intervening delta origins |
| 4. A whisker contributes to that route | `whiskerRight` reduction is confirmed inside the selected map/app comparisons; contribution from a particular whisker result into the lift remains unresolved | Dynamic local unfolding and disappearance; no result-to-argument edge or necessity claim |
| 5. The divergence is necessary for dominant cost | Unresolved | No valid type-preserving selected-lift intervention |

**Carrier class:** `unresolved` for strict first-divergence-to-lift origin. The map-field mismatch and actual lift occurrences are established at their respective boundaries, but a repeated constant is not an uninterrupted origin path. Claim 5 is not inferred from ancestry. The cross-lane summary is `../SlowDerivedTensor/EXPERIMENTS-DCC-SDT-MONOIDAL-DIVERGENCE-PROVENANCE-SUMMARY.md`.
