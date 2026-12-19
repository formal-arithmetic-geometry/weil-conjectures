# SDT: whisker-factor divergence to the selected `Quot.lift`

## Replay and factor boundary

Pinned source `bdab171985a` and pinned imports were used for both consumers. Fresh `.olean` files reproduced M0 root 557 (`707426742/65806873`) and full Tensor root 3085 (`2307677411/2784945067`). Independent unchanged replays reached the cost-bearing fully applied lifts 224451 and 224592. Their six-argument streams matched the previous round byte for byte, SHA-256 respectively `1795137865a6a35ad32f30f6fa80ca59b338b76457c51c70f5a246e0a6513831` and `887ec73891748cd2fdf4dbb12750d1cf22430761b5b0d0d3a2bfd0f98ba515a9`. Neither replay entered the lift body, quotient morphism bodies, or `map_comp` internals.

Complete pre-reduction composition operands, inferred Types, binder-aware paths, side-specific hashes, and checksummed capture names are in `wfdq/{m0,tensor}-factor-boundary-ledger.tsv`.

| Lane | `factor.right = (F.map f1).app X2` | `factor.left = (F.obj Y1).map f2` | Selected right-factor app |
|---|---|---|---|
| M0 | arg 5, `NatTrans.app`, hashes `671397566/2410510874` | arg 6, `Functor.map`, `486416127/3556425628` | 224335 |
| Full Tensor | arg 5, `NatTrans.app`, `683827250/1995406981` | arg 6, `Functor.map`, `2245898454/941472349` | 224473 |

In each lane the selected app has the exact left/right hash pair of boundary argument 5. The dynamic route continues through M0 `Functor.map` 224336, `NatTrans.app` 224449, `NatTrans.proj` 224450, and lift 224451; full Tensor follows 224474, 224590, 224591, and 224592. This confirms **claim 2: the selected lift is structurally on the `factor.right`, or `whiskerRight`-shaped, route**. The `factor.left` operand is separately preserved at the boundary; its named whisker events do not acquire lift ancestry merely by sharing the map field.

## M0 source interval

At source comparison 69 the left provider is `instIsRightCancelAddOfAddRightReflectLE`; the right provider is `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures._proof_2`. Both have proposition Type `IsRightCancelAdd Int Int.instAdd`. Source paths, inferred Types, and context digest are in `wfdq/sdt-m0-whisker-factor-divergence-provenance.jsonl` and its archived source record.

At composition 56066, the **left provider occurs statically in both factor values and dependent Types**, while the right `_proof_2` occurs in neither factor or Type. Event 69 lies in the object-field subtree and has no recorded origin edge into either map factor. The fresh right-marker capture has 71/71 complete origin records, 41 confirmed local edges, 182 ambiguous edges, and no proof-irrelevance closure; the companion left-marker boundary pass is indexed separately. The first new marked right `_proof_2` result appears at beta event 224336.8, after local field exposure at 224336.7. That local projection establishes field-to-result provenance only. It does not connect event 69 to the projection, so the gap is **lost-without-edge**, and the later occurrence is static-only relative to the initial divergence.

The post-composition comparison 56067 still contains the entire `CategoryStruct.comp` as a `DFunLike.coe` argument; it has not selected a proof source. Value and Type paths and complete before/after blocks are separate in the JSONL. A matching declaration or kernel hash without a confirmed origin edge is never treated as source carriage.

## Full Tensor control

The shared `tensorObj` marker at source event 48 is a structural marker on both sides, not the M0 divergent proof pair. Neither that named marker nor M0's `_proof_2` occurs in either full Tensor factor value or inferred Type at composition 56116. `_proof_2` is absent from the selected map/app/projection and all six fresh lift operands and inferred Types. The complete new local factor capture contains 9/9 origin records and both phase reductions at 56116. It records no proof-irrelevance closure or `_proof_2` token.

The broad new full Tensor rendering pass was stopped to respect the 10 GB scratch gate after its boundary and local reductions were saved. The preceding provenance round had 55 distinct full Tensor origin records with complete major/result expressions and no Type capture errors; its old JSONL listed each record twice. Those compressed records and its selected comparison capture were copied into this round's archive and indexed once with explicit prior-run labels. The fresh boundary contributes nine local origin records and two complete phase reductions. Later uninstrumented exposure calls remain represented by the route ledger, so no completeness claim is made for every kernel reduction in those intervals. The independent unchanged full Tensor lift replay supplies the fresh negative `_proof_2` observation. No direct token-carrier classification is made from a repeated name or hash.

## Six lift operands and whiskers

`wfdq/{m0,tensor}-token-to-factor-to-lift.tsv` gives all six operand and inferred-Type hashes, earliest structural factor, marker sets, and origin status. The structural route is `factor.right` in both consumers.

| Arg | Role | M0 `_proof_2` right source | Full Tensor `_proof_2` | Attribution |
|---:|---|---|---|---|
| 0 | source `Quiver.Hom` | in Type-valued argument expression | absent | independent source/Type within right-factor route |
| 1 | relation | in value and dependent Type | absent | right-factor structural context; static-only source origin |
| 2 | target Tensor `Quiver.Hom` | in Type-valued argument expression | absent | independent source/Type within right-factor route |
| 3 | lifting lambda | in value and dependent Type | absent | right-factor structural context; static-only source origin |
| 4 | respect proof | in value and dependent Type | absent | right-factor structural context; static-only source origin |
| 5 | quotient morphism | absent | absent | right-factor structural context; no `_proof_2` token |

The M0 left provider occurs in all six operand expressions, and in inferred Types for 1, 3, 4, and 5. Arguments 0 and 2 denote Types; these occurrences are not runtime proof payloads. The independent full Tensor lift has the shared left provider but no M0 right divergence token. The table's `static-only` status means exact occurrence without an event-69-to-operand origin edge, even for arguments inside the right-factor route.

`wfdq/{m0,tensor}-whisker-event-classification.tsv` lists the named left/right whisker result events, their token sets, parent stacks, map-field ancestry, and lift targets. The observed named result events are `sibling-only`: none has a recorded result-to-selected-lift edge. The curried map/app expression at `factor.right` is the mathematical `whiskerRight` component, but disappearance of a printed whisker name after unfolding is only local unfolding evidence.

`wfdq/{m0,tensor}-first-disappearance.tsv` distinguishes value from Type carriage. The M0 right source is absent at the factor boundary, then reappears in a local projected construction without a source edge. The left provider is visible in both boundary channels; its Type marker first drops from three occurrences to zero at delta 56066.10 while three value occurrences remain, and its value marker drops to zero at beta 56066.11. Those are local marker transitions, not an event-69 origin proof or a proof-irrelevance closure. Equality of the source proposition Types alone does not establish that a particular proof comparison closed. The full Tensor `tensorObj` name is absent by the factor boundary, but it is not a divergent proof token.

## Controls and conclusion

`wfdq/{m0,tensor}-independent-replay-and-controls.tsv` records the fresh roots and byte-identical lift replays. Earlier broad proof replacements failed to preserve exact field Types or dependent provider domains and are labelled non-type-preserving. No validated local wrapper permitted an `abstractNestedProofs` or whisker intervention with the original field Type.

**M0 classification: `unresolved`.** Claim 2 is confirmed for `factor.right`; claim 3 is unproved for the right source and static-only for the left boundary occurrence; claim 4 is exact right `_proof_2` occurrence in arguments 0-4, with event-69 origin unresolved. **Full Tensor classification: `sibling-only` for the M0-specific divergence.** It follows the same right-factor route with no `_proof_2` at its boundary or selected lift. Claim 5, necessity for dominant cost, is **not inferred**.

Each lane has a compact event JSONL, factor-boundary ledger, token-to-factor-to-lift table, whisker classification, first-disappearance table, independent replay/control table, conclusion classification, and archive checksum manifest in `wfdq/`. The cross-lane account is `EXPERIMENTS-DCC-SDT-WHISKER-FACTOR-DIVERGENCE-TO-QUOT-LIFT.md`.
