# SDT MonoidalCategory divergence provenance to `Quot.lift`

## Scope and capture

Pinned SDT source `bdab171985a` and pinned imports were used for both consumers. Fresh consumer `.olean` files reproduced M0 root 557 (left/right expression hashes `707426742`/`65806873`, 83,725,493 heartbeat units, 6,239,533 calls) and full Tensor root 3085 (`2307677411`/`2784945067`, 192,955,121 heartbeat units, 14,378,863 calls). New, separate Lean processes captured reductions from the selected MonoidalCategory region through the cost-bearing six-argument `Quot.lift` boundary. The observer did not enter `Quot.lift`, quotient morphism bodies, or `map_comp` internals.

The source-token schema, parent stacks, complete saved comparison expressions and Types, and indexed reduction origins are in `mdpv/sdt-m0-monoidal-divergence-provenance.jsonl` and `mdpv/sdt-tensor-monoidal-divergence-provenance.jsonl`. A JSONL expression reference gives its compressed capture basename, byte count, and SHA-256. Full expressions and six arguments are in `mdpv-archive/`; `mdpv/CAPTURE-SHA256.tsv` verifies the archive. The index retains selected transition and boundary reductions. A reduction with many repeated marked subterms may have an `EXPRESSION_OMITTED` raw record; its before/after hashes, paths, Types where available, and origin status remain indexed. Such a record is not used as a complete-expression origin proof.

## Source and selected routes

| Lane | Initial selected mismatch | Selected map-to-lift ancestry | Origin result |
| --- | --- | --- | --- |
| M0 | Object-field comparison 69: left `instIsRightCancelAddOfAddRightReflectLE`, right `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures._proof_2`; both infer `IsRightCancelAdd Int Int.instAdd` | `Functor.uncurry.obj` 40, `Functor.mk` 41, map field 56065, `Functor.map` 224336, `NatTrans.app` 224449, `NatTrans.proj` 224450, lift 224451 | `_proof_2` is absent in the raw map field, raw `Functor.map`, and app-entry comparison. A selected `MonoidalCategoryStruct` projection at reduction 224336.7 exposes it inside the map comparison; the projected field-to-result edge is confirmed. Event 69 is a sibling, and no origin edge connects its token to this later projection. |
| Full Tensor | Monoidal projection comparison 48 and object comparison 93; the `tensorObj` marker at 48 is shared by both sides and is not itself a divergent proof token | `Functor.uncurry.obj` 93, `Functor.mk` 94, map field 56093, `Functor.map` 224474, `NatTrans.app` 224590, `NatTrans.proj` 224591, lift 224592 | No `_proof_2` token appears in the selected map, app, projection, lift, or any of the six saved arguments or their inferred Types. |

Both M0 source proofs have matching binder-aware value paths (`root/fn/fn/fn/fn/fn/arg/arg/fn/arg`) and Type paths (`root/arg/fn/arg`) at event 69. A focused fresh comparison captured the left provider and matched the baseline event's operand hashes. The full Tensor token at event 48 labels the two entire sides and explicitly marks the common `tensorObj` occurrence as non-divergent. Neither a shared name nor a common constructor parent is counted as a source-origin edge. `mdpv/m0-monoidal-divergence-route-ledger.tsv` and `mdpv/tensor-monoidal-divergence-route-ledger.tsv` provide the complete selected parent chain and reduction counts.

The local origin observer records structure-field selection, constructor argument index, binder-aware beta and zeta source paths, iota-selected constructor argument, delta constant application and unfolded result, and proof-irrelevance closure. No proof-irrelevance closure event was emitted in either selected window, so neither proof value is labelled discharged by that rule. Its delta edges with multiple identical proof occurrences are explicitly `ambiguous`; they do not prove ancestry from event 69. The M0 projection at 224336.7 is a confirmed **local field-to-result** edge, not a cross-event event-69-to-map edge. The subsequent `NatTrans.proj` unfolds `Functor.map` and `Quot.liftOn` before lift 224451. The selected map term is the `NatTrans.app` receiver; the `NatTrans.proj` major is the recorded `Functor.map` expression, not an independently compared `NatTrans.mk` field.

## Six actual lift arguments

| Argument | M0 right `_proof_2` observation | Full Tensor `_proof_2` |
| ---: | --- | --- |
| 0 source `Quiver.Hom` | In the Type-valued argument expression; inferred Type is the common sort | absent |
| 1 `HomRel.CompClosure` | In the relation expression and dependent inferred Type | absent |
| 2 target Tensor `Quiver.Hom` | In the Type-valued argument expression; inferred Type is the common sort | absent |
| 3 lifting `Functor.map` lambda | In the value expression and inferred Type | absent |
| 4 respect proof | In the proof expression and proposition Type | absent |
| 5 supplied quotient morphism | absent in expression and Type | absent |

These are exact saved subexpression occurrences, indexed with per-side expression and Type SHA-256 in `mdpv/m0-six-argument-provenance.tsv` and `mdpv/tensor-six-argument-provenance.tsv`. They are **static occurrence** relative to the event-69 source token until an origin path from event 69 is supplied. The first new marked projection on the selected map comparison is 224336.7; the actual six arguments are captured at lift 224451. A marker in arguments 0 or 2 represents a Type-valued argument, not a computational proof payload.

## Whisker reverse slice and controls

The reverse slice starts at the six actual lift arguments and follows `Functor.map` through its constructor map field. The prior full call ledger observed M0 28 `whiskerLeft` and 32 `whiskerRight` events, and full Tensor 33 left and 32 right. M0 has 45/60 and Tensor 50/65 whisker events beneath the shared map-field comparison; none lies on the selected app/proj/lift descendant chain. M0 local whisker results contain `_proof_2` tokens, while no Tensor whisker result contains `_proof_2`. The per-event result-token set, map-field ancestry flag, local origins, and lift targets are in `mdpv/m0-whisker-reverse-slice.tsv` and `mdpv/tensor-whisker-reverse-slice.tsv`. No result-to-lift origin edge is established; the observed classification is `map-sibling`. This does not prove that changing a whisker implementation would leave the route unchanged.

| Control | M0 | Full Tensor |
| --- | --- | --- |
| Unchanged fresh replay | Same selected route and byte-identical six-argument stream; SHA-256 `1795137865a6a35ad32f30f6fa80ca59b338b76457c51c70f5a246e0a6513831` | Same route and byte-identical stream; SHA-256 `887ec73891748cd2fdf4dbb12750d1cf22430761b5b0d0d3a2bfd0f98ba515a9` |
| Proof alignment | Prior 24 type-preserving proof-only swaps at a different homGroup site; no selected-lift counterfactual | No validated selected-lift proof alignment |
| `abstractNestedProofs` disabled | No type-preserving local harness | Same |
| Whisker intervention | No type-preserving local wrapper | Same |

The exact replay records are in `mdpv/m0-replay-controls.tsv` and `mdpv/tensor-replay-controls.tsv`. The older homGroup alignment does not establish selected-lift route influence or necessity.

## Five distinct claims

| Claim | M0 verdict and evidence class | Full Tensor verdict and evidence class |
| --- | --- | --- |
| 1. Tensor `map` reaches the selected lift | Confirmed by dynamic ancestry and byte-identical replay | Confirmed by dynamic ancestry and byte-identical replay |
| 2. The initial Monoidal divergence reaches the map | Unresolved from event 69; a later map-local structure projection confirms re-exposure of `_proof_2`, but has no event-69 origin edge | No `_proof_2` carriage in the selected map; the common `tensorObj` marker is not a divergent source |
| 3. The divergence reaches an actual lift argument or Type | Exact right `_proof_2` occurrence in arguments 0-4, but event-69 provenance remains static-only/unresolved | No `_proof_2` occurrence in any argument or Type |
| 4. A whisker contributes to the route | No demonstrated edge; observed events are map siblings | No demonstrated edge; observed events are map siblings |
| 5. Divergence is necessary for dominant cost | Unresolved: no valid selected-lift intervention | Unresolved: no valid selected-lift intervention |

**Carrier class:** M0 `unresolved`; full Tensor `sibling-only` for the divergent `_proof_2` branch. The local M0 structure projection is a confirmed exposure of a matching proof, but event 69 cannot be promoted to a direct or Type carrier by repeated-name ancestry. Claim 5 is not inferred from claims 1-4. The cross-lane account is `EXPERIMENTS-DCC-SDT-MONOIDAL-DIVERGENCE-PROVENANCE-SUMMARY.md`.
