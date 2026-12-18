# DCC: proof divergence carriage to the first `Quot.lift`

## Scope and replay

This is the DCC lane at source `9ba4d01f55cd`, with pinned mathlib `0df444a360`. It stops at the first fully applied, six-argument `Quot.lift` comparison. No `Quot.lift` body, `map_comp` internals, or quotient body was inspected. A fresh consumer `.olean` reproduced root 1843 (`1400702302` versus `2936456747`, result true; 43,909,377 comparison calls and 718,647,936 heartbeat units). Independent unchanged processes gave byte-identical first-lift argument streams (SHA-256 `afff24ff448da21b32909e2e2fb44f27bd8375224b9157fcf7661dae8deb4221`).

The published `dcar/dcc-divergence-to-quot-lift-events.jsonl` is an indexed event ledger with expression and Type hashes, marker identities, parent stacks, and archive filenames. The full selected expressions, inferred Types, contexts, comparisons, reductions, and six arguments are in the corresponding compressed `dcar-archive/dcc-baseline-1-*` captures and full events JSONL. The compact ledger cannot substitute for the archived full terms. `dcar/CAPTURE-SHA256.tsv` identifies and checks all captures.

## Initial divergence and route

The first recorded DCC proof-family mismatch is Sheaf beta comparison 589988: left `HistoricalR2.realInlineCone._proof_1`, right `CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall`, at `root/fn/fn/arg/arg/arg/fn/fn/fn/fn/fn/fn`. Their complete expressions and inferred proposition Types are archived; the Types are not definitionally equal. The second family is `_proof_3` versus `instIsGrothendieckAbelianModuleCat`, first seen at functor comparison 607907 and again at ModuleCat comparison 613256. The raw `_proof_1` and `_proof_3` subexpressions have stable SHA-256 prefixes `7e952e6644b81c0a` and `2517860c874b20b7`. Their respective right-side provider subexpressions have prefixes `4a497681a2cecef7` and `70484bd32e6e166d`. The complete initial pairs and Types are archived as `initial-dcc-proof1-exprs.txt.zst` and `initial-dcc-proof3-exprs.txt.zst`.

The dynamic selected route matches the expected suffix: `tensorLeft` 35 -> outer `Functor.mk` 36 -> `tensorObj` 44 -> nested `Functor.mk` 197548 -> its `map` field 589656 (field argument 5 in the constructor application) -> `Functor.map` 1766346 -> `NatTrans.app` 1766459 -> `NatTrans.proj` 1766460 -> `Quot.lift` 1766461. The exposed boundary is the `tensorLeft`/`curriedTensor.obj` construction, not the SDT `uncurry.obj` boundary. The first proof comparison 589988 is within the selected map subtree, and both left proof subexpressions and corresponding right providers occur in complete ancestor expressions from 35 through the selected map and lift. The left `_proof_1` persists in the inferred Types from 35; both left markers persist in the map-field Type. These are exact subexpression matches, not merely name searches. `dcar/dcc-route-ledger.tsv` and `dcar/dcc-route-provenance.tsv` give parent IDs, field indices, and per-event channel markers.

The observer retained complete before/after terms for selected high-level reductions and the immediate lazy projection steps. It did not record a complete argument-to-result origin map for every intervening beta, zeta, and iota reduction. Consequently the early proof comparison's relation to each later occurrence is established by selected dynamic ancestry plus exact subexpressions, with that lower-level origin gap explicitly open. Route influence from proof irrelevance is not isolated by a valid counterfactual.

## Exact natural transformation and projection

At `NatTrans.app` 1766459, `alpha` is the complete `CategoryTheory.Functor.map` term supplied as application argument 6. Left and right `alpha` differ: expression hashes `565469266` and `3243099840`, full-expression SHA-256 prefixes `f6254608afeb` and `1ad5c0c74bde`. Its source `F`, target `G`, object `X` (argument 7), and inferred `F.obj X ⟶ G.obj X` Type are captured per side in `dcar/dcc-nattrans-identity.tsv` and full event records. The left and right `X` hashes are `769322690` and `2447202346`. Both `alpha` values and inferred Types contain the exact left proof-family/right provider subexpressions. The parent is `Functor.map` 1766346.

At 1766460, the kernel compares `Lean.Expr.proj CategoryTheory.NatTrans 0` on the recorded major, dynamically below that application. The major is a distinct serialized `Functor.map` expression, so the observation is a projection wrapper reached through `alpha.app X`; it is not evidence of a separately compared `NatTrans.mk` field. Lazy major reduction step 0 reaches `Quot.liftOn`, step 1 reaches the first six-argument `Quot.lift` pair (hashes `3888815401`/`376737893`), and step 2 closes. Complete major and result terms are in `dcc-baseline-4-nattrans-projections.txt.zst`; the small step ledger is `dcar/dcc-nattrans-projection-steps.txt`.

## Six actual lift arguments

The following positions are kernel application positions; expressions and inferred Types for both sides are indexed by `dcar/dcc-first-lift-arguments.tsv` and preserved in full in `dcc-baseline-1-lift-arguments.txt.zst`. A marker inside a Type-valued argument is Type carriage, even though it is syntactically in that argument's expression.

| Position | Role | Observed divergence channel |
| ---: | --- | --- |
| 0 | source chain-complex `Quiver.Hom` | Type-valued argument contains left `_proof_1` versus right providers; its inferred Type is the common universe sort. |
| 1 | `HomRel.CompClosure` relation | Left `_proof_1`/right providers occur in relation expression and its dependent inferred Type. |
| 2 | target tensor-derived `Quiver.Hom` | Type-valued argument contains left `_proof_1` and `_proof_3` versus right providers; its inferred Type is the common sort. |
| 3 | lifting lambda applying tensor `Functor.map` | Both left proofs/right providers occur in the value-side lambda construction and its inferred Type. |
| 4 | respect-of-equivalence proof | Both left proofs/right providers occur in the supplied proof expression and its proposition Type. |
| 5 | supplied `Prod.fst` quotient morphism | `_proof_1`/right providers occur in implicit expression parameters and its inferred Type; `_proof_3` is absent on the left. The visible operation is `Prod.fst`, so this does not prove that the computational projection depends on the proof. |

The earliest selected ancestor with `_proof_1` in both expression and Type is 35. `_proof_3` occurs in the expression there and in the selected map-field Type at 589656. The corresponding first lift argument is introduced at 1766461; these are earliest captured event bounds, not a claim that every intervening reduction origin was recovered.

## Whiskers and controls

All 58 observed `whiskerLeft` and 47 `whiskerRight` events classify as `map-sibling` in `dcar/dcc-whisker-classification.tsv`. None is on the selected map/app/proj/lift parent stack, and no whisker result-to-argument origin edge was captured. A shared constructor is not direct whisker dependence. A separate type-preserving whisker wrapper was unavailable, so no whisker intervention was run.

| Control | Type-preserving | Result and limit |
| --- | --- | --- |
| Fresh baseline replay | yes | First-lift argument streams byte-identical across independent processes; same route and first-lift call. |
| Divergence-aligned proof replacement | no validated local control | `_proof_1` and `_proof_3` replacements have non-equal proposition Types; prior broad replacement changed dependent provider domains. Those trials cannot establish necessity or route influence. |
| `abstractNestedProofs` disabled | unavailable | The pinned source invokes abstraction unconditionally for non-theorem predefinitions; no supported type-preserving harness setting was found. |
| Whisker intervention | unavailable | No validated type-preserving local wrapper exists. |

**Conclusion:** The map branch carries exact DCC proof-family subexpressions and dependent Types into actual first-lift arguments. No direct whisker branch is observed. The selected route is reproducible, but the plan's strict complete reduction-origin criterion is not fully met; a necessity claim and proof-irrelevance route effect remain unresolved. The cross-lane comparison is `../SlowDerivedTensor/EXPERIMENTS-DCC-SDT-DIVERGENCE-CARRIAGE-COMPARISON.md`.
