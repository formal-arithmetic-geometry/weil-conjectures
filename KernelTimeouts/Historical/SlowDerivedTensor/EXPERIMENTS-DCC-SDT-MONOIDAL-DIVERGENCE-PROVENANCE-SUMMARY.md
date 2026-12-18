# DCC and SDT: MonoidalCategory divergence provenance comparison

The DCC and SDT lane reports are `../DerivedCompletionCone/EXPERIMENTS-DCC-MONOIDAL-DIVERGENCE-PROVENANCE.md` and `EXPERIMENTS-SDT-MONOIDAL-DIVERGENCE-PROVENANCE.md`. Both use pinned source and imports, fresh consumer `.olean` root verification, bounded token-level reduction observers, and an independent unchanged replay at the selected cost-bearing six-argument `Quot.lift`. No inference concerns the body of `Quot.lift`, quotient morphism bodies, or `map_comp` internals. Complete terms and origins are in the compressed `mdpv-archive/` captures, verified by each case's `mdpv/CAPTURE-SHA256.tsv`; compact JSONL and tables stay in the case `mdpv/` folders.

| Question | DCC | SDT M0 | SDT full Tensor |
| --- | --- | --- | --- |
| Fresh root and selected lift | Root 1843; lift 1766461 | Root 557; lift 224451 | Root 3085; lift 224592 |
| First selected Monoidal mismatch | `_proof_1`/Sheaf provider at 589988; `_proof_3`/ModuleCat provider at 607907, within nested map field | `IsRightCancelAdd` proof/`_proof_2` at object-field 69, with exact matched value and Type subpaths | Monoidal projection 48 and object comparison 93; `tensorObj` marker is common to both sides, `_proof_2` is absent on the selected suffix |
| Map field | `tensorLeft` 35 -> `Functor.mk` 36 -> `tensorObj` 44 -> nested `Functor.mk.map` 589656 | `Functor.uncurry.obj` 40 -> `Functor.mk.map` 56065 | `Functor.uncurry.obj` 93 -> `Functor.mk.map` 56093 |
| Exact lift suffix | `Functor.map` 1766346 -> `NatTrans.app` 1766459 -> `.proj` 1766460 -> lift 1766461 | 224336 -> 224449 -> 224450 -> 224451 | 224474 -> 224590 -> 224591 -> 224592 |
| Value/Type at six arguments | Proof-family occurrences in Type-valued 0/2 and dependent 1/3/4/5; no unique uninterrupted source-origin path to every argument | Right `_proof_2` occurs in Type-valued 0/2 and dependent 1/3/4, absent from 5; event-69 origin to later map projection unresolved | `_proof_2` absent from all six expressions and inferred Types |
| Whisker reverse slice | Four `whiskerRight` local delta steps remove the printed token in selected map/app comparisons; no specific result-to-lift argument edge | Local whisker results may contain `_proof_2`; observed events are map siblings without a result-to-lift edge | No `_proof_2` in whisker local results or selected lift; observed events are map siblings |
| Independent baseline | Exact route and byte-identical lift argument stream | Same | Same |
| Valid selected-lift intervention | None | None; earlier type-preserving cold proof alignment was at another site | None |
| Carrier class | `unresolved` for strict mismatch-to-lift origin | `unresolved` for event 69 to later lift | `sibling-only` for divergent `_proof_2` branch |

## Claims kept separate

| Claim | DCC | SDT M0 | SDT full Tensor |
| --- | --- | --- | --- |
| 1. Tensor `map` reaches the selected lift | Confirmed: dynamic ancestry and replay | Confirmed: dynamic ancestry and replay | Confirmed: dynamic ancestry and replay |
| 2. A Monoidal divergence reaches Tensor `map` | Confirmed at nested map field: both proof mismatches are inside it | Unresolved from event 69: a later selected Monoidal projection exposes a matching proof, without event-69 origin | No divergent `_proof_2` token in selected map; shared `tensorObj` is not divergence evidence |
| 3. The divergence reaches an actual lift argument or Type | Exact proof/provider occurrences; strict source-origin carriage unresolved where delta edges are ambiguous | Exact `_proof_2` occurrence in arguments 0-4; event-69 provenance remains static-only/unresolved | No `_proof_2` occurrence in any argument or Type |
| 4. A whisker contributes to the selected route | `whiskerRight` unfolding and local value-token disappearance confirmed; specific result-to-lift contribution unresolved | Whisker events are map siblings; no result-to-lift edge | Whisker events are map siblings; no result-to-lift edge |
| 5. Divergence is necessary for dominant cost | Unresolved: no valid type-preserving intervention | Unresolved: prior alignment does not target this lift | Unresolved: no valid intervention |

The M0 later structure-field projection gives a confirmed **local** field-to-result origin; it does not connect the earlier sibling comparison 69 to the selected map field. The DCC map-field mismatch and later lift occurrence are stronger static and dynamic evidence, but repeated proof constants inside delta expansions leave some source mappings ambiguous. The DCC bounded archive omits complete before/after renderings for 779 of 852 indexed high-multiplicity reductions, so it does not meet the plan's complete-expression acceptance condition for those events. A shared declaration name, shared constructor parent, or occurrence of `whiskerLeft`/`whiskerRight` before the lift is not by itself a carriage proof. In particular, Claim 5 is not inferred from the ancestry or occurrence evidence in Claims 1-4.

Operational note: an initial dependency build wrote generated package caches in a pre-existing checkout and briefly exceeded the three-process cap. It was stopped without source edits; subsequent builds used an isolated package copy. The temporary pinned worktrees were removed after their consumer sources were archived.
