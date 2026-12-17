# DCC and exported Tensor: homGroup divergence trace

## Identity and evidence classes

This round used Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, DCC consumer `9ba4d01f55cd864882a84a5f566d52ef44c2d389`, and Tensor consumer `bdab171985a5e6c6e44fc3920386b89fc5627ca3`. Both imports were rebuilt to fresh consumer `.olean` files. The DCC check retained `backward.isDefEq.respectTransparency=false`, `maxSynthPendingDepth=3`, and `maxHeartbeats=800000`; Tensor retained the root-558 replay settings. All runs used at most two Lean processes, `LAKE_JOBS=2`, and `timeout 3600`, with a disk check before each heavy step. No Kernel decision was changed. The proof substitutions below are explicitly labeled interventions in independent fresh checkers.

Evidence classes are **[FRESH ROOT]** for the unchanged declaration/root, **[ORIGINAL SUBTREE]** for the observer's original comparison, **[COLD REPLAY]** for an independently created checker in the saved local context, **[INTERVENTION]** for an expression substitution checked before replay, **[PRIOR CAPTURE]** for a previously published original-root capture, **[INFERENCE]** for a structural link without a direct reduction event, and **[BOUNDARY]** for missing causal or attribution evidence. Inclusive ancestor costs are never added to descendants; disjoint subtree or exclusive frame costs are identified explicitly.

| Baseline | Fresh result | Calls / heartbeats | Operand hashes | Class |
| --- | --- | ---: | --- | --- |
| DCC declaration | complete | 721,865,781 HB; final DefEq 718,647,936 HB; 43,909,377 calls | 1400702302 / 2936456747 | [FRESH ROOT] |
| exported Tensor root 558 | `true` | 1,734,062 calls | 1235635793 / 1550037998 | [FRESH ROOT] |

## Selection and complete operands

The first-pass representatives were DCC Sheaf call `589988` and Tensor C1 β call `615479`. The stratified extension selected 14 DCC occurrences across the three category/instance families, all four map roots, and β/φ/h anchors; and 24 Tensor occurrences across C1/C2, β/φ/h, low/median/high costs, and distinct endpoint axes. The complete selected original left/right Exprs, inferred types, universe lists and local contexts are in `divg/dcc-selected-{M1,M2,M3,M4}.txt.zst`, `divg/dcc-types.txt.zst`, and `divg/tensor-selected-exprs.txt.zst`. Indices are `divg/dcc-sample.tsv` and `divg/tensor-sample.tsv`; these are full Expr captures, not hash-only records. The Tensor sample's 24 parent paths are in `divg/tensor-selected-ancestry.tsv`.

The full original inventories remain 4,240 DCC and 248 Tensor homGroup occurrences. DCC family counts are Sheaf 848, functor 848, and ModuleCat 2,544, with disjoint owned HB 433,498,448 / 245,631,680 / 155,184, respectively. Tensor has 124 C1 and 124 C2 occurrences; β/h/φ contribute 128/80/40. These are [PRIOR CAPTURE] full-population counts, not extrapolations from this sample. Every selected Tensor endpoint pair differs from the other selected raw pairs; C1 and C2 refer to the second and first bidegree axes. The new DCC ancestry census records every comparison frame inside the expensive map-region gate, starting at depth 12; the short root-to-gate prefix is available from prior root reports, but is not in this census stream.

## First divergence and carrier chain

**DCC Sheaf, β/φ/h.** [ORIGINAL SUBTREE; COLD REPLAY; PRIOR CAPTURE] The first raw structural difference at Sheaf homGroup call `589988` is at `root/fn/fn/arg/arg/arg/fn/fn/fn/fn/fn/fn`: left `HistoricalR2.realInlineCone._proof_1`, right `GrothendieckTopology.hasSheafify_of_essentiallySmall`. Fresh local probes at φ call `8430859` and h call `9998750` found the same pair, path, and unequal proof proposition types. The generated proof is introduced by value-side `abstractNestedProofs`; the separately elaborated declared Type retains the original proof. This first proof construction is carried through `sheafIsAbelian` and `HasDerivedCategory` arguments of the monoidal provider, then the `tensorLeft` functor map, `Quot.lift`, dependent `Functor.obj` endpoints, `Quiver.Hom`, and the Sheaf `Preadditive.homGroup` comparison. The complete provider provenance and proof argument types are also in the prior `dccfu/ARGUMENT-LEDGER.tsv` and `dccfu/stage-domains.txt`. The exact event-level reduction sequence from proof replacement to this descendant is a [BOUNDARY]; structural containment and ancestry alone do not establish a single causal bridge.

**DCC functor/ModuleCat.** [COLD REPLAY] Calls `607907` and `613256` first differ at left `realInlineCone._proof_3` versus right `instIsGrothendieckAbelianModuleCat`, inside the dependent functor/ModuleCat Hom endpoints. All 14 selected DCC local probes give eight Sheaf `_proof_1` first pairs and six `_proof_3` first pairs (three functor, three ModuleCat); every proof proposition type check fails while the whole operand type and direct category arguments check equal. These are two distinct first proof families even though the enclosing `Preadditive.homGroup` head is shared. Complete first subterms and inferred types for representative probes are retained in the archive; `divg/dcc-all-selected-probes.tsv` indexes all 14 first paths, cold costs, and type checks.

**Tensor.** [ORIGINAL SUBTREE; PRIOR CAPTURE] The first captured raw divergence under β call `69`, φ call `894930`, and h call `1174671` is left `instIsRightCancelAddOfAddRightReflectLE ...` versus right `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures._proof_2`, both with inferred type `IsRightCancelAdd Int Int.instAdd`. The pair is inside the K monoidal construction used by J/F/G, then generated `mapBifunctorHomologicalComplexObj._proof_1`-`_proof_4` fields, `Functor.obj` or `Functor.map` endpoints, the dependent Sheaf Hom, and `Preadditive.homGroup`. The complete raw provider pair/types and all 248 original ancestry paths are retained in the prior `sdthg/` capture; 24 selected full paths are reindexed here. This is a captured raw divergence within an ancestor, not a proof that it is the only divergence after the Kernel's reductions.

In required form: DCC root pair `1400702302/2936456747` → `_proof_1` (Sheaf) or `_proof_3` (functor/ModuleCat) → dependent sheaf/category provider and functor endpoint → `Quiver.Hom` → `Preadditive.homGroup`. Tensor root pair `1235635793/1550037998` → integer proof-provider pair → K monoidal instance and J/F/G endpoint → dependent Sheaf Hom → `Preadditive.homGroup`.

## Proof-unification controls

| Variant | Result | Scope and interpretation | Class |
| --- | --- | --- | --- |
| DCC original | 721,865,781 declaration HB; 718,647,936 final DefEq HB | Unchanged source and fresh consumer objects | [FRESH ROOT] |
| DCC all-family alignment, mask 31 | 3,217,874 declaration HB; one final DefEq HB; declared Type hash unchanged | Aligns five generated proof families; dependent provider domains/result Type change. Sufficient broad intervention, **not** a proof-only control. | [INTERVENTION] |
| DCC `_proof_12` alone, mask 16 | 721,866,430 declaration HB, 649 above baseline | Previously validated clean single-family alignment; did not remove costly map path. | [INTERVENTION] |
| DCC local `_proof_1` / `_proof_3` candidates, 14 selected | Sheaf β cold replay 801,956 HB; φ/h 801,905 each; functor 291,317; ModuleCat 894. No aligned replay. | All 14 first-subterm substitutions preserved the whole operand type and direct category arguments, but proof Types were not definitionally equal. The proposed proof-only controls were rejected before comparison. These cold costs are not original-root charges. | [COLD REPLAY; BOUNDARY] |
| Tensor integer proof replacement, 24 selected | All 24: original 93,521 HB / 6,900 calls; aligned 93,509 HB / 6,901 calls; both `true` | Exactly one matching proof subexpr replaced per left operand. Inferred proof and whole-operand Types are equal; direct category/instance arguments and local context are identical. Each run uses a separate fresh checker. | [INTERVENTION; COLD REPLAY] |

Tensor's aligned operand remains structurally unequal to the right operand. The proof replacement saves only 12 HB per cold replay and does not eliminate the homGroup comparison. The 24 rows, including type checks and both result/cost records, are in `divg/tensor-control-summary.tsv`. The original-root Tensor subtree is 92,839 HB and 6,867 calls in the six fine-split anchors; it is a different measurement class from the 93,521-HB independent cold replay and is not summed with it.

## Reduction and post-reduction work

The bridge is indexed by original-root parent frames and complete operand captures. Its measured and unresolved segments are:

| Bridge segment | DCC Sheaf representative | Tensor C1 β representative | Attribution limit |
| --- | --- | --- | --- |
| Before the proof becomes visible | Root 1843, then map-region gate call 589656 through selected Sheaf provider and map path to call 589988 | Root 558 through β call 69 and the map-bifunctor path to call 615479 | DCC parent edges are captured from depth 12 onward; root prefix is prior context. Rule counts and exclusive HB for this interval were not instrumented. |
| Divergence carrier | `_proof_1` versus `hasSheafify_of_essentiallySmall` | integer cancellation provider versus generated `_proof_2` | First raw subterms and their inferred types are captured; carrier-only reduction cost is unknown. |
| Dependent type exposure | Sheaf/category provider, `tensorLeft`, `Functor.obj`, `Quiver.Hom` | K monoidal instance, J/F/G, generated complex-map field, Sheaf Hom | The full dependent expressions are captured; no disjoint type-only HB partition exists. |
| Instance projections | Direct category/instance arguments are identical at selected local frames | 1,591 projection entries in each cold replay; 12,943 nested entries in the fine original subtree | Entry counts cover the enclosing comparison and cannot be attributed solely to the divergent proof. |
| Within `homGroup` | 801,044 inclusive HB at call 589988 in the original root; 801,956 in cold replay | 92,839 inclusive HB, 6,867 calls at original-root call 615479 | The two measurement classes and nested costs are not additive. |

Per-segment maximum depth and exclusive recursive-call counts are not available for the carrier/type intervals. The selected DCC gated parent path and exclusive comparison-frame HB are retained in `divg/dcc-selected-ancestry.tsv`; selected Tensor original parent paths are in `divg/tensor-selected-ancestry.tsv`. The original Tensor fine trace gives rule-family entry counts for the enclosing subtree in `divg/tensor-fine.err`. These are the precise capture boundaries for the requested rule-by-rule reduction bridge.

| Scope | Reduction | Post-reduction comparison | Depth/shape | Class |
| --- | ---: | ---: | --- | --- |
| DCC completed final root | 257,849.492 ms | 313,142.907 ms | 43,909,377 recursive calls; max depth 116 | [FRESH ROOT], observer-exclusive wall time |
| Tensor original representative `615479` | 72,031 HB; 16.009 ms `whnf_core` | 20,808 HB; 6,867 structural comparison calls | 7,856 lazy-delta steps; 11,781 unfold attempts; max chain 7 | [ORIGINAL SUBTREE], current fine run; nested operation timings are not added |
| Tensor 24 cold replays | original 20,878 WHNF calls, 11,858 delta calls, 10,467 beta, 1,591 projections | original 6,900 comparison calls | same across 24 selected | [COLD REPLAY], operation entries |
| Tensor 24 aligned replays | 20,879 WHNF calls, 11,858 delta calls, 10,465 beta, 1,591 projections | 6,901 comparison calls | no material shortening of the measured reduction path | [INTERVENTION; COLD REPLAY], operation entries |

The same-root original Tensor fine split charges 72,031 reduction HB and 20,808 structural HB. The aligned cold replay did not have operation-local heartbeat scopes; its 12-HB total difference cannot be assigned exactly to `ΔReduction` or `ΔComparison`. DCC's full-root reduction/comparison milliseconds do not partition a selected homGroup subtree. Proof/proposition and dependent-type time scopes overlap their parent category scopes, so no overlapping inclusive totals are added. The exact rule-by-rule bridge segments and exclusive HB at each reduction boundary remain [BOUNDARY] where the observer lacks such a scope.

## Signatures and contextual re-entry

| Dimension | DCC | exported Tensor | Interpretation |
| --- | --- | --- | --- |
| First captured divergent proof | `_proof_1` for eight selected Sheaf; `_proof_3` for six selected functor/ModuleCat | `IsRightCancelAdd Int` provider vs generated `_proof_2` | Different proof origins and inferred-type relation |
| Carrier | generated proof in dependent Sheaf/category provider; functor Hom endpoints | K monoidal proof inside J/F/G, generated complex Tensor fields, Hom endpoints | Both reach `homGroup`, but distinct upstream constructions |
| Direct category/instance contexts | three category/instance families, four map roots | shared direct category/additive-instance pair, two endpoint axes and β/φ/h locations | Contextual fanout differs |
| Exact pair re-entry | zero repeated exact homGroup Expr pairs among 4,240 | all 248 original raw pairs distinct | No exact-key recurrence is inferred from structural resemblance |
| Normalized family | 1,264 DCC alpha hash-pair proxies, 2,976 later proxy occurrences | C1/C2 offline FVar templates, 124 each | Proxies/templates are not exact cache hits |
| Proof alignment | broad DCC family alignment collapses final DefEq; clean `_proof_12` alone does not | type-preserving integer proof alignment saves 12 cold HB, leaves reduction shape | No matched causal signature |

Classification is **4: same homGroup family, different divergence source**. The first two plan categories, which alone support a shared divergence mechanism, are not established. Exact-context counts, per-map DCC occurrences and Tensor β/φ/h paths are indexed in the inventories. Do not interpret normalized shapes as exact Expr/type/local-context cache keys.

## Verdict and boundaries

The broad DCC proof alignment removes the full expensive final comparison, but it also changes dependent provider domains and therefore does not isolate one proof-only cause. The clean `_proof_12` control leaves the cost intact. The attempted local `_proof_1`/`_proof_3` controls are blocked by unequal proof Types. Tensor's type-preserving local integer-proof control leaves essentially the same reduction and comparison workload in all 24 selected subtrees. Thus the plan's seven conditions for a strong shared causal claim are **not met**. The present decision-rule verdict is **unresolved mixed/contextual mechanism**, with a demonstrated negative result for the tested Tensor proof mismatch and a DCC dependent-type control boundary. An abstract reproducer is not justified by these controls.

Direct first-subterm/type probes cover all 14 selected DCC occurrences; five also have complete first subterm and inferred-type captures. The Tensor proof-only intervention covers all 24 selected occurrences, while the original reduction-boundary proof-pair capture is from the β/φ/h anchors. The available observer records comparison ancestry and aggregate reduction operations, not every intermediate normalized expression. Accordingly, the strict first divergence *after each reduction boundary*, per-segment exclusive costs, and a DCC proof-only positive control remain unresolved.

The archive retains full selected Expr/type/context blocks, observer source, run logs and the compressed original-root census. `divg/CAPTURE-SHA256.tsv` records each archived and published file. Published files are each under 5 MB; no commit or push was made.
