# DCC `Functor.mk` `map` and `map_comp`: cost mechanism

## 1. Baseline identity and evidence

[DIRECT, MEASURED] This round checks the real-body inline-Type `HistoricalR2.realInlineCone` overlay in a fresh consumer worktree at revision `9ba4d01f55cd864882a84a5f566d52ef44c2d389`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The fresh import build succeeded. Options: `backward.isDefEq.respectTransparency=false`, `maxSynthPendingDepth=3`, internal maximum 800,000,000 Kernel heartbeats. The unchanged target completed at **721,865,781 Kernel heartbeats**; its final inferred-Type/declared-Type comparison used **718,647,936**. Root hashes are **1400702302/2936456747**, result true, **43,909,377 recursive DefEq calls**, maximum depth 116. [Root identity](dccca/root-identity.tsv) and [bounded source](dccca/RealKernel.lean) record the check. Kernel heartbeats, recursive calls, and observer-inclusive wall time are distinct measurements.

[DIRECT] A second observational capture preserved those root hashes, target heartbeats, recursive call count, and all four dominant child charges exactly. It recorded bounded event metadata and full selected Exprs under the two fields. Its event stream is retained in the full archive; [observer summary](dccca/summary.json), [cost partitions](dccca/cost-partitions.tsv), and [selected operand index](dccca/selected-operands-INDEX.tsv) are reduced outputs. Separate type-inference probes are **not** baseline cost measurements: inferring selected Expr types inside the checker perturbed later descendant hashes and added 12 heartbeats in the final three-type probe. The original completed root and the unchanged-cost observational run supply all cost and pair-identity claims below.

Evidence labels: **[DIRECT]** original-root or observational Kernel event; **[MEASURED]** same-root Kernel heartbeat/call interval; **[SOURCE]** pinned compiled/source definition; **[PROBE]** separate inference or terminal capture; **[CONTROL]** earlier validated type-preserving family alignment; **[INFERENCE]** conclusion from those records; **[UNKNOWN]** unobserved edge or causal share. The original root-to-`Functor.mk` path and the two repair routes are established in the [prior provenance report](EXPERIMENTS-DCC-PROOF-TYPES-AND-FUNCTOR-MK-PROVENANCE.md), [heartbeat report](EXPERIMENTS-DCC-HEARTBEAT-ATTRIBUTION.md), and [local comparison report](EXPERIMENTS-DCC-LOCAL-COMPARISON-BOUNDARY-AND-AUXLEMMA-REUSE.md).

## 2. Main result and six-layer mechanism

[DIRECT, SOURCE] **Producer:** value-only `abstractNestedProofs` makes the inferred derived `MonoidalCategory D` instance structurally different from the declared-side instance. The generated `_proof_1` and `_proof_3` terms enter provider arguments 2/4 and 5/6/8, respectively; their proposition Types are unchanged. **Construction:** that instance feeds `tensorLeft K`, then tensor-object projections and `DerivedMonoidal.bifunctor`, then `Functor.uncurry` of the curried derived tensor. **Exposure:** `tensorLeft` has an abbreviation hint; bilateral delta/projection reduction exposes the nested uncurried `Functor.mk` at call `197548` (715,427,451 HB). **Fan-out:** its data-valued `map` lambda and proof-valued `map_comp` lambda are disjoint direct fields. **Cost bearer:** their morphism expressions expand through derived localization, equivalence coercions, `Quot.lift`, and 98,398 distinct composition comparisons, including two massive proposition-Type children. **Reuse/termination:** the comparison succeeds through second WHNF, application, lazy delta, projection, proof irrelevance, and quick/cache exits; the exact composition roots are distinct and have no positive-cache root exit. Details and limits follow.

[DIRECT, MEASURED] `map` is **data**, so proof irrelevance cannot discharge the field. `map_comp` is a proof; the Kernel selects proof irrelevance for `Functor.uncurry._proof_3`, then compares its `Eq` proposition Type at call `14506896`. The expensive `CategoryStruct.comp` pairs are arguments 1 and 2 of that proposition comparison. Their proof bodies are not the cost bearer.

## 3. Readable instantiated obligations

[DIRECT, SOURCE, PROBE] Let `Sh := Sheaf J (ModuleCat R)`, `H_i := HomotopyCategory Sh`, `D_i := DerivedCategory Sh`, and `M_i := DerivedMonoidal (DerivedCategory.Qh) (HomotopyCategory.quasiIso Sh (ComplexShape.up Int))`, where `i = L` uses the captured inferred-side instances and `i = R` the declared-side instances. These abbreviations **retain each side's actual category, abelian, derived-category, and localization arguments**; they do not identify the side-specific Exprs structurally. Let `F_i` be the curried derived tensor bifunctor used by `Functor.uncurry`, and `U_i := (Functor.uncurry).obj F_i`. In the captured context, `X,Y,Z : H_i × H_i`, `f : X ⟶ Y`, and `g : Y ⟶ Z`. The nine outer locals through `Y`, followed by `X,Y,Z,f,g` for the proof, are indexed in the [binder map](dccpt/binder-index-map.tsv). The full side-specific Exprs and local types are in the [selected operand excerpts](dccca/selected-excerpts/INDEX.md) and the full archive. The [inferred type index](dccca/type-blocks/INDEX.tsv) links both complete Lean Expr types for each selected call; it is a separate probe.

[DIRECT, SOURCE] Call `589656`, the `map` lambda pair (hashes `2059007282/1474807884`), compares these two instantiated functions:

```lean
-- Left, with all implicit instances from M_L and H_L
fun {X Y : H_L × H_L} (f : X ⟶ Y) =>
  (F_L.map f.1).app X.2 ≫ (F_L.obj Y.1).map f.2
-- Right, with all implicit instances from M_R and H_R
fun {X Y : H_R × H_R} (f : X ⟶ Y) =>
  (F_R.map f.1).app X.2 ≫ (F_R.obj Y.1).map f.2
```

[PROBE, SOURCE] Their respective full dependent types are `∀ {X Y : H_L × H_L}, (X ⟶ Y) → (((F_L.obj X.1).obj X.2) ⟶ ((F_L.obj Y.1).obj Y.2))` and the same expression with every `L` replaced by `R`. The target Hom is in `M_L` or `M_R`, respectively. The separate type capture confirms distinct inferred type Expr hashes `1744047650/553385070` and preserves the full `forallE` expressions.

[DIRECT, SOURCE] In the `map_comp` proposition, call `15290999` (hashes `3725675531/1202461263`, `Eq` argument 1) compares the mapped composite, instantiated on both sides:

```lean
-- Left
CategoryStruct.comp (M_L) _
  ((F_L.map (f.1 ≫ g.1)).app X.2)
  ((F_L.obj Z.1).map (f.2 ≫ g.2))
-- Right
CategoryStruct.comp (M_R) _
  ((F_R.map (f.1 ≫ g.1)).app X.2)
  ((F_R.obj Z.1).map (f.2 ≫ g.2))
```

[DIRECT, SOURCE] Call `27835600` (hashes `450188818/368683228`, `Eq` argument 2) compares the composite of mapped arrows:

```lean
-- Left
CategoryStruct.comp (M_L) _
  ((F_L.map f.1).app X.2 ≫ (F_L.obj Y.1).map f.2)
  ((F_L.map g.1).app Y.2 ≫ (F_L.obj Z.1).map g.2)
-- Right
CategoryStruct.comp (M_R) _
  ((F_R.map f.1).app X.2 ≫ (F_R.obj Y.1).map f.2)
  ((F_R.map g.1).app Y.2 ≫ (F_R.obj Z.1).map g.2)
```

[PROBE, SOURCE] For each side `i`, both composition operands have inferred type `((F_i.obj X.1).obj X.2) ⟶ ((F_i.obj Z.1).obj Z.2)` in `M_i`. The actual captured type head is `Quiver.Hom` with the side-specific `DerivedMonoidal` category and `CategoryStruct.toQuiver` instance; the [type blocks](dccca/type-blocks/INDEX.tsv) retain every implicit argument. Both composition pairs have inferred type hashes `3988908476/2942411446` in that probe. Full original operands are much larger than these source-faithful presentations because `F_i`, `M_i`, and their category instances are expanded. The selected full Expr checksum and local-context count are in the operand index. The type probe changes later selected pair hashes, so these **types** are separate-probe evidence; the original hashes above come from the unchanged-cost run.

[DIRECT, PROBE] The [paired operand/type ledger](dccca/dominant-expression-pairs.tsv) puts these three readable left/right obligations, original hashes, inferred type schemas, and full-capture locators on single rows.

## 4. Non-overlapping same-root cost

[MEASURED] All rows below are **disjoint within their named parent**, and each residual closes that parent's interval. Rows for a child are included in its parent and must never be added to a parent total. The complete machine-readable [partition](dccca/cost-partitions.tsv) includes recursive DefEq calls, heads, exit branches, hashes, and interval checks.

| Parent | Disjoint child | Kernel HB | Recursive DefEq calls | Strategy at child exit |
| --- | --- | ---: | ---: | --- |
| `map` 589656, 218,155,978 | `CategoryStruct.comp` 589679 | 218,155,710 | 13,328,892 | second WHNF |
| | residual | 268 | | |
| `map_comp` 14506855, 481,226,499 | `Quiver.Hom` 14506898 | 12,833,437 | 784,101 | lazy delta |
| | `CategoryStruct.comp` 15290999 | 205,321,082 | 12,544,601 | second WHNF |
| | `CategoryStruct.comp` 27835600 | 263,071,705 | 16,073,312 | application |
| | residual | 275 | | |
| comp 15290999, 205,321,082 | `EquivLike.coe` 15291000 | 205,321,026 | 12,544,600 | second WHNF |
| | residual | 56 | | |
| comp 27835600, 263,071,705 | nested `CategoryStruct.comp` 27835602 | 263,071,648 | 16,073,310 | lazy delta |
| | residual | 57 | | |

[DIRECT, MEASURED] The `map` body's composition exits by second WHNF into `DFunLike.coe → EquivLike.coe → Equiv.toFun`, then a localization composition and `CategoryTheory.MorphismProperty.instCategoryLocalization._aux_5`; the dominant descendant reaches `NatTrans.app → Functor.map → NatTrans.proj → Quot.lift` (198,901,466 HB). Under that `Quot.lift`, the disjoint children `Quiver.Hom` (102,657,939), binder body (32,081,215), and generated quotient-lift proof (64,162,225) reproduce the earlier completed attribution. The [dominant path ledger](dccca/dominant-paths.tsv) records the measured ancestor sequence and residual at each level.

[DIRECT, MEASURED] For comp 15290999, second WHNF exposes `EquivLike.coe → Equiv.toFun → CategoryStruct.comp`; that nested comp uses lazy delta and reaches `DFunLike.coe → EquivLike.coe → Equiv.toFun → Equiv.invFun → NatTrans.app → Functor.map → NatTrans.proj → Quot.lift` (198,901,311 HB at the lift). For comp 27835600, application comparison first compares its inner comp argument 27835602 by lazy delta; that child splits into 160,408,647 and 102,662,975 HB branches. Its larger path again reaches equivalence coercions and `Quot.lift` (147,572,367 HB). These are inclusive descendants, **not additional parent charges**. The exact strategies are event exits, not guesses from expression syntax.

## 5. Structural obligation census

[DIRECT] The unchanged-cost event ledger contains **98,398** `CategoryStruct.comp` calls in the two field regions: **30,692** under `map` and **67,706** under `map_comp`. Exact Expr-pair tracking finds **98,398 distinct pairs, zero repeated exact pairs, maximum multiplicity one**. There are 45 structural argument/parent signatures (22 under `map`, 23 under `map_comp`); these are offline templates, not Kernel-normalized Exprs. A single left-hash class appears twice with different right hashes, so hash identity alone was not used as proof of pair identity. The [cluster summary](dccca/obligation-clusters.tsv) and [census summary](dccca/summary.json) give the signatures; full per-event pairs and argument hashes remain in the archive.

[DIRECT, MEASURED] Five operation families account for **97,664** comp events beneath **48,832** separate `Eq` parents. Each such parent has exactly two comp children, arguments 1 and 2, corresponding to `Functor.map` on one side and an operation on the other. There are 15,232 parents under `map` and 33,600 under `map_comp`. Every family event interval is disjoint, every family pair is exact-distinct, and together they charge **459,469,008 Kernel HB** and **28,296,400 recursive DefEq calls**. Their field totals are `map`: 30,464 events / 143,320,608 HB and `map_comp`: 67,200 events / 316,148,400 HB. The [family table](dccca/operation-family-cost.tsv) splits `HAdd.hAdd`, `HSMul.hSMul`, `HSub.hSub`, `Neg.neg`, and `OfNat.ofNat`; it is a *nested subtotal* of the cost tree, not something to add to the field rows.

[DIRECT] The non-family comp events include the three large path leaders, localization/equivalence structures, and additional `Functor.map`/`NatTrans.app` obligations. Within comp 15290999 there are 28,886 comp events; within comp 27835600 there are 37,016. Most comp events exit via application comparison (97,665), with 726 lazy-delta, six second-WHNF, and one quick exit. This exit census counts nodes, not exclusive heartbeat shares.

## 6. Provenance, terminal behavior, and reuse

[DIRECT, SOURCE] The ten-argument derived monoidal provider is cheap when compared directly (424 HB in the prior validated wrapper control), but the original `tensorLeft` abbreviation path exposes its constructed tensor fields. The actual root path is `Cone` argument 4 → `Functor.comp` → `tensorLeft K` → outer `Functor.mk.obj` → `tensorObj` → nested `Functor.obj/proj` → uncurried `Functor.mk` → its `map`/`map_comp`. In the original left constructor fields, generated `_proof_1`/`_proof_3` terms occur 2,349/161 times syntactically in `map` and 309/23 in `map_comp`; these are **presence counts**, not causal cost shares. The right fields have no such generated applications. The prior joint family-alignment control reduces the nested `Functor.mk` fields to small charges while preserving the route, so it supplies group-level causal evidence for the representational mismatch; it does not isolate a per-occurrence contribution.

[DIRECT] The baseline comparison order is `map` before `map_comp`; inside the `map_comp` proposition, call 15290999 precedes 27835600. The first observer records zero successful-cache hits *at the 98,398 comp comparison roots* and no repeated exact comp pair, so these roots are not simply repeated cache lookups. The full root does record 9,660,298 positive-cache hits among all recursive DefEq calls; that aggregate cannot be assigned to the comp roots. A later unchanged-cost targeted run records 72 successful unequal-hash terminal examples: quick positive-cache exits, quick exits after reduction, projection, and lazy delta, with exact parent IDs, hashes, and bounded operand skeletons in [terminal samples](dccca/terminal-samples.tsv). The sample is bounded at three leaves per strategy/region/cache state; it is not an exhaustive leaf census.

[PROBE, MEASURED] The [same-checker order matrix](dccca/order-replay.tsv) compares the **exact original `Eq` argument pairs** in the captured 14-local context with a fresh checker for each sequence. `A` is mapped-composite call `15290999`; `B` is composite-of-maps call `27835600`. These are independent replay charges and cannot be summed into original-root totals. The matrix records recursive calls and positive-cache hits separately.

| Fresh-checker sequence | First pair, Kernel HB | Second pair, Kernel HB | First + second | Exact first-pair repeat |
| --- | ---: | ---: | ---: | ---: |
| A → B → A | A: 218,157,858 | B: 263,071,741 | 481,229,599 | 1 HB |
| B → A → B | B: 378,566,747 | A: 102,662,828 | 481,229,575 | 1 HB |

[PROBE, INFERENCE] Reversing the order transfers roughly **115.5 million Kernel HB** between the pair charges, while the two-pair totals differ by only **24 HB**. The first-to-second change for B is 115,495,006 HB; for A it is 115,495,030 HB. This is strong evidence of shared descendant work reused within each checker, alongside a direct positive-cache exit for each exact repeated root pair. [UNKNOWN] The replay does not identify a particular shared cache key or show that the baseline's 205,321,082/263,071,705 HB pair charges would stay fixed under a reordered original root.

## 7. Causal status and remaining frontier

[MEASURED] The producer-to-field path, two large `map_comp` children, disjoint costs, and exact comp-pair multiplicities are direct same-root observations. [SOURCE+DIRECT] The readable `Functor.uncurry` formula explains why a proof proposition carries both mapped-composite and composite-of-maps morphisms. [CONTROL] Earlier regular-wrapper and named-diagram interventions avoid this workload by different validated routes; neither is an additive per-proof cost measurement. [INFERENCE] The hundreds of millions of heartbeats arise from repeated, distinct endpoint/context-specific Hom and operation-law obligations exposed while comparing derived localization representations, rather than one isolated expensive delta step. [UNKNOWN] The exact cache dependency among smaller descendants, especially across the two large comp children, remains the largest bounded frontier. A bounded next experiment would log cache keys for the small shared descendants in the order matrix and compare them to original-root ancestry.

The full captures, complete per-event census, full inferred type Exprs, and selected full operands are retained in `dcc-ca-archive`; [checksums](dccca/CAPTURE-SHA256.tsv) identify them and the bounded published artifacts. No Kernel decision or reducibility hint was changed, and no repository commit or push was made.
