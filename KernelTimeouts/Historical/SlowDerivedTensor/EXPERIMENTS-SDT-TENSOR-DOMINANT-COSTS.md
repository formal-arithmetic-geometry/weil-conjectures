# Slow Derived Tensor: dominant comparison operands and costs

## Scope and evidence

This round uses Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11cda51a86af692955474`, and consumer `bdab171985a5e6c6e44fc3920386b89fc5627ca3`. A freshly rebuilt consumer import cone reproduced M0 root 557 (`true`, 6,239,533 calls, hashes 707426742/65806873) and the literal standalone Tensor A root 558 (`true`, 1,734,062 calls, hashes 1235635793/1550037998) before new tracing. M0, A, and matrix replay roots 559–572 are distinct. No Lean 4.35 root enters the data. The unchanged original Tensor-root event tree supplies all β/h/φ attribution below. Fresh row times are diagnostic and are not added to those charges.

Evidence terms: **direct Tensor-root** means the original literal A pair and its saved event/Expr captures; **direct child replay** is an extracted pair in a new checker; **cache/order counterfactual** changes checker history while retaining exact pair Exprs; **direct source** is the pinned declaration. Comparison and reduction milliseconds below are sums of observer-inclusive **exclusive** charges over a disjoint subtree. They are not raw elapsed wall time. The full captures, selected event log, first-divergence Exprs, and run logs are checksummed in `sdtdc/CAPTURE-SHA256.tsv`.

## Instantiated objects and identities

Use side `i ∈ {L,R}`. `A : Type u'` is the coefficient category; `schemeX : Scheme.{u}` is the original local. `S_i := Sheaf schemeX.smallEtaleTopology A` is the full subcategory of presheaves satisfying the sheaf property, carrying the captured side-specific category instances. Let `c_i := ComplexShape.up Int`, `C_i := HomologicalComplex S_i c_i`, `r_i := HomotopyCategory.homotopic S_i c_i`, `K_i := HomotopyCategory S_i c_i = CategoryTheory.Quotient r_i`, and `q_i := HomotopyCategory.quotient S_i c_i : C_i ⥤ K_i`. Original locals `KX_i`, `KY_i : K_i` are `_kernel_fresh.6854/.6855`; their `Quotient.as` values lie in C_i. The local inventory with dependent types is `sdtdc/category-and-local-context-ledger.tsv`. Here `U := max (succ u) u'`; the complex category lies in the corresponding `Type U` universe, with exact level vectors in the raw Expr captures.

The raw J pair is the **21-argument** `@Functor.map₂HomologicalComplex` applied to `S_i` in all three category positions, its full-subcategory category instances, zero-morphism and preadditive instances, **the raw `curriedTensor S_i` at argument 9**, generated preservation proofs at 10–11, `Int` three times, `c_i` three times, decidable equality, total-complex-shape, and `HasMapBifunctor` evidence. Thus `J_i : C_i ⥤ C_i ⥤ C_i` is the induced Tensor bifunctor on complexes **before homotopy quotient**. Its complete side-indexed argument and proof ledger is `sdtdc/J-pair-exact.md`. This is a direct raw argument observation plus the source definition of `map₂HomologicalComplex`, not an inference from its name.

Write `F_i := ((postcompose₂.obj q_i).obj J_i) : C_i ⥤ C_i ⥤ K_i`. The captured G pair is the intermediate `Functor.mk` passed to the first `Quotient.lift` inside `Quotient.lift₂`:

```lean
G_i := @Functor.mk C_i catC_i (K_i ⥤ K_i) catFunctorKK_i
  (fun X => Quotient.lift r_i (F_i.obj X) proofObj_i)
  (fun {X Y} f => Quotient.natTransLift r_i (F_i.map f))
  proofId_i proofComp_i
  : C_i ⥤ K_i ⥤ K_i
```

`proofObj_i` is the generated `lift₂._proof_2`; `proofId_i`/`proofComp_i` are generated `_proof_4`/`_proof_6`. Each alias means the exact raw expression at the specified Functor.mk field index in `sdtdc/G-pair-exact.md`, with its dependent field type and raw hash; the displayed source equations give the mathematical construction. This avoids substituting a newly elaborated proof for the captured one. G is an exact quotient-lift **intermediate**, neither raw `curriedTensor` nor a literal `Functor.uncurry` application. The observer found J as an exact raw subexpression of G on **both** sides, and source traces the path through `G.obj → F.obj → postcompose₂.obj q → J`. G and J are not interchangeable: their source/target categories differ.

The historical left K monoidal instance expands `HomotopyCategory.MonoidalCategory.instMonoidalCategory`, while the right uses `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures`. New direct Tensor-root selected-frame inspection locates the same **first raw structural divergence** at β call 69, φ J.map call 894930 and h G.map call 1174671: left `providerLeft` (the full application headed by `instIsRightCancelAddOfAddRightReflectLE` in the checksummed `first-divergences.txt`) versus right `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures._proof_2`, both of full type `IsRightCancelAdd Int Int.instAdd`; hashes 2061352856/2836190369. Their exact printed Exprs, types and AST paths are in that archive file; `sdtdc/instance-lineage.tsv` records the other observed J arguments. This establishes local occurrence, not a claim that the first differing provider by itself consumes all measured calls.

## β: codomain Hom type

**Left operand:** `β_L := @Quiver.Hom (K_L ⥤ K_L) quiverFunctorKK_L (G_L.obj KX_L.as) (G_L.obj KY_L.as)` (raw hash 4192850232).  
**Right operand:** same application with R aliases (hash 1577699198).  
**Left type:** `Sort (succ (max (succ u) u'))`.  
**Right type:** `Sort (succ (max (succ u) u'))`.  
**Categories and instance differences:** the Hom is in `K_i ⥤ K_i`; WHNF exposes `NatTrans (G_i.obj KX_i.as) (G_i.obj KY_i.as)`. The actual quiver instances, K category instances and G fields are side-specific raw Exprs. G contains the differing integer cancel-add provider above; the endpoint FVars are common local identities within each side, while their wrappers have side-specific category/type Exprs.  
**Dominant child comparisons and disjoint costs:** source object call 69, 447,442 calls, 5,353.118/1,491.149 ms; target object call 447511, 447,412 calls, 5,647.537/1,624.725 ms; the remaining 24 calls are framework/category work. Within the source object, `lift₂._proof_2` proposition contributes 111,863 calls and `F.obj KX.as` 335,573; within the target, 111,839 and 335,567. The two `F.obj` comparisons reduce to `Functor.mk` of the complex Tensor construction: obj fields 55,854 each, map fields 56,099 each, map-id proof propositions 55,907 each, map-comp proof propositions 167,694/167,693. These are disjoint children, not additive with their parents.  
**Observed strategy / successful comparison mechanism:** initial WHNF at call 69 does not change either `Functor.obj`; application and lazy-delta child comparisons reach the projected `F.obj` and `Functor.mk` fields. Both endpoint comparisons and all compared fields return true. Proof-irrelevance compares proof *types* where the fields are proofs; the proofs themselves are skipped. The full field comparison is distributed over repeated `Preadditive.homGroup` comparisons of Hom groups in the sheaf full subcategory.  
**Remaining unexplained work:** 128 disjoint `homGroup` subtrees account for 878,981/894,878 calls (98.224%), 10,846.041/11,000.880 comparison ms (98.593%), and 3,073.647/3,115.917 reduction ms (98.643%). Outside that grouping remain 15,897 calls, 154.839/42.270 ms. A separate terminal-leaf census found 221,226 successful one-call leaves with unequal raw hashes, carrying 828.144/46.360 ms, whose final full operands were not printed; these **overlap** the `homGroup` grouping and are not another additive residual. The macro mechanism is established; exact terminal unequal-leaf conversion within those repeated structures remains unknown.  
**Evidence class:** direct Tensor-root operands, event tree, source definitions and terminal census; fresh child replay only for the cache experiment.

The representative `homGroup` pair is call 56237, 6,867 calls and 79.430/20.106 ms. It compares `Preadditive.homGroup` as defined for `ObjectProperty.FullSubcategory` (zero from `homMk 0`, additive group induced from the underlying category). Its 6,632-call `AddGroup.mk` child descends through `SubNegMonoid.mk` (6,490) and `AddMonoid.mk` (5,638), which branches to `AddSemigroup` (2,621) and `Zero` (2,330), with generated full-subcategory proof propositions. That is concrete repeated algebraic-structure and proof-type comparison, not merely a `Functor.obj` declaration head. The selected frontier and representative disjoint partitions are in `sdtdc/beta-cost-frontier.tsv` and `sdtdc/representative-homgroup-frontier.tsv`.

## h: compatibility proposition

**Left operand:** captured generated proof `h_L` of `P_L := ∀ (a b : KX_L.as ⟶ KY_L.as in C_L), HomRel.CompClosure r_L a b → (G_L.map a = G_L.map b)`.  
**Right operand:** captured generated proof `h_R` of corresponding `P_R`.  
**Left type:** `P_L : Prop`; both Eq endpoints are NatTrans morphisms in `K_L ⥤ K_L`, with carrier exactly β_L.  
**Right type:** `P_R : Prop`, with carrier exactly β_R.  
**Categories and instance differences:** a and b are distinct opened morphism locals in the prequotient complex category C_i, related by the actual `CompClosure r_i` premise; `G_i.map` sends either to a NatTrans between `G_i.obj KX_i.as` and `G_i.obj KY_i.as`. The same G pair and integer provider difference occur.  
**Dominant child comparisons and disjoint costs:** proof call 1174655 costs 559,406 calls, 6,946.634/1,919.838 ms. Its proposition child costs 559,405; binder domains 1+1, relation premise 9, Eq body 559,393. The β Eq carrier is 1 call. The two Eq endpoint map comparisons are **279,695 each**, 3,370.793/936.243 and 3,575.619/983.589 ms. Each inner NatTrans construction has a 56,095-call component function and 223,574-call naturality proposition; the morphism locals differ, so these are distinct complete pairs.  
**Observed strategy / successful comparison mechanism:** proof irrelevance skips `h_L/h_R` bodies and compares `P_L/P_R`. G.map initial WHNF stays put, lazy delta exposes the inner map and `NatTrans.mk`; the component and naturality proposition comparisons return true. The Eq carrier already compared as β costs one call in the original root.  
**Remaining unexplained work:** 80 disjoint `homGroup` subtrees account for 549,360/559,406 calls (98.204%), 6,847.635/6,946.634 comparison ms (98.575%), and 1,894.629/1,919.838 reduction ms (98.687%). Outside that grouping remain 10,046 calls, 98.999/25.209 ms. There are 138,304 successful unequal-hash terminal leaves (514.256/30.407 ms) whose exact final operands are unknown; this overlaps the grouped cost.  
**Evidence class:** direct Tensor-root operands, proof/strategy events and source; cache mechanism additionally tested by counterfactual rows.

## φ: lifted morphism function

**Left operand:** captured `φ_L := fun (f : KX_L.as ⟶ KY_L.as in C_L) => G_L.map f` (lambda hash 2138485525).  
**Right operand:** corresponding `φ_R` (hash 3184413570).  
**Left type:** `(KX_L.as ⟶ KY_L.as in C_L) → β_L`.  
**Right type:** `(KX_R.as ⟶ KY_R.as in C_R) → β_R`.  
**Categories and instance differences:** this maps a prequotient complex morphism to a NatTrans in `K_i ⥤ K_i`; the lift relation is `HomRel.CompClosure r_i`, and h certifies constancy on it. The opened f is separate from a, b, and the original K morphism. The inner J pair contains the same first cancel-add provider difference and 21 side-indexed arguments.  
**Dominant child comparisons and disjoint costs:** lambda call 894923 costs 279,732 calls, 3,548.395/1,219.101 ms; binder domain 1, body 279,730. After `Quotient.natTransLift` and `Functor.whiskerRight`, the captured inner operands are `@Functor.map C_i catC_i (C_i ⥤ C_i) catFunctorCC_i J_i KX_i.as KY_i.as f_i`, call 894930, 279,696 calls and 3,547.924/1,219.056 ms. Its `NatTrans.mk` children are component function 56,095 and naturality proposition 223,574 calls.  
**Observed strategy / successful comparison mechanism:** initial WHNF leaves J.map unchanged; projection WHNF changes both `Functor.proj` terms to `NatTrans.mk`, then same-head application and proof-proposition comparison succeed. This is `Functor.whiskerRight`, not the outer `MonoidalCategoryStruct.whiskerRight` of A.  
**Remaining unexplained work:** 40 disjoint `homGroup` subtrees account for 274,680/279,732 calls (98.194%), 3,498.365/3,548.395 comparison ms (98.590%), and 1,205.407/1,219.101 reduction ms (98.877%). Outside that grouping remain 5,052 calls, 50.031/13.694 ms. There are 69,175 successful unequal-hash terminal leaves (263.625/15.646 ms) without printed final full operands, overlapping the grouped cost.  
**Evidence class:** direct Tensor-root operands/reduction events/source; cache effect tested by counterfactual rows.

## Cache and order

W0–W7 used the exact saved β/h/φ pairs, a fresh checker per row and the **same checker** for sequential operations within a row; local context and raw Expr sharing were preserved. Setup and type printing were outside measured comparisons. The kernel's positive comparison cache is retained across these operations. Only one experimental Lean process ran for the matrix; recorded machine load was 3.47/13.16/11.41, with seven total Lean processes visible (including other processes). These row wall times are affected by machine load; compare **call counts** for causal order claims.

| Row | Sequence, calls per operation |
|---|---|
| W0 | β 894,900 |
| W1 | h 1,454,348 |
| W2 | φ 1,174,593 |
| W3 | β 894,900 → h 559,449 |
| W4 | β 894,900 → φ 279,740 |
| W5 | β 894,900 → φ 279,740 → h 559,406 |
| W6 | φ 1,174,593 → h 559,421 |
| W7 | β 894,900 → β **1**, with an observed exact positive-cache hit |

W3 h has an observed positive-cache **hit on the exact captured β pair** at its local call 24; W5 h also hits β. W1 cold h misses β and its source/target endpoint pairs. After β, h loses 894,899 calls and φ loses 894,853, establishing a strong history effect. φ warm-up alone also shrinks h, but W6's exact β lookup is a **miss**: its smaller cost must reflect other cached subpairs and/or strategy history. W4 φ has no logged lookup of the exact β pair; the causal warm-up effect is verified, but attributing every removed φ call to that one direct cache key would overstate the evidence. W5 follows the original dominant argument order, with only a small child-replay versus root discrepancy (φ +8, h 0 calls). The full matrix with exclusive charges and exact lookup ledger is in `sdtdc/beta-cache-order-matrix.tsv` and `sdtdc/cache-reuse-pair-ledger.tsv`.

## Eight synthesis answers

1. **G:** exact quotient-lift intermediate `Functor.mk : C ⥤ K ⥤ K` in `Quotient.lift₂`; raw curriedTensor and literal uncurry identities are rejected.
2. **J:** `map₂HomologicalComplex (curriedTensor S) c c c : C ⥤ C ⥤ C`, the complex Tensor before quotient; exact raw subexpression of G on both sides through F.
3. **β objects:** `G_L.obj KX_L.as ≟ G_R.obj KX_R.as` and corresponding KY pair; lift compatibility proof plus the four `F.obj` Functor.mk fields account for both ~447k branches.
4. **h maps:** proposition compares `CompClosure r a b → G.map a = G.map b`; the two distinct NatTrans map endpoints each use 56,095 component and 223,574 naturality-proposition calls.
5. **φ map:** `fun f : KX.as ⟶ KY.as => G.map f`; inner `J.map f` yields a NatTrans.mk comparison with the same 56,095/223,574 child pattern.
6. **Common mechanism:** the five branches share repeated full-subcategory `Preadditive.homGroup`/additive-structure and proof-proposition comparisons, with different endpoint/morphism locals; G and J complete map pairs are not raw identical.
7. **Reuse:** β warm-up removes ~895k calls in h/φ child replays; direct β positive-cache hit is verified for h after β, while φ and W6 h have a shared-history effect without proof of that exact hit.
8. **Closure/residual:** the selected parent comparisons succeed via application/lazy delta/projection and proof irrelevance; 98.19–98.22% of calls are localized to disjoint homGroup subtrees, but final unequal-hash terminal operands remain unprinted. Outside-group residuals and overlapping terminal-leaf limits are quantified in each answer block.

## Artifacts and limits

`sdtdc/` contains the §11 ledgers, source/operand definitions, reconciled cost frontiers, selected closure events, matrix, hypotheses, terminal-leaf census and checksums. The external archive holds full exact operand/type Exprs and the prior event stream; large files are referenced by archive-relative name. The first divergence is a **verified occurrence**, not a provider-only causality experiment. The bounded frontier explains the repeated construction and source of proof-type work; exact terminal unequal Expr pairs and their individual conversion mechanisms are the remaining unknown. No Kernel decision or reducibility hint was changed, and no commit or push was made.
