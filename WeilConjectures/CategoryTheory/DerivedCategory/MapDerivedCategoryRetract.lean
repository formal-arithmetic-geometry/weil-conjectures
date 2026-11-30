/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Natural transformations between exact functors on derived categories

For exact functors `F G : C ⥤ D` between abelian categories, a natural transformation
`α : F ⟶ G` induces a natural transformation `F.mapDerivedCategory ⟶ G.mapDerivedCategory`.
This construction is compatible with identities, composition and finite sums.

As an application, if `F` is a direct summand of a finite family of exact functors `G i`, in the
sense that there are `a i : F ⟶ G i` and `b i : G i ⟶ F` with `∑ i, a i ≫ b i = 𝟙 F`, then any
property of objects of `D(D)` stable under finite products and retracts which holds for all
`(G i).mapDerivedCategory.obj N` also holds for `F.mapDerivedCategory.obj N`.

## Main definitions

- `CategoryTheory.Functor.mapDerivedCategoryMap`: the natural transformation
  `F.mapDerivedCategory ⟶ G.mapDerivedCategory` induced by `α : F ⟶ G`.

## Main statements

- `CategoryTheory.Functor.mapDerivedCategoryMap_app_obj`: the characterisation of
  `mapDerivedCategoryMap α` on the image of a cochain complex.
- `CategoryTheory.Functor.mapDerivedCategoryMap_id`,
  `CategoryTheory.Functor.mapDerivedCategoryMap_comp`,
  `CategoryTheory.Functor.mapDerivedCategoryMap_sum`: functoriality and additivity.
- `CategoryTheory.Functor.prop_mapDerivedCategory_obj_of_sum_eq_id`: properties stable under
  finite products and retracts pass to direct summands of exact functors.
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- The natural transformation `F.mapDerivedCategory ⟶ G.mapDerivedCategory` induced by a
natural transformation `α : F ⟶ G` of exact functors between abelian categories. -/
noncomputable def mapDerivedCategoryMap {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (α : F ⟶ G) :
    F.mapDerivedCategory ⟶ G.mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory G.mapDerivedCategory
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))
      DerivedCategory.Q)

/-- On the image of a cochain complex `K`, the natural transformation
`mapDerivedCategoryMap α` is the image of the levelwise application of `α`, up to the
factorisation isomorphisms `Functor.mapDerivedCategoryFactors`. -/
lemma mapDerivedCategoryMap_app_obj {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (α : F ⟶ G)
    (K : CochainComplex C ℤ) :
    (mapDerivedCategoryMap α).app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K) ≫
          G.mapDerivedCategoryFactors.inv.app K :=
  Localization.liftNatTrans_app _ _ _ _ _ _ _ K

@[simp]
lemma mapDerivedCategoryMap_id (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    mapDerivedCategoryMap (𝟙 F) = 𝟙 F.mapDerivedCategory :=
  Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    fun K ↦ by simp [mapDerivedCategoryMap_app_obj]

@[reassoc]
lemma mapDerivedCategoryMap_comp {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (α : F ⟶ G) (β : G ⟶ H) :
    mapDerivedCategoryMap (α ≫ β) = mapDerivedCategoryMap α ≫ mapDerivedCategoryMap β :=
  Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    fun K ↦ by simp [mapDerivedCategoryMap_app_obj]

lemma mapDerivedCategoryMap_sum {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {ι : Type*} (s : Finset ι)
    (α : ι → (F ⟶ G)) :
    mapDerivedCategoryMap (∑ i ∈ s, α i) = ∑ i ∈ s, mapDerivedCategoryMap (α i) :=
  Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    fun K ↦ by
      have : (NatTrans.mapHomologicalComplex (∑ i ∈ s, α i) (ComplexShape.up ℤ)).app K =
          ∑ i ∈ s, (NatTrans.mapHomologicalComplex (α i) (ComplexShape.up ℤ)).app K := by
        ext n
        simpa using ((HomologicalComplex.eval D (ComplexShape.up ℤ) n).map_sum
          (fun i ↦ (NatTrans.mapHomologicalComplex (α i) (ComplexShape.up ℤ)).app K) s).symm
      simp [mapDerivedCategoryMap_app_obj, this, Preadditive.sum_comp, Preadditive.comp_sum]

/-- Let `F` be a direct summand of a finite family of exact functors `G i`, in the sense that
there are `a i : F ⟶ G i` and `b i : G i ⟶ F` with `∑ i, a i ≫ b i = 𝟙 F`. Then any property
of objects of the derived category which is closed under finite products and retracts and holds
for all `(G i).mapDerivedCategory.obj N` also holds for `F.mapDerivedCategory.obj N`. -/
theorem prop_mapDerivedCategory_obj_of_sum_eq_id {ι : Type*} [Fintype ι]
    (P : ObjectProperty (DerivedCategory D)) [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts] (F : C ⥤ D) (G : ι → C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
    [∀ i, PreservesFiniteColimits (G i)]
    (a : ∀ i, F ⟶ G i) (b : ∀ i, G i ⟶ F) (h : ∑ i, a i ≫ b i = 𝟙 F)
    (N : DerivedCategory C) (hN : ∀ i, P ((G i).mapDerivedCategory.obj N)) :
    P (F.mapDerivedCategory.obj N) := by
  have hsum : ∑ i, (mapDerivedCategoryMap (a i)).app N ≫ (mapDerivedCategoryMap (b i)).app N =
      𝟙 _ := by
    rw [← NatTrans.id_app, ← mapDerivedCategoryMap_id, ← h, mapDerivedCategoryMap_sum,
      NatTrans.app_sum]
    simp [mapDerivedCategoryMap_comp]
  refine P.prop_of_retract
    { i := Pi.lift fun i ↦ (mapDerivedCategoryMap (a i)).app N
      r := ∑ i, Pi.π _ i ≫ (mapDerivedCategoryMap (b i)).app N
      retract := ?_ } (P.prop_product hN)
  simpa [Preadditive.comp_sum] using hsum

end CategoryTheory.Functor
