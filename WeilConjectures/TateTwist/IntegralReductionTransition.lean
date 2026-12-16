/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsCompSingle
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransition
public import WeilConjectures.TateTwist.ComparisonSingleRestrictScalars
public import WeilConjectures.TateTwist.IntegralReductionSingle

/-!
# The condensed transition of the reductions of the integral Tate twists

Let `T = 𝒪_{E,X}(d)` and `Φ_m(red_m T) ≅ ν^*(Λ_{m,X}(1)^{⊗ d})[0]`
(`ProEtale.CondensedRing.finiteCoefficientDerivedEquivalenceIntegralTateTwistIso`). The condensed
transition `red_{n+1} T ⟶ Res(red_n T)`, read through `Φ`, is computed by the transition of
sheaves `Λ_{n+1} ⊗ T ⟶ Res(Λ_n ⊗ T)` (`Mod.extendScalarsTransition`) placed in degree zero:
`ProEtale.CondensedRing.derivedExtendMapDerivedCategoryAdjunction_unit_app_comp_map_transitionIso`.
-/

@[expose] public section

universe u

open CategoryTheory Category

open scoped CategoryTheory.Obj CategoryTheory.Functor

/-- The bookkeeping behind
`ProEtale.CondensedRing.derivedExtendMapDerivedCategoryAdjunction_unit_app_comp_map_transitionIso`:
if `u ≫ Dc Lc₁ = c₁ ≫ u'` and `u' ≫ Dc (ci ≫ f₀) = f₁ ≫ t ≫ cSi` with `f₀ ≫ f₀' = 𝟙`, then
`u ≫ Dc (Lc₁ ≫ ci ≫ c₀') = c₁ ≫ f₁ ≫ t ≫ cSi ≫ Dc (f₀' ≫ c₀')`. -/
private lemma CategoryTheory.Functor.comp_map_comp_eq_of_comp_map_eq {M₁ M₀ : Type*} [Category* M₁]
    [Category* M₀] (Dc : M₀ ⥤ M₁) {R₁ L₁ A₁ B₁ : M₁} {R₀' L₀' L₀ R₀ A₀ : M₀}
    {u : R₁ ⟶ Dc.obj R₀'} {u' : L₁ ⟶ Dc.obj L₀'} {c₁ : R₁ ⟶ L₁} {Lc₁ : R₀' ⟶ L₀'}
    {ci : L₀' ⟶ L₀} {c₀' : L₀ ⟶ R₀} {f₀ : L₀ ⟶ A₀} {f₀' : A₀ ⟶ L₀} {f₁ : L₁ ⟶ A₁}
    {t : A₁ ⟶ B₁} {cSi : B₁ ⟶ Dc.obj A₀} (hf : f₀ ≫ f₀' = 𝟙 _)
    (h₁ : u ≫ Dc.map Lc₁ = c₁ ≫ u') (h₃ : u' ≫ Dc.map (ci ≫ f₀) = f₁ ≫ t ≫ cSi) :
    u ≫ Dc.map (Lc₁ ≫ ci ≫ c₀') = c₁ ≫ f₁ ≫ t ≫ cSi ≫ Dc.map (f₀' ≫ c₀') := by
  have e : u' ≫ Dc.map ci = f₁ ≫ t ≫ cSi ≫ Dc.map f₀' := by
    rw [← reassoc_of% h₃, ← Dc.map_comp, Category.assoc, hf, Category.comp_id]
  rw [Dc.map_comp, reassoc_of% h₁, Dc.map_comp, reassoc_of% e, Dc.map_comp]

/-- The isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` induced by `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` is, on an
object placed in degree zero, `e` placed in degree zero (`inv` form of
`Functor.mapDerivedCategorySquareIso_hom_app_singleFunctor`). -/
lemma CategoryTheory.Functor.map_inv_app_comp_mapDerivedCategorySquareIso_hom_app_singleFunctor
    {A B B' E : Type*} [Category* A] [Category* B] [Category* B'] [Category* E] [Abelian A]
    [Abelian B] [Abelian B'] [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B]
    [HasDerivedCategory B'] [HasDerivedCategory E] {F₁ : A ⥤ B} {F₂ : B ⥤ E} {G₁ : A ⥤ B'}
    {G₂ : B' ⥤ E} [F₁.Additive] [Limits.PreservesFiniteLimits F₁]
    [Limits.PreservesFiniteColimits F₁] [F₂.Additive] [Limits.PreservesFiniteLimits F₂]
    [Limits.PreservesFiniteColimits F₂] [G₁.Additive] [Limits.PreservesFiniteLimits G₁]
    [Limits.PreservesFiniteColimits G₁] [G₂.Additive] [Limits.PreservesFiniteLimits G₂]
    [Limits.PreservesFiniteColimits G₂] (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (X : A) :
    F₂.mapDerivedCategory.map ((F₁.mapDerivedCategorySingleFunctor 0).inv.app X) ≫
        (Functor.mapDerivedCategorySquareIso e).hom.app
          ((DerivedCategory.singleFunctor A 0).obj X) ≫
        G₂.mapDerivedCategory.map ((G₁.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (G₂.mapDerivedCategorySingleFunctor 0).hom.app (G₁.obj X) =
      (F₂.mapDerivedCategorySingleFunctor 0).hom.app (F₁.obj X) ≫
        (DerivedCategory.singleFunctor E 0).map (e.hom.app X) := by
  rw [Functor.mapDerivedCategorySquareIso_hom_app_singleFunctor, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [NeZero (ℓ : k)] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] (d : ℕ)

omit [IsSeparated X.hom] in
/-- **The condensed transition of the reductions of `𝒪_{E,X}(d)`**: the transition
`red_{n+1} 𝒪_{E,X}(d) ⟶ Res(red_n 𝒪_{E,X}(d))` is, through the identifications
`red_m 𝒪_{E,X}(d) ≅ (Λ_m ⊗ 𝒪_{E,X}(d))[0]` of the flat integral Tate twist, the transition of
sheaves `Λ_{n+1} ⊗ 𝒪_{E,X}(d) ⟶ Res(Λ_n ⊗ 𝒪_{E,X}(d))` placed in degree zero. -/
lemma derivedExtendMapDerivedCategoryAdjunction_unit_app_comp_map_transitionIso :
    (Mod.derivedExtendMapDerivedCategoryAdjunction
        (integersModPowTransition X.left ℓ E n)).unit.app
        ((boundedConstructible _).ι.obj
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E (n + 1)).obj
            (integralTateTwistBoundedConstructible ℓ E X.hom d))) ≫
      (Mod.comap (integersModPowTransition X.left ℓ E n)).mapDerivedCategory.map
        ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n X.left).hom.app
          (integralTateTwistBoundedConstructible ℓ E X.hom d)) =
    (boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E (n + 1)).hom.app
        (integralTateTwistBoundedConstructible ℓ E X.hom d) ≫
      (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
        (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat).hom ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((Mod.extendScalarsTransition _ _ _
          (integersModPowReduction_comp_integersModPowTransition X.left ℓ E n)).app
          (integralTateTwistNat X.left ℓ E d)) ≫
      ((Mod.comap (integersModPowTransition X.left ℓ E n)).mapDerivedCategorySingleFunctor
        0).inv.app ((Mod.extendScalars (integersModPowReduction X.left ℓ E n)).obj
          (integralTateTwistNat X.left ℓ E d)) ≫
      (Mod.comap (integersModPowTransition X.left ℓ E n)).mapDerivedCategory.map
        ((Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
          (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat).inv ≫
          (boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).inv.app
            (integralTateTwistBoundedConstructible ℓ E X.hom d)) := by
  rw [boundedConstructibleIntegersModPowReductionTransitionIso_hom_app]
  exact Functor.comp_map_comp_eq_of_comp_map_eq
    (Mod.comap (integersModPowTransition X.left ℓ E n)).mapDerivedCategory
    (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
      (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat).hom_inv_id
    ((Mod.derivedExtendMapDerivedCategoryAdjunction
      (integersModPowTransition X.left ℓ E n)).unit.naturality
        ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E (n + 1)).hom.app
          (integralTateTwistBoundedConstructible ℓ E X.hom d))).symm
    (Mod.derivedExtendMapDerivedCategoryAdjunction_unit_app_comp_derivedExtendScalarsCompIso
      (integersModPowReduction_comp_integersModPowTransition X.left ℓ E n)
      (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat)

end AlgebraicGeometry.ProEtale.CondensedRing
