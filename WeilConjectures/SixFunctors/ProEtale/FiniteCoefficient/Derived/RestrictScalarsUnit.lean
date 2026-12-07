/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.RestrictScalars

/-!
# The unit of pullback and restriction of scalars

Let `ρ : Λ →+* Λ'` be a morphism of commutative rings and `g : Y ⟶ Z` a morphism of schemes.
The commutation `upperStarRestrictScalarsIso ρ g : Res ∘ g^* ≅ g^* ∘ Res` of pullback of
pro-étale sheaves with restriction of scalars is the mate of the identity `g_* ∘ Res = Res ∘ g_*`
(`AlgebraicGeometry.ProEtale.mateEquiv_upperStarRestrictScalarsIso_hom_app`). Equivalently, its
adjoint transpose is the restriction of scalars of the unit of `g^* ⊣ g_*`
(`AlgebraicGeometry.ProEtale.homEquiv_upperStarRestrictScalarsIso_hom_app`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ')
  {Y Z : Scheme.{u}} (g : Y ⟶ Z)

/-- The mate of `upperStarRestrictScalarsIso ρ g` for the adjunctions `g^* ⊣ g_*` is the
identity of `g_* ∘ Res = Res ∘ g_*`. -/
lemma mateEquiv_upperStarRestrictScalarsIso_hom_app
    (M : Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} Λ')) :
    (mateEquiv (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g)
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
      (upperStarRestrictScalarsIso ρ g).hom).app M = 𝟙 _ := by
  have h : mateEquiv (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g)
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
      (upperStarRestrictScalarsIso ρ g).hom =
      (𝟙 (lowerStar (ModuleCat.{u + 1} Λ') g ⋙ Sheaf.restrictScalars _ ρ) :) := by
    apply (mateEquiv (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology Y) ρ)
      (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology Z) ρ)).injective
    rw [iterated_mateEquiv_conjugateEquiv, conjugateEquiv_upperStarRestrictScalarsIso_hom]
    ext N U x
    exact congrArg (fun t ↦ t.hom x)
      ((ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1} ρ).right_triangle_components
        _).symm
  rw [h]
  rfl

/-- The adjoint transpose of `upperStarRestrictScalarsIso ρ g` for `g^* ⊣ g_*` is the
restriction of scalars of the unit of `g^* ⊣ g_*`. -/
lemma homEquiv_upperStarRestrictScalarsIso_hom_app
    (X : Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} Λ')) :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).homEquiv _ _
        ((upperStarRestrictScalarsIso ρ g).hom.app X) =
      (Sheaf.restrictScalars _ ρ).map
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).unit.app X) := by
  have h := unit_mateEquiv (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (upperStarRestrictScalarsIso ρ g).hom X
  rw [mateEquiv_upperStarRestrictScalarsIso_hom_app] at h
  rw [Adjunction.homEquiv_unit]
  exact h.symm.trans (Category.comp_id _)

/-- The adjoint transpose of `upperStarRestrictScalarsIso ρ g` followed by the restriction of
scalars of a map is the restriction of scalars of the adjoint transpose of the map. -/
lemma homEquiv_upperStarRestrictScalarsIso_hom_app_comp
    {X : Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} Λ')}
    {X' : Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} Λ')}
    (h : (upperStar (ModuleCat.{u + 1} Λ') g).obj X ⟶ X') :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).homEquiv _ _
        ((upperStarRestrictScalarsIso ρ g).hom.app X ≫ (Sheaf.restrictScalars _ ρ).map h) =
      (Sheaf.restrictScalars _ ρ).map
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g).homEquiv _ _ h) := by
  rw [Adjunction.homEquiv_naturality_right, homEquiv_upperStarRestrictScalarsIso_hom_app,
    Adjunction.homEquiv_unit, Functor.map_comp]
  rfl

end AlgebraicGeometry.ProEtale
