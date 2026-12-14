/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwist

/-!
# The extension of scalars of the Tate sheaf through the power map

The identification `Λ' ⊗_Λ (μₙ ⊗ Λ) ≅ μ_{n'} ⊗ Λ'`
(`AlgebraicGeometry.Etale.sheafExtendScalarsTateSheafIso`) is the transitivity of the extension
of scalars followed by `Λ'` tensored with the power map `μₙ ⟶ μ_{n'}`, `u ↦ u^{n/n'}`
(`AlgebraicGeometry.Etale.sheafExtendScalarsTateSheafIso_hom_eq`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ') (X : Scheme.{u})
  [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X]

/-- `Λ' ⊗_Λ (μₙ ⊗ Λ) ≅ μ_{n'} ⊗ Λ'` is the transitivity of the extension of scalars followed by
`Λ'` tensored with the power map `μₙ ⟶ μ_{n'}`, for any factorization `n = n' b`. -/
lemma sheafExtendScalarsTateSheafIso_hom_eq (a b c : ℕ) (ha : ringChar Λ' = a)
    (hc : ringChar Λ = c) (h : c = a * b) :
    (sheafExtendScalarsTateSheafIso ρ X).hom =
      (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app _ ≫
        (extendScalars Λ' X).map (eqToHom (congrArg X.rootsOfUnitySheaf hc) ≫
          X.rootsOfUnityPow a b c h ≫ eqToHom (congrArg X.rootsOfUnitySheaf ha.symm)) := by
  subst ha hc
  obtain rfl : b = ringChar Λ / ringChar Λ' := by
    rw [h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne _))]
  simp only [sheafExtendScalarsTateSheafIso, extendScalarsRootsOfUnityIsoTateTwistSheaf,
    Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, asIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, eqToHom_refl, Category.id_comp, ← Functor.map_comp]
  have key : ∀ (c' : ℕ) (e : ringChar Λ = c')
      (h' : c' = ringChar Λ' * (ringChar Λ / ringChar Λ')),
      eqToHom (congrArg X.rootsOfUnitySheaf e) ≫ X.rootsOfUnityPow _ _ c' h' =
        X.rootsOfUnityPow _ _ _ h := by
    intro c' e h'
    subst e
    simp
  exact congrArg (fun g ↦ _ ≫ (extendScalars Λ' X).map g) (key _ h rfl)

end AlgebraicGeometry.Etale
