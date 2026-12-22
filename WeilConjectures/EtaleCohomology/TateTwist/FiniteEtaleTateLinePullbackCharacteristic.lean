/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineTwistTransportOrdinary

/-!
# The pullback of the finite étale Tate line for a ring of given characteristic

For a ring `Λ` of characteristic `m` and `f : X ⟶ Y` with `m` invertible on `Y`, there is a
comparison `f^*(μₘ ⊗ Λ) ≅ μₘ ⊗ Λ` sending `1 ⊗ ζ` to `1 ⊗ f^* ζ`, through which the identification
`Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum is read by `Λ(1) ≅ (μₘ ⊗ Λ)[0]`
(`AlgebraicGeometry.Etale.exists_upperStarFiniteEtaleTateLineIso`). This is
`AlgebraicGeometry.Etale.upperStarFiniteEtaleTateLineIso`, stated with `m` in place of
`ringChar Λ`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Etale

open Scheme


variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)]

/-- **The pullback of the finite étale Tate line, for a ring of characteristic `m`.** For
`f : X ⟶ Y` with `m` invertible on `Y`, there is a comparison `τ : f^*(μₘ ⊗ Λ) ≅ μₘ ⊗ Λ` sending
`1 ⊗ ζ` to `1 ⊗ f^* ζ`, through which the identification `Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist
datum is read by `Λ(1) ≅ (μₘ ⊗ Λ)[0]`. -/
theorem exists_upperStarFiniteEtaleTateLineIso [Finite Λ] (m : ℕ) [CharP Λ m]
    {X Y : Scheme.{u}} [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (f : X ⟶ Y)
    (hY : IsUnit ((m : ℕ) : Γ(Y, ⊤))) :
    ∃ τ : (upperStar (ModuleCat.{u + 1} Λ) f).obj
        (Y.finiteEtaleTateLine m Λ (CharP.cast_eq_zero Λ m)) ≅
      X.finiteEtaleTateLine m Λ (CharP.cast_eq_zero Λ m),
      (∀ (W : Y.Etaleᵒᵖ) (z : (Y.rootsOfUnitySheaf m).obj.obj W),
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).homEquiv _ _ τ.hom).hom.app W
            (finiteEtaleTateOneGenerator Λ m Y (CharP.cast_eq_zero Λ m) W 1 z) =
          finiteEtaleTateOneGenerator Λ m X (CharP.cast_eq_zero Λ m) _ 1
            (((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} f).homEquiv _ _
              (upperStarRootsOfUnitySheafToRootsOfUnitySheaf m f)).hom.app W z)) ∧
      (upperStar (ModuleCat.{u + 1} Λ) f).leftDerivedFunctor.map
            (tateObjectOneIsoFiniteEtaleTateLine Λ m).inv ≫
          (leftDerivedUpperStarTateObjectIso f 1).hom =
        (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ) f).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map τ.hom ≫
            (tateObjectOneIsoFiniteEtaleTateLine Λ m).inv := by
  obtain rfl : m = ringChar Λ := (ringChar.eq Λ m).symm
  have := isIso_upperStarTateSheafToTateSheaf_of_isUnit Λ f hY
  exact ⟨upperStarFiniteEtaleTateLineIso Λ f,
    fun W z ↦ upperStarFiniteEtaleTateLineIso_generator f W 1 z,
    leftDerivedUpperStar_map_tateObjectOneIso_inv_comp_ordinary Λ f⟩

end AlgebraicGeometry.Etale
