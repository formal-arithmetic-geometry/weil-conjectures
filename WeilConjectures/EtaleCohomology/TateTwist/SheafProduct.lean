/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.TensorInverseZPowMap
public import WeilConjectures.EtaleCohomology.TateTwist.Basic
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Surjective

/-!
# Products of the Tate sheaves

Let `Λ` be a commutative ring of positive characteristic `n` and `X` a scheme on which `n` is
invertible. The Tate sheaves `Λ_X(m) = (μₙ ⊗ Λ)^{⊗ m}` (`AlgebraicGeometry.Etale.tateTwistSheaf`)
are the pullbacks of the integer tensor powers of the Tate sheaf of `S = Spec ℤ[1/n]`, whence the
products `Λ_X(a) ⊗ Λ_X(b) ≅ Λ_X(a + b)` (`AlgebraicGeometry.Etale.tateTwistSheafAddIso`).

The tensor inverse of the Tate sheaf of `S` is coherent
(`AlgebraicGeometry.Etale.coherent_tateSheafTensorInverse`): its two identifications
`Λ_S(1) ⊗ Λ_S(-1) ≅ Λ_S` and `Λ_S(-1) ⊗ Λ_S(1) ≅ Λ_S` differ by the braiding, and the Tate sheaf
becomes the unit on the étale cover adjoining a primitive `n`-th root of unity, along which the
pullback is faithful.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)]

/-- **The tensor inverse of the Tate sheaf of `Spec ℤ[1/n]` is coherent**: the identification
`Λ_S(-1) ⊗ Λ_S(1) ≅ Λ_S` is the braiding followed by `Λ_S(1) ⊗ Λ_S(-1) ≅ Λ_S`, and the Tate
sheaf is the unit on the cover `V`, along which the pullback is faithful. -/
lemma coherent_tateSheafTensorInverse : (tateSheafTensorInverse Λ).Coherent := by
  have := Etale.faithful_upperStar_of_surjective Λ (tateCover Λ) (surjective_tateCover Λ)
  have : ((tateCover Λ)^*[ModuleCat.{u + 1} Λ]).Braided := { }
  exact TensorInverse.Coherent.of_braided rfl _ (upperStarTateCoverTateSheafIso Λ)

/-- The products `Λ_X(a) ⊗ Λ_X(b) ≅ Λ_X(a + b)` of the Tate sheaves: the pullbacks of the products
of the integer tensor powers of the Tate sheaf of `S = Spec ℤ[1/n]`. -/
noncomputable def tateTwistSheafAddIso (X : Scheme.{u}) [HasInvertibleExponent Λ X] (a b : ℤ) :
    tateTwistSheaf Λ X a ⊗ tateTwistSheaf Λ X b ≅ tateTwistSheaf Λ X (a + b) :=
  Functor.Monoidal.μIso _ _ _ ≪≫
    (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ].mapIso
      ((tateSheafTensorInverse Λ).addIso a b (a + b) rfl)

end AlgebraicGeometry.Etale
