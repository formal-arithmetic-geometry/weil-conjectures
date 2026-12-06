/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalIntegralBoundaryPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.Cartier.CartierReductionPullback

/-! # The finite Cartier closed exchange preserves the integral generators

Let `A` be a commutative ring. The closed exchange `geoCartierExchange` of the diagonal square
preserves the integral generators of the supported constants, compared through the integral
source pullback `diagonalBoundarySource` (`geoCartierExchange_diagonal_generator`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

/-- The closed exchange of the diagonal square preserves the integral generators: its adjoint
transpose, after the generator on `W`, is the adjoint transpose of the integral source pullback
followed by the generator on `W'`. -/
theorem geoCartierExchange_diagonal_generator (A : Type (u + 1)) [CommRing A]
    {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (geometry : BaseSquares g) :
    cartierProIntegralGenerator A (diagonalImmersion Y) ≫
        (cartierForget A (diagonalSurface Y)).map
          (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) (baseW g)).homEquiv _ _)
            (geoCartierExchange A (diagonalImmersion Y) (diagonalImmersion Y') (baseW g)
              (baseP g) ⟨geometry.diagonal_square.symm⟩)) =
      ((upperStarLowerStarAdjunction Ab.{u + 1} (baseW g)).homEquiv _ _)
          (diagonalBoundarySource (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩) ≫
        (lowerStar Ab.{u + 1} (baseW g)).map
          (cartierProIntegralGenerator A (diagonalImmersion Y')) := by
  sorry

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
