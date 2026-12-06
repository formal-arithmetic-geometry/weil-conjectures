/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalIntegralBoundaryPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.Cartier.CartierReductionPullback
public import WeilConjectures.AlgebraicGeometry.ProEtaleRootsOfUnityInverseImage

/-! # Normalizations of the finite Cartier comparisons

Let `A` be a commutative ring killed by `N`. This file states the two normalizations of the
comparisons of the finite Cartier theory under inverse image:

* the closed exchange `geoCartierExchange` of the diagonal square preserves the integral
  generators of the supported constants, compared through the integral source pullback
  `diagonalBoundarySource` (`geoCartierExchange_diagonal_generator`);
* the line transport `geoCartierLinePullback` of a transport of finite Tate lines preserves the
  roots of unity, compared through the direct-image map of the roots of unity
  (`geoCartierLinePullback_root`).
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

/-- The line transport of a transport `t` of finite Tate lines preserves the roots of unity: its
adjoint transpose, after the roots of unity on `Z`, is the direct-image map of the roots of unity
followed by the roots of unity on `Z'`. -/
theorem geoCartierLinePullback_root (A : Type (u + 1)) [CommRing A] (N : ℕ) (hN : 0 < N)
    (hA : (N : A) = 0) (t : Etale.OrdinaryFiniteTwistTransport A N hA) {Z Z' : Scheme.{u}}
    (g : Z' ⟶ Z) (hZ : IsUnit (N : Γ(Z, ⊤))) (hZ' : IsUnit (N : Γ(Z', ⊤))) :
    cartierProRootMap A N hA Z hN hZ ≫
        (cartierForget A Z).map
          (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g).homEquiv _ _)
            (geoCartierLinePullback A N hA t g hZ).hom) =
      Scheme.proEtaleRootsOfUnityDirectImageMap g N ≫
        (lowerStar Ab.{u + 1} g).map (cartierProRootMap A N hA Z' hN hZ') := by
  sorry

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
