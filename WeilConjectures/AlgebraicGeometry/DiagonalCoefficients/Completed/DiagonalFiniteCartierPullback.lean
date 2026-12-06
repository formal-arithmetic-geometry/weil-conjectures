/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Trace.DiagonalTraceFiniteCartierClass
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalIntegralBoundaryPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.Cartier.CartierReductionPullback
public import WeilConjectures.AlgebraicGeometry.ProEtaleRootsOfUnityInverseImage
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.RestrictScalars

/-! # Naturality of the finite Cartier classes of the diagonal

Let `g : Y' ⟶ Y`, `W = ℙ¹_Y ×_Y ℙ¹_Y`, `W' = ℙ¹_{Y'} ×_{Y'} ℙ¹_{Y'}` and `w = baseW g : W' ⟶ W`.
On level `n`, the finite Cartier class of the diagonal is a class
`κ_Y ∈ Ext²(i_* Λ, Λ(1))` of sheaves of `ℤ_ℓ`-modules on `W` (with `Λ = ℤ/ℓ^{n+1}`), read through
restriction of scalars. This file defines the comparisons `w^*(i_* Λ) ⟶ i'_* Λ`
(`diagonalFiniteSourcePullback`) and `w^* Λ(1) ≅ Λ(1)` (`diagonalFiniteLinePullback`) and states
that they are invertible, preserve the integral generator of `i_* Λ` and the roots of unity
inside `Λ(1)`, and carry `w^* κ_Y` to `κ_{Y'}`.

## Implementation details

The comparisons are the closed exchange `geoCartierExchange` and the line transport
`geoCartierLinePullback` of the finite Cartier theory, read through the commutation
`upperStarRestrictScalarsIso` of inverse image with restriction of scalars.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

open DiagonalTrace

variable (l : ℕ) [Fact l.Prime]

/-- The comparison `w^*(i_* Λ) ⟶ i'_* Λ` of the supported finite constants on level `n`, read
through restriction of scalars to `ℤ_ℓ`: the closed exchange of the diagonal square. -/
def diagonalFiniteSourcePullback {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (geometry : BaseSquares g)
    (n : ℕ) :
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g)).obj
        ((diagonalFiniteToPadic l n (diagonalSurface Y)).obj
          ((lowerStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (diagonalImmersion Y)).obj
            (geoCartierConstant (diagonalResidue.{u} l n) (ProjectiveLine Y)))) ⟶
      (diagonalFiniteToPadic l n (diagonalSurface Y')).obj
        ((lowerStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (diagonalImmersion Y')).obj
          (geoCartierConstant (diagonalResidue.{u} l n) (ProjectiveLine Y'))) :=
  (upperStarRestrictScalarsIso (diagonalResidueProjection.{u} l n) (baseW g)).hom.app _ ≫
    (diagonalFiniteToPadic l n (diagonalSurface Y')).map
      (geoCartierExchange (diagonalResidue.{u} l n) (diagonalImmersion Y) (diagonalImmersion Y')
        (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩)

/-- The comparison `w^* Λ(1) ≅ Λ(1)` of the finite Tate lines on level `n`, read through
restriction of scalars to `ℤ_ℓ`, for a transport `t` of the finite Tate lines. -/
def diagonalFiniteLinePullback {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (hY : IsUnit (l : Γ(Y, ⊤)))
    (n : ℕ) (t : Etale.OrdinaryFiniteTwistTransport (diagonalResidue.{u} l n) (l ^ (n + 1))
      (cartierResidue_cast l (n + 1))) :
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g)).obj
        ((diagonalFiniteToPadic l n (diagonalSurface Y)).obj
          (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
            (cartierResidue_cast l (n + 1)) (diagonalSurface Y))) ≅
      (diagonalFiniteToPadic l n (diagonalSurface Y')).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y')) :=
  (upperStarRestrictScalarsIso (diagonalResidueProjection.{u} l n) (baseW g)).app _ ≪≫
    (diagonalFiniteToPadic l n (diagonalSurface Y')).mapIso
      (geoCartierLinePullback (diagonalResidue.{u} l n) (l ^ (n + 1))
        (cartierResidue_cast l (n + 1)) t (baseW g) (diagonalSurface_power_unit l Y hY n))

/-- The comparison of the supported finite constants is invertible. -/
theorem diagonalFiniteSourcePullback_isIso {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (geometry : BaseSquares g) (n : ℕ) :
    IsIso (diagonalFiniteSourcePullback l g geometry n) := by
  sorry

/-- A transport of the finite Tate lines on level `n` for which the canonical finite Cartier
classes are natural under inverse image (`geoCartierCanonicalClass_pullback`). -/
def diagonalFiniteLineTransport (n : ℕ) :
    Etale.OrdinaryFiniteTwistTransport (diagonalResidue.{u} l n) (l ^ (n + 1))
      (cartierResidue_cast l (n + 1)) :=
  letI := cartierResidue_finite.{u} l (Fact.out : l.Prime) (n + 1)
  (geoCartierCanonicalClass_pullback (diagonalResidue.{u} l n) (l ^ (n + 1))
    (pow_pos (Fact.out : l.Prime).pos _) (cartierResidue_cast l (n + 1))).choose

/-- The finite Cartier class of the diagonal is natural under inverse image along `baseW g`: the
comparisons of the supported constants and of the lines carry the inverse image of the class on
`W` to the class on `W'`. -/
theorem diagonalFiniteCartierClass_pullback {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (geometry : BaseSquares g) (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (n : ℕ) :
    (Ext.mk₀ (diagonalFiniteSourcePullback l g geometry n)).comp
        (finiteCartierClass l Y' hY' n) (zero_add 2) =
      ((finiteCartierClass l Y hY n).mapExactFunctor
        (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g))).comp
        (Ext.mk₀ (diagonalFiniteLinePullback l g hY n
          (diagonalFiniteLineTransport l n)).hom) (add_zero 2) := by
  sorry

/-- The comparison of the supported finite constants preserves the integral generator: its
adjoint transpose, after the generator on `W`, is the adjoint transpose of the integral source
pullback followed by the generator on `W'`. -/
theorem diagonalFiniteSourcePullback_generator {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (geometry : BaseSquares g) (n : ℕ) :
    cartierProIntegralGenerator (diagonalResidue.{u} l n) (diagonalImmersion Y) ≫
        (diagonalForget l (diagonalSurface Y)).map
          (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
            (baseW g)).homEquiv _ _) (diagonalFiniteSourcePullback l g geometry n)) =
      ((upperStarLowerStarAdjunction Ab.{u + 1} (baseW g)).homEquiv _ _)
          (diagonalBoundarySource (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩) ≫
        (lowerStar Ab.{u + 1} (baseW g)).map
          (cartierProIntegralGenerator (diagonalResidue.{u} l n) (diagonalImmersion Y')) := by
  sorry

/-- The comparison of the finite Tate lines preserves the roots of unity: its adjoint
transpose, after the roots of unity on `W`, is the direct-image map of the roots of unity
followed by the roots of unity on `W'`. -/
theorem diagonalFiniteLinePullback_root {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤))) (n : ℕ)
    (t : Etale.OrdinaryFiniteTwistTransport (diagonalResidue.{u} l n) (l ^ (n + 1))
      (cartierResidue_cast l (n + 1))) :
    cartierProRootMap (diagonalResidue.{u} l n) (l ^ (n + 1)) (cartierResidue_cast l (n + 1))
        (diagonalSurface Y) (pow_pos (Fact.out : l.Prime).pos _)
        (diagonalSurface_power_unit l Y hY n) ≫
        (diagonalForget l (diagonalSurface Y)).map
          (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
            (baseW g)).homEquiv _ _) (diagonalFiniteLinePullback l g hY n t).hom) =
      Scheme.proEtaleRootsOfUnityDirectImageMap (baseW g) (l ^ (n + 1)) ≫
        (lowerStar Ab.{u + 1} (baseW g)).map
          (cartierProRootMap (diagonalResidue.{u} l n) (l ^ (n + 1))
            (cartierResidue_cast l (n + 1)) (diagonalSurface Y')
            (pow_pos (Fact.out : l.Prime).pos _) (diagonalSurface_power_unit l Y' hY' n)) := by
  sorry

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
