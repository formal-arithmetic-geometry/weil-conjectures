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
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerClass
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalRootTowerExtAlgebra
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalFiniteCartierPullbackNormalization
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalFiniteCartierLineRoot
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.RestrictScalarsUnit
import all WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalFiniteCartierEndomorphismDetection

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
    (geometry : BaseSquares g) (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (n : ℕ) : IsIso (diagonalFiniteSourcePullback l g geometry n) := by
  let := cartierResidue_finite.{u} l (Fact.out : l.Prime) (n + 1)
  obtain ⟨t, ht⟩ := geoCartierCanonicalClass_pullback (diagonalResidue.{u} l n) (l ^ (n + 1))
    (pow_pos (Fact.out : l.Prime).pos _) (cartierResidue_cast l (n + 1))
  have := (ht (diagonalImmersion Y) (diagonalImmersion Y') (baseW g) (baseP g)
    (baseSquares_diagonal_isPullback g geometry) (diagonalImmersion_cartier Y)
    (diagonalImmersion_cartier Y') (diagonalSurface_power_unit l Y hY n)
    (diagonalSurface_power_unit l Y' hY' n)).1
  unfold diagonalFiniteSourcePullback
  infer_instance

/-- A transport of the finite Tate lines on level `n` for which the canonical finite Cartier
classes are natural under inverse image (`geoCartierCanonicalClass_pullback`). -/
def diagonalFiniteLineTransport (n : ℕ) :
    Etale.OrdinaryFiniteTwistTransport (diagonalResidue.{u} l n) (l ^ (n + 1))
      (cartierResidue_cast l (n + 1)) :=
  letI := cartierResidue_finite.{u} l (Fact.out : l.Prime) (n + 1)
  (geoCartierCanonicalClass_pullback (diagonalResidue.{u} l n) (l ^ (n + 1))
    (pow_pos (Fact.out : l.Prime).pos _) (cartierResidue_cast l (n + 1))).choose

/-- The canonical finite Cartier class of the diagonal is natural under inverse image along
`baseW g`, for the closed exchange and the transport `diagonalFiniteLineTransport`. -/
theorem diagonalCanonicalClass_pullback {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (geometry : BaseSquares g) (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (n : ℕ) :
    (Ext.mk₀ (geoCartierExchange (diagonalResidue.{u} l n) (diagonalImmersion Y)
      (diagonalImmersion Y') (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩)).comp
        (geoCartierCanonicalClass (diagonalResidue.{u} l n) (l ^ (n + 1))
          (pow_pos (Fact.out : l.Prime).pos _) (cartierResidue_cast l (n + 1))
          (diagonalImmersion Y') (diagonalImmersion_cartier Y')
          (diagonalSurface_power_unit l Y' hY' n)) (zero_add 2) =
      ((geoCartierCanonicalClass (diagonalResidue.{u} l n) (l ^ (n + 1))
          (pow_pos (Fact.out : l.Prime).pos _) (cartierResidue_cast l (n + 1))
          (diagonalImmersion Y) (diagonalImmersion_cartier Y)
          (diagonalSurface_power_unit l Y hY n)).mapExactFunctor
        (upperStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (baseW g))).comp
        (Ext.mk₀ (geoCartierLinePullback (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalFiniteLineTransport l n) (baseW g)
          (diagonalSurface_power_unit l Y hY n)).hom) (add_zero 2) := by
  let := cartierResidue_finite.{u} l (Fact.out : l.Prime) (n + 1)
  exact ((geoCartierCanonicalClass_pullback (diagonalResidue.{u} l n) (l ^ (n + 1))
    (pow_pos (Fact.out : l.Prime).pos _) (cartierResidue_cast l (n + 1))).choose_spec
    (diagonalImmersion Y) (diagonalImmersion Y') (baseW g) (baseP g)
    (baseSquares_diagonal_isPullback g geometry) (diagonalImmersion_cartier Y)
    (diagonalImmersion_cartier Y') (diagonalSurface_power_unit l Y hY n)
    (diagonalSurface_power_unit l Y' hY' n)).2

/-- The finite Cartier class of the diagonal is the canonical finite Cartier class, read
through restriction of scalars to `ℤ_ℓ`. -/
theorem finiteCartierClass_eq_canonical (Y : Scheme.{u}) (hY : IsUnit (l : Γ(Y, ⊤))) (n : ℕ) :
    finiteCartierClass l Y hY n =
      (geoCartierCanonicalClass (diagonalResidue.{u} l n) (l ^ (n + 1))
          (pow_pos (Fact.out : l.Prime).pos _) (cartierResidue_cast l (n + 1))
          (diagonalImmersion Y) (diagonalImmersion_cartier Y)
          (diagonalSurface_power_unit l Y hY n)).mapExactFunctor
        (diagonalFiniteToPadic l n (diagonalSurface Y)) := by
  unfold finiteCartierClass diagonalExactFunctorExtImage
  rw [reduced_eq_canonical l (n + 1) (Nat.succ_pos n)]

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
  rw [finiteCartierClass_eq_canonical, finiteCartierClass_eq_canonical]
  unfold diagonalFiniteSourcePullback diagonalFiniteLinePullback
  rw [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  exact Ext.mk₀_comp_mapExactFunctor_of_iso (diagonalFiniteToPadic l n (diagonalSurface Y))
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g))
    (upperStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (baseW g))
    (diagonalFiniteToPadic l n (diagonalSurface Y'))
    (upperStarRestrictScalarsIso (diagonalResidueProjection.{u} l n) (baseW g)) _ _ _ _
    (diagonalCanonicalClass_pullback l g geometry hY hY' n)

/-- Forgetting the scalars of a restriction of finite scalars to `ℤ_ℓ` is forgetting the finite
scalars. -/
theorem diagonalForget_map_restrictScalars_map (n : ℕ) {W : Scheme.{u}}
    {M M' : Sheaf (Scheme.ProEt.topology W) (ModuleCat.{u + 1} (diagonalResidue.{u} l n))}
    (k : M ⟶ M') :
    (diagonalForget l W).map
      ((Sheaf.restrictScalars (Scheme.ProEt.topology W)
        (diagonalResidueProjection.{u} l n)).map k) =
      (cartierForget (diagonalResidue.{u} l n) W).map k :=
  rfl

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
  unfold diagonalFiniteSourcePullback diagonalFiniteToPadic
  rw [homEquiv_upperStarRestrictScalarsIso_hom_app_comp, diagonalForget_map_restrictScalars_map]
  exact geoCartierExchange_diagonal_generator (diagonalResidue.{u} l n) g geometry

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
  unfold diagonalFiniteLinePullback diagonalFiniteToPadic
  rw [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    homEquiv_upperStarRestrictScalarsIso_hom_app_comp, diagonalForget_map_restrictScalars_map]
  exact geoCartierLinePullback_root (diagonalResidue.{u} l n) (l ^ (n + 1))
    (pow_pos (Fact.out : l.Prime).pos _) (cartierResidue_cast l (n + 1)) t (baseW g)
    (diagonalSurface_power_unit l Y hY n) (diagonalSurface_power_unit l Y' hY' n)

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
