/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalFiniteCartierPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.ClassLimitPresentation.DiagonalClassLimitPresentation
import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalFiniteCartierEndomorphismDetection

/-! # Levelwise comparisons of normalized root towers

On a fixed level `n`, the reduced integral sources and the root towers of the limit
presentations of the diagonal on `W` and `W'` are identified with the supported finite
constants and the finite Tate lines, normalized by the integral generator and by the roots of
unity (`DiagonalSourceNormalization`, `FiniteRootNormalization`). This file shows:

* a finite Cartier normalization is a normalization of the levels in the sense of
  `diagonalFiniteCycleNormalization` (`finiteCartierNormalization_cycle`);
* a termwise map of reduced integral sources normalized by the integral source pullback is the
  comparison `diagonalFiniteSourcePullback` in these identifications
  (`diagonalSourceTower_level`);
* the comparison `diagonalFiniteLinePullback`, in these identifications, is the inverse image of
  the roots of unity (`diagonalRootTower_level`);
* postcomposition with the finite Cartier class detects endomorphisms of the finite Tate line
  (`finiteCartierClass_comp_mk₀_injective`).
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

attribute [local instance high] diagonalSurfaceSystemsHasExt

variable (l : ℕ) [Fact l.Prime]

/-- Postcomposition with the finite Cartier class of the diagonal, as an `Ext` class, detects
endomorphisms of the finite Tate line. -/
theorem finiteCartierClass_comp_mk₀_injective (Y : Scheme.{u})
    [DiagonalTraceLocalizations l (diagonalSurface Y)] (hY : IsUnit (l : Γ(Y, ⊤))) (n : ℕ) :
    Function.Injective (fun f : (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y)) ⟶
        (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
          (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
            (cartierResidue_cast l (n + 1)) (diagonalSurface Y)) ↦
      (finiteCartierClass l Y hY n).comp (Ext.mk₀ f) (add_zero 2)) := by
  sorry

/-- A finite Cartier normalization of a tower class is a normalization of its levels by the
supported finite constants and the finite Tate lines, with the finite Cartier classes. -/
theorem finiteCartierNormalization_cycle (Y : Scheme.{u})
    [DiagonalTraceLocalizations l (diagonalSurface Y)] (hY : IsUnit (l : Γ(Y, ⊤)))
    (D : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (H : DiagonalSystems l (diagonalSurface Y))
    (roots : H ⋙ diagonalForget l (diagonalSurface Y) ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y) l (Fact.out : l.Prime))
    (xi : Ext (D.E.obj (diagonalIntegralSource Y)) H 2)
    (h : FiniteCartierNormalization l Y hY D H roots xi) :
    diagonalFiniteCycleNormalization (A := DiagonalMod l (diagonalSurface Y))
      (D.E.obj (diagonalIntegralSource Y)) H xi
      (fun n ↦ (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        ((lowerStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n))
          (diagonalImmersion Y)).obj
            (geoCartierConstant (diagonalResidue.{u} l n) (ProjectiveLine Y))))
      (fun n ↦ (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y)))
      (fun n s ↦ DiagonalSourceNormalization l Y D n s)
      (FiniteRootNormalization l Y hY H roots)
      (finiteCartierClass l Y hY) := by
  unfold FiniteCartierNormalization at h
  exact h

/-- A termwise map `σ` of reduced integral sources, normalized by the integral source pullback,
is on level `n` the comparison of the supported finite constants, in all normalized
identifications of the levels with the supported finite constants. -/
theorem diagonalSourceTower_level {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (geometry : BaseSquares g)
    (E : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (E' : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y')))
    (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
          (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g))).obj
        (E.E.obj (diagonalIntegralSource Y)) ⟶ E'.E.obj (diagonalIntegralSource Y'))
    (n : ℕ)
    (hσ : (diagonalScalarAdjunction l (diagonalSurface Y)).unit.app (diagonalIntegralSource Y) ≫
        (diagonalForget l (diagonalSurface Y)).map
          ((E.π n).app (diagonalIntegralSource Y) ≫
          ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
            (baseW g)).homEquiv _ _) (σ.app (op n))) =
      ((upperStarLowerStarAdjunction Ab.{u + 1} (baseW g)).homEquiv _ _)
          (diagonalBoundarySource (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩) ≫
        (lowerStar Ab.{u + 1} (baseW g)).map
          ((diagonalScalarAdjunction l (diagonalSurface Y')).unit.app
              (diagonalIntegralSource Y') ≫
            (diagonalForget l (diagonalSurface Y')).map
              ((E'.π n).app (diagonalIntegralSource Y'))))
    (s : (E.E.obj (diagonalIntegralSource Y)).obj (op n) ≅
      (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        ((lowerStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (diagonalImmersion Y)).obj
          (geoCartierConstant (diagonalResidue.{u} l n) (ProjectiveLine Y))))
    (s' : (E'.E.obj (diagonalIntegralSource Y')).obj (op n) ≅
      (diagonalFiniteToPadic l n (diagonalSurface Y')).obj
        ((lowerStar (ModuleCat.{u + 1} (diagonalResidue.{u} l n)) (diagonalImmersion Y')).obj
          (geoCartierConstant (diagonalResidue.{u} l n) (ProjectiveLine Y'))))
    (hs : DiagonalSourceNormalization l Y E n s)
    (hs' : DiagonalSourceNormalization l Y' E' n s') :
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g)).map s.inv ≫ σ.app (op n) ≫
        s'.hom = diagonalFiniteSourcePullback l g geometry n := by
  sorry

/-- In identifications of the levels of two root towers with the finite Tate lines normalized
by the roots of unity, the comparison of the finite Tate lines is the inverse image of the roots
of unity. -/
theorem diagonalRootTower_level {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (H : DiagonalSystems l (diagonalSurface Y))
    (roots : H ⋙ diagonalForget l (diagonalSurface Y) ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y) l (Fact.out : l.Prime))
    (H' : DiagonalSystems l (diagonalSurface Y'))
    (roots' : H' ⋙ diagonalForget l (diagonalSurface Y') ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y') l (Fact.out : l.Prime))
    (n : ℕ) (τ : Etale.OrdinaryFiniteTwistTransport (diagonalResidue.{u} l n) (l ^ (n + 1))
      (cartierResidue_cast l (n + 1)))
    (t : H.obj (op n) ≅ (diagonalFiniteToPadic l n (diagonalSurface Y)).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y)))
    (t' : H'.obj (op n) ≅ (diagonalFiniteToPadic l n (diagonalSurface Y')).obj
        (geoCartierLine (diagonalResidue.{u} l n) (l ^ (n + 1))
          (cartierResidue_cast l (n + 1)) (diagonalSurface Y')))
    (ht : FiniteRootNormalization l Y hY H roots n t)
    (ht' : FiniteRootNormalization l Y' hY' H' roots' n t') :
    (diagonalForget l (diagonalSurface Y)).map
      (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
        (baseW g)).homEquiv _ _)
          ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g)).map t.hom ≫
            (diagonalFiniteLinePullback l g hY n τ).hom ≫ t'.inv)) =
    roots.hom.app (op n) ≫
      Scheme.proEtaleRootsOfUnityDirectImageMap (baseW g) (l ^ (n + 1)) ≫
      (lowerStar Ab.{u + 1} (baseW g)).map (roots'.inv.app (op n)) := by
  sorry

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
