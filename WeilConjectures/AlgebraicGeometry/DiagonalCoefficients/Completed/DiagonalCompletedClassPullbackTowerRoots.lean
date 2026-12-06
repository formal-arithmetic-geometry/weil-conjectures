/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.ClassLimitPresentation.DiagonalClassLimitPresentation
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalIntegralBoundaryPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackEndpoints
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalRootTowerClassLevel
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalRootTowerExtAlgebra
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalRootTowerLevel

/-! # The root comparison of a natural tower class

If the tower Cartier–Kummer classes of two limit presentations are related under the termwise
inverse image by the reduced integral source pullback `σ` and a comparison `ρ` of root towers,
then `ρ` is the inverse image of the roots of unity (`diagonalRootTower_of_classEquation`): on
every level, both tower classes are the finite Cartier classes of the diagonal, which are natural
under inverse image and detect endomorphisms of their roots line.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
attribute [local instance 20000] AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.ab
  AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.mod
  AlgebraicGeometry.ProEtale.DiagonalTraceLocalizations.systems

attribute [-instance] CategoryTheory.ConstantScalarRestriction.ringPreadditive
  CategoryTheory.ConstantScalarRestriction.fixedPreadditive
  CategoryTheory.ConstantScalarRestriction.ringZeroMorphisms
  CategoryTheory.ConstantScalarRestriction.fixedZeroMorphisms

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

open DiagonalTrace

attribute [local instance 20000] diagonalSurfaceTowerHasExt

variable (l : ℕ) [Fact l.Prime]


/-- A comparison `ρ` of root towers relating the tower classes of two limit presentations under
the termwise inverse image, together with the normalized reduced integral source pullback `σ`,
is the inverse image of the roots of unity on every level. -/
theorem diagonalRootTower_of_classEquation {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (geometry : BaseSquares g)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (d : ClassLimitPresentation l Y hY D) (d' : ClassLimitPresentation l Y' hY' D')
    (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj
          (D.ordinary.E.obj (diagonalIntegralSource Y)) ⟶
        D'.ordinary.E.obj (diagonalIntegralSource Y'))
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj d.H ⟶ d'.H)
    (hσ : ∀ n : ℕ,
        (diagonalScalarAdjunction l (diagonalSurface Y)).unit.app (diagonalIntegralSource Y) ≫
          (diagonalForget l (diagonalSurface Y)).map
            ((D.ordinary.π n).app (diagonalIntegralSource Y) ≫
            ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
              (baseW g)).homEquiv _ _) (σ.app (op n))) =
        ((upperStarLowerStarAdjunction Ab.{u + 1} (baseW g)).homEquiv _ _)
            (diagonalBoundarySource (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩) ≫
          (lowerStar Ab.{u + 1} (baseW g)).map
            ((diagonalScalarAdjunction l (diagonalSurface Y')).unit.app
                (diagonalIntegralSource Y') ≫
              (diagonalForget l (diagonalSurface Y')).map
                ((D'.ordinary.π n).app (diagonalIntegralSource Y'))))
    (hclass : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
          (diagonalRlimPull l (baseW g))).mapDerivedCategory.map
            (d.a.inv ≫ D.T.map (diagonalIntegralBoundary Y).hom ≫ d.b.hom) ≫
          (((Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
            ((DerivedCategory.singleFunctor _ 0).obj d.H) ≫
          (((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategorySingleFunctor 0).hom.app d.H ≫
            (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧') =
        (((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategorySingleFunctor 0).hom.app
            (D.ordinary.E.obj (diagonalIntegralSource Y))) ≫
          (DerivedCategory.singleFunctor _ 0).map σ) ≫
          (d'.a.inv ≫ D'.T.map (diagonalIntegralBoundary Y').hom ≫ d'.b.hom)) (n : ℕ) :
    (diagonalForget l (diagonalSurface Y)).map
      (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
        (baseW g)).homEquiv _ _) (ρ.app (op n))) =
    d.roots.hom.app (op n) ≫
      Scheme.proEtaleRootsOfUnityDirectImageMap (baseW g) (l ^ (n + 1)) ≫
      (lowerStar Ab.{u + 1} (baseW g)).map (d'.roots.inv.app (op n)) := by
  exact Ext.of_comp_mk₀_of_natural (diagonalRlimPull l (baseW g)) _ _ _ _ _ _ _ _
    (d.finiteLevel n) (d'.finiteLevel n) (σ.app (op n)) (ρ.app (op n))
    (diagonalTowerClass_level_of_classEquation l g hY hY' D D' d d' σ ρ hclass n)
    (diagonalFiniteSourcePullback l g geometry n)
    (he := diagonalFiniteSourcePullback_isIso l g geometry hY hY' n)
    (diagonalFiniteLinePullback l g hY n (diagonalFiniteLineTransport l n))
    (diagonalSourceTower_level l g geometry D.ordinary D'.ordinary σ n (hσ n))
    (diagonalFiniteCartierClass_pullback l g geometry hY hY' n)
    (finiteCartierClass_comp_mk₀_injective l Y' hY' n)
    (fun r ↦ (diagonalForget l (diagonalSurface Y)).map
      (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
        (baseW g)).homEquiv _ _) r) =
      d.roots.hom.app (op n) ≫
        Scheme.proEtaleRootsOfUnityDirectImageMap (baseW g) (l ^ (n + 1)) ≫
        (lowerStar Ab.{u + 1} (baseW g)).map (d'.roots.inv.app (op n)))
    (diagonalRootTower_level l g hY hY' d.H d.roots d'.H d'.roots n
      (diagonalFiniteLineTransport l n))

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
