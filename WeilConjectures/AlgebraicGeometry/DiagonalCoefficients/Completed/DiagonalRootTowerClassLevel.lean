/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.ClassLimitPresentation.DiagonalClassLimitPresentation
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackEndpoints
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalRootTowerLevel
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalRootTowerExtAlgebra

/-! # Levels of a natural tower class

If the tower Cartier–Kummer classes of two limit presentations of the diagonal are related under
the termwise inverse image by termwise maps `σ` and `ρ`, then so are, on every level, the levels
of their `Ext` classes (`diagonalTowerClass_level_of_classEquation`).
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

/-- If the tower classes of two limit presentations of the diagonal are related under the
termwise inverse image by `σ` and `ρ`, then on every level `n` the inverse image of the level of
the first class, followed by `ρ(n)`, is `σ(n)` followed by the level of the second class. -/
theorem diagonalTowerClass_level_of_classEquation {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (d : ClassLimitPresentation l Y hY D) (d' : ClassLimitPresentation l Y' hY' D')
    (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj
          (D.ordinary.E.obj (diagonalIntegralSource Y)) ⟶
        D'.ordinary.E.obj (diagonalIntegralSource Y'))
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj d.H ⟶ d'.H)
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
    ((d.levelClass n).mapExactFunctor (diagonalRlimPull l (baseW g))).comp
        (Ext.mk₀ (ρ.app (op n))) (add_zero 2) =
      (Ext.mk₀ (σ.app (op n))).comp (d'.levelClass n) (zero_add 2) :=
  Ext.mapExactFunctor_evaluation_comp_mk₀_of_tower (extA := diagonalSurfaceTowerHasExt l Y)
    (extB := diagonalSurfaceTowerHasExt l Y') (diagonalRlimPull l (baseW g)) d.extClass
    d'.extClass σ ρ
    (by rw [d.extClass_hom, d'.extClass_hom]; exact hclass) n

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
