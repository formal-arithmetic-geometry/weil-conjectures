/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.ClassLimitPresentation.DiagonalClassLimitPresentation
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalIntegralBoundaryPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.DiagonalNormalizedReductionSingleSquare
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerReduction
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerOrdinary
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerSourceNorm
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerPaste

/-! # Naturality of the tower Cartier–Kummer class under inverse image

The derived reduction of the integral sheaves on `W = ℙ¹_Y ×_Y ℙ¹_Y` commutes with inverse image
along `baseW g`, and the integral Kummer boundary of the diagonal is natural. Hence the tower
class of a limit presentation is natural under the termwise inverse image, for the reduction `σ`
of the integral source pullback and for the comparison `ρ` of root towers read off from the
target identifications (`diagonalTowerClass_pullback_exists`).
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

/-- The diagonal of `ℙ¹_{Y'}` is the base change of the diagonal of `ℙ¹_Y`. -/
theorem baseSquares_diagonal_isPullback {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (b : BaseSquares g) :
    IsPullback (baseP g) (diagonalImmersion Y') (diagonalImmersion Y) (baseW g) := by
  have hp := ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) g
  refine IsPullback.mk' b.diagonal_square.symm ?_ ?_
  · intro T a a' _ h
    exact (cancel_mono (diagonalImmersion Y')).mp h
  · intro T a d h
    have h₁ : (d ≫ pullback.fst _ _) ≫ baseP g = a := by
      have hh := h =≫ pullback.fst (ProjectiveLine Y ↘ Y) (ProjectiveLine Y ↘ Y)
      simpa [diagonalImmersion, baseW, Category.assoc] using hh.symm
    have h₂ : (d ≫ pullback.snd _ _) ≫ baseP g = a := by
      have hh := h =≫ pullback.snd (ProjectiveLine Y ↘ Y) (ProjectiveLine Y ↘ Y)
      simpa [diagonalImmersion, baseW, Category.assoc] using hh.symm
    have hd : d ≫ pullback.fst _ _ = d ≫ pullback.snd _ _ := by
      apply hp.hom_ext
      · exact h₁.trans h₂.symm
      · simp only [Category.assoc, pullback.condition]
    refine ⟨d ≫ pullback.fst _ _, h₁, ?_⟩
    apply pullback.hom_ext
    · simp [diagonalImmersion, Category.assoc]
    · simpa [diagonalImmersion, Category.assoc] using hd

variable (l : ℕ) [Fact l.Prime]

/-- The tower class `a⁻¹ ≫ T(∂) ≫ b` of a limit presentation is natural under the termwise
inverse image along `baseW g`, for the reduction `σ` of the integral source pullback, which is
normalized by the integral source pullback, and for some comparison `ρ` of the root towers. -/
theorem diagonalTowerClass_pullback_exists {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (geometry : BaseSquares g)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (d : ClassLimitPresentation l Y hY D) (d' : ClassLimitPresentation l Y' hY' D') :
    ∃ (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj
          (D.ordinary.E.obj (diagonalIntegralSource Y)) ⟶
        D'.ordinary.E.obj (diagonalIntegralSource Y'))
      (ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj d.H ⟶ d'.H),
      (∀ n : ℕ,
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
                ((D'.ordinary.π n).app (diagonalIntegralSource Y')))) ∧
      ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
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
          (d'.a.inv ≫ D'.T.map (diagonalIntegralBoundary Y').hom ≫ d'.b.hom) := by
  have sq := baseSquares_diagonal_isPullback g geometry
  have hbd := (diagonalIntegralBoundary_pullback (baseW g) (baseP g) sq).2
  obtain ⟨q, hq⟩ := diagonalDerivedReduction_upperStar_comparison l (baseW g) D D'
    (DiagonalReductionPresentation.comparison (diagonalAbPull (baseW g))
      (diagonalRlimPull l (baseW g)) D.ordinary D'.ordinary (diagonalScalarPullIso l (baseW g)))
  have hS := diagonalReduction_normalized_single_square (A := DiagonalAb (diagonalSurface Y))
    (B := DiagonalMod l (diagonalSurface Y)) (C := DiagonalAb (diagonalSurface Y'))
    (D := DiagonalMod l (diagonalSurface Y')) l _ _ (diagonalAbPull (baseW g))
    (diagonalRlimPull l (baseW g)) D D'
    (DiagonalReductionPresentation.comparison (diagonalAbPull (baseW g))
      (diagonalRlimPull l (baseW g)) D.ordinary D'.ordinary (diagonalScalarPullIso l (baseW g)))
    q (diagonalIntegralSource Y) (hq _) (diagonalIntegralSource Y')
    (diagonalBoundarySource (baseW g) (baseP g) sq.toCommSq) d.a d'.a d.a_normalization
    d'.a_normalization
  have hδ := ext_mapExactFunctor_square (C := DiagonalAb (diagonalSurface Y))
    (D := DiagonalAb (diagonalSurface Y')) (diagonalAbPull (baseW g))
    (diagonalIntegralBoundary Y) (diagonalIntegralBoundary Y')
    (diagonalBoundarySource (baseW g) (baseP g) sq.toCommSq)
    (diagonalBoundaryUnits (Y := Y) (Y' := Y') (baseW g)) hbd
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
      (diagonalRlimPull l (baseW g))).obj d.H ⟶ d'.H,
      (((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (diagonalRlimPull l (baseW g))).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj d.H) ≫
      (((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (diagonalRlimPull l (baseW g))).mapDerivedCategorySingleFunctor 0).hom.app d.H ≫
        (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧') =
        (((Functor.whiskeringRight ℕᵒᵖ (DiagonalMod l (diagonalSurface Y))
          (DiagonalMod l (diagonalSurface Y'))).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategory.map d.b.inv ≫ q.hom.app _ ≫
          D'.T.map (((diagonalAbPull (baseW g)).mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app
              ((DerivedCategory.singleFunctor _ 0).obj (diagonalComparisonUnits Y)) ≫
            (((diagonalAbPull (baseW g)).mapDerivedCategorySingleFunctor 0).hom.app
                (diagonalComparisonUnits Y) ≫
              (DerivedCategory.singleFunctor _ 0).map
                (diagonalBoundaryUnits (Y := Y) (Y' := Y') (baseW g)))⟦(1 : ℤ)⟧') ≫ d'.b.hom)
    := by
    obtain ⟨ψ, hψ⟩ := (shiftFunctor _ (2 : ℤ)).map_surjective
      (inv ((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (diagonalRlimPull l (baseW g))).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj d.H) ≫
      ((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (diagonalRlimPull l (baseW g))).mapDerivedCategorySingleFunctor 0).hom.app d.H)⟦(2 : ℤ)⟧') ≫
            (((Functor.whiskeringRight ℕᵒᵖ (DiagonalMod l (diagonalSurface Y))
              (DiagonalMod l (diagonalSurface Y'))).obj
                (diagonalRlimPull l (baseW g))).mapDerivedCategory.map d.b.inv ≫ q.hom.app _ ≫
              D'.T.map (((diagonalAbPull (baseW g)).mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app
                  ((DerivedCategory.singleFunctor _ 0).obj (diagonalComparisonUnits Y)) ≫
                (((diagonalAbPull (baseW g)).mapDerivedCategorySingleFunctor 0).hom.app
                    (diagonalComparisonUnits Y) ≫
                  (DerivedCategory.singleFunctor _ 0).map
                    (diagonalBoundaryUnits (Y := Y) (Y' := Y') (baseW g)))⟦(1 : ℤ)⟧') ≫ d'.b.hom)
        )
    obtain ⟨ρ, hρ⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective ψ
    refine ⟨ρ, ?_⟩
    rw [Functor.map_comp, hρ, hψ, ← Category.assoc]
    exact IsIso.hom_inv_id_assoc _ _
  refine ⟨(DiagonalReductionPresentation.comparison (diagonalAbPull (baseW g))
      (diagonalRlimPull l (baseW g)) D.ordinary D'.ordinary
      (diagonalScalarPullIso l (baseW g))).hom.app (diagonalIntegralSource Y) ≫
      D'.ordinary.E.map (diagonalBoundarySource (baseW g) (baseP g) sq.toCommSq), ρ,
    fun n ↦ ?_, ?_⟩
  · exact comparison_reduction_normalization l (baseW g) D.ordinary D'.ordinary
      (diagonalIntegralSource Y) (diagonalIntegralSource Y')
      (diagonalBoundarySource (baseW g) (baseP g) sq.toCommSq) n
  · have hP := transportedClass_paste D.T D'.T
      (diagonalAbPull (baseW g)).mapDerivedCategory _ q.hom (diagonalIntegralBoundary Y).hom
      (diagonalIntegralBoundary Y').hom d.a d.b d'.a d'.b _ _ hδ _ hS
    refine Eq.trans ?_ (hP.trans ?_)
    · congr 1
    · rfl

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
