/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalTowerTraceLimit
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackEndpoints
public import WeilConjectures.AlgebraicGeometry.DiagonalReductionSingleSquare
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalIntegralBoundaryPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullbackCanonicalComparison
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientReference
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Quotient.DiagonalQuotientSourcePullback

/-! # Steps of the base change of the completed diagonal class

Let `g : Y' ⟶ Y` and let `W = ℙ¹_Y ×_Y ℙ¹_Y`, `W' = ℙ¹_{Y'} ×_{Y'} ℙ¹_{Y'}`. A completed diagonal
class `δ` on `W` is characterized (`DiagonalTrace.IsDiagonalLimit`) by an equation
`R(δ) ≫ t = s ≫ Rlim(c)`, where `c` is the tower Cartier–Kummer class, `Rlim` the derived limit
and `s`, `t` the limit cones of the completed source and line. This file states the two steps of
the base change of this characterization along `g`:

* `diagonalCartierClass_towerPullback`: the tower Cartier–Kummer class is natural under the
  termwise inverse image, through the reductions of the pullback of the integral source and
  through the pullback of the roots of unity;
* `diagonalLimitCones_pullback` (in `DiagonalCompletedClassPullbackLimit`): the derived limit
  commutes with inverse image, compatibly with
  the source and line cones.

## Main definitions

* `diagonalLimitSourceCone`, `diagonalLimitTargetCone`: the two cones of the characterization.
* `DiagonalSourceTowerPullback`, `DiagonalRootTowerPullback`: the normalizations of the tower
  comparisons on reduced integral sources and on roots of unity.
* `endpointComposite`: the realization of a completed pullback comparison through the canonical
  comparison of realizations with inverse image and endpoint identifications.

## Implementation details

The normalizations of the completed source and line pullback comparisons are stated inline as
equations with `endpointComposite`, so that their proof terms agree with those of the generic
endpoint lemmas they are passed to.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

-- Hom types are elaborated through `CategoryStruct.toQuiver`, as in the realization files.
attribute [-instance] CategoryTheory.catToReflQuiver
open DiagonalTrace

variable (l : ℕ) [Fact l.Prime]

/-- The termwise inverse image of towers of discrete `ℤ_ℓ`-module sheaves, written on the
functor categories `ℕᵒᵖ ⥤ DiagonalMod l _` underlying the derived limits. -/
abbrev diagonalTowerPull {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S] :
    (ℕᵒᵖ ⥤ DiagonalMod l S) ⥤ (ℕᵒᵖ ⥤ DiagonalMod l X) :=
  (Functor.whiskeringRight ℕᵒᵖ (DiagonalMod l S) (DiagonalMod l X)).obj (diagonalRlimPull l f)

section Cones

variable (Y : Scheme.{u}) [DiagonalTraceLocalizations l (diagonalSurface Y)]

/-- The source cone of the limit characterization of a completed diagonal class: the exact
restriction of the completed supported source, identified with the limit of the reduced integral
sources, followed by the canonical map to the derived limit. -/
def diagonalLimitSourceCone
    (E : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (L : DiagonalRlim (DiagonalMod l (diagonalSurface Y)))
    (s₀ : (diagonalCompletedRestriction l (diagonalSurface Y)).obj
        (diagonalCompletedSource l Y) ≅ limit (E.E.obj (diagonalIntegralSource Y))) :
    (diagonalCompletedUnderlying l (diagonalSurface Y)).obj (diagonalCompletedDomain l Y) ⟶
      L.R.obj ((DerivedCategory.singleFunctor _ 0).obj (E.E.obj (diagonalIntegralSource Y))) :=
  ((diagonalCompletedRestriction l (diagonalSurface Y)).mapDerivedCategorySingleFunctor
      0).hom.app (diagonalCompletedSource l Y) ≫
    (DerivedCategory.singleFunctor _ 0).map s₀.hom ≫
      diagonalOrdinaryRlim L (E.E.obj (diagonalIntegralSource Y))

/-- The target cone of the limit characterization of a completed diagonal class: the exact
restriction of the completed Tate line, identified with the limit of a root tower `H`, followed
by the canonical map to the derived limit, all shifted by two. -/
def diagonalLimitTargetCone
    (H : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y))
    (L : DiagonalRlim (DiagonalMod l (diagonalSurface Y)))
    (t₀ : (diagonalCompletedRestriction l (diagonalSurface Y)).obj
        (Scheme.purTwistZlModule (diagonalSurface Y) l) ≅ limit H) :
    (diagonalCompletedUnderlying l (diagonalSurface Y)).obj (diagonalCompletedCodomain l Y) ⟶
      L.R.obj (((DerivedCategory.singleFunctor _ 0).obj H)⟦(2 : ℤ)⟧) :=
  ((diagonalCompletedUnderlying l (diagonalSurface Y)).commShiftIso (2 : ℤ)).hom.app
      ((DerivedCategory.singleFunctor _ 0).obj
        (Scheme.purTwistZlModule (diagonalSurface Y) l)) ≫
    (shiftFunctor _ (2 : ℤ)).map
      (((diagonalCompletedRestriction l (diagonalSurface Y)).mapDerivedCategorySingleFunctor
          0).hom.app (Scheme.purTwistZlModule (diagonalSurface Y) l) ≫
        (DerivedCategory.singleFunctor _ 0).map t₀.hom ≫ diagonalOrdinaryRlim L H) ≫
    (L.R.commShiftIso (2 : ℤ)).inv.app ((DerivedCategory.singleFunctor _ 0).obj H)

/-- The source comparison of the limit characterization is the source cone followed by the
derived limit of the inverse of the source identification. -/
theorem diagonalSingleLimitComparison_eq
    (E : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (L : DiagonalRlim (DiagonalMod l (diagonalSurface Y)))
    (K : DerivedCategory (ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y)))
    (s₀ : (diagonalCompletedRestriction l (diagonalSurface Y)).obj
        (diagonalCompletedSource l Y) ≅ limit (E.E.obj (diagonalIntegralSource Y)))
    (a : K ≅ (DerivedCategory.singleFunctor _ 0).obj (E.E.obj (diagonalIntegralSource Y))) :
    diagonalSingleLimitComparison (diagonalCompletedRestriction l (diagonalSurface Y)) L
        (diagonalCompletedSource l Y) _ K s₀ a =
      diagonalLimitSourceCone l Y E L s₀ ≫ L.R.map a.inv := by
  simp only [diagonalSingleLimitComparison, diagonalLimitSourceCone, Category.assoc]

/-- The target comparison of the limit characterization is the target cone followed by the
derived limit of the inverse of the Kummer identification. -/
theorem diagonalShiftedSingleLimitComparison_eq
    (H : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y))
    (L : DiagonalRlim (DiagonalMod l (diagonalSurface Y)))
    (K : DerivedCategory (ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y)))
    (t₀ : (diagonalCompletedRestriction l (diagonalSurface Y)).obj
        (Scheme.purTwistZlModule (diagonalSurface Y) l) ≅ limit H)
    (b : K ≅ ((DerivedCategory.singleFunctor _ 0).obj H)⟦(2 : ℤ)⟧) :
    diagonalShiftedSingleLimitComparison (diagonalCompletedRestriction l (diagonalSurface Y)) L
        (Scheme.purTwistZlModule (diagonalSurface Y) l) H K t₀ b =
      diagonalLimitTargetCone l Y H L t₀ ≫ L.R.map b.inv := by
  simp only [diagonalShiftedSingleLimitComparison, diagonalLimitTargetCone, Category.assoc]

end Cones

section Normalizations

/-- A termwise map from the inverse image of the reduced integral sources on `W` to the reduced
integral sources on `W'` is the reduction of the integral source pullback
`diagonalBoundarySource`: on every level, the adjoint transpose of its component, precomposed
with the quotient map and read on underlying sheaves, is the transpose of the integral source
pullback followed by the quotient map on `W'`. -/
def DiagonalSourceTowerPullback {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (geometry : BaseSquares g)
    (E : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (E' : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y')))
    (σ : (diagonalTowerPull l (baseW g)).obj (E.E.obj (diagonalIntegralSource Y)) ⟶
      E'.E.obj (diagonalIntegralSource Y')) : Prop :=
  ∀ n : ℕ,
    (diagonalScalarAdjunction l (diagonalSurface Y)).unit.app (diagonalIntegralSource Y) ≫
      (diagonalForget l (diagonalSurface Y)).map ((E.π n).app (diagonalIntegralSource Y) ≫
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
          (baseW g)).homEquiv _ _) (σ.app (op n))) =
    ((upperStarLowerStarAdjunction Ab.{u + 1} (baseW g)).homEquiv _ _)
        (diagonalBoundarySource (baseW g) (baseP g) ⟨geometry.diagonal_square.symm⟩) ≫
      (lowerStar Ab.{u + 1} (baseW g)).map
        ((diagonalScalarAdjunction l (diagonalSurface Y')).unit.app
            (diagonalIntegralSource Y') ≫
          (diagonalForget l (diagonalSurface Y')).map
            ((E'.π n).app (diagonalIntegralSource Y')))

/-- A termwise map from the inverse image of a root tower `H` on `S` to a root tower `H'` on `X`
is the inverse image of the roots of unity: on every level, the adjoint transpose of its
component, read on underlying sheaves, is the direct-image map of the roots of unity. -/
def DiagonalRootTowerPullback {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S]
    (H : ℕᵒᵖ ⥤ DiagonalMod l S)
    (roots : H ⋙ diagonalForget l S ≅
      Scheme.proEtaleRootsOfUnityTower S l (Fact.out : l.Prime))
    (H' : ℕᵒᵖ ⥤ DiagonalMod l X)
    (roots' : H' ⋙ diagonalForget l X ≅
      Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime))
    (ρ : (diagonalTowerPull l f).obj H ⟶ H') : Prop :=
  ∀ n : ℕ,
    (diagonalForget l S).map
      (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).homEquiv
        _ _) (ρ.app (op n))) =
    roots.hom.app (op n) ≫ Scheme.proEtaleRootsOfUnityDirectImageMap f (l ^ (n + 1)) ≫
      (lowerStar Ab.{u + 1} f).map (roots'.inv.app (op n))

/-- The composite `e(M) ≫ I(s) ≫ u` of a component of a natural isomorphism
`e : F ⋙ G ≅ H ⋙ I` with the images of two endpoint identifications. -/
def endpointComposite {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ C) (I : C ⥤ D) (e : F ⋙ G ≅ H ⋙ I) (M : A)
    {P : C} {Q : D} (s : H.obj M ≅ P) (u : I.obj P ≅ Q) : G.obj (F.obj M) ⟶ Q :=
  e.hom.app M ≫ I.map s.hom ≫ u.hom

/-- The composite `endpointComposite` of isomorphisms is an isomorphism. -/
instance endpointComposite_isIso {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ C) (I : C ⥤ D) (e : F ⋙ G ≅ H ⋙ I) (M : A)
    {P : C} {Q : D} (s : H.obj M ≅ P) (u : I.obj P ≅ Q) :
    IsIso (endpointComposite F G H I e M s u) := by
  unfold endpointComposite
  infer_instance

end Normalizations

section Steps

variable {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
  [DiagonalTraceLocalizations l (diagonalSurface Y)]
  [DiagonalTraceLocalizations l (diagonalSurface Y')]

/-- The tower Cartier–Kummer class of the diagonal is natural under the termwise inverse image
along `baseW g`: there are termwise comparisons `σ` of the reduced integral sources and `ρ` of the
root towers, normalized by the integral source pullback and by the roots of unity, under which
the inverse image of the class `c` of `W` is the class `c'` of `W'`. -/
theorem diagonalCartierClass_towerPullback (geometry : BaseSquares g)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (H : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y))
    (roots : H ⋙ diagonalForget l (diagonalSurface Y) ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y) l (Fact.out : l.Prime))
    (a : D.T.obj ((DerivedCategory.singleFunctor _ 0).obj (diagonalIntegralSource Y)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (D.ordinary.E.obj (diagonalIntegralSource Y)))
    (b : D.T.obj (((DerivedCategory.singleFunctor _ 0).obj
      (diagonalComparisonUnits Y))⟦(1 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor _ 0).obj H)⟦(2 : ℤ)⟧)
    (c : Ext (D.ordinary.E.obj (diagonalIntegralSource Y)) H 2)
    (ha : a.hom = diagonalDerivedSingleCounit l
      (diagonalScalarExtension l (diagonalSurface Y)) D (diagonalIntegralSource Y))
    (hc : c.hom = a.inv ≫ D.T.map (diagonalIntegralBoundary Y).hom ≫ b.hom)
    (hfin : FiniteCartierNormalization l Y hY D.ordinary H roots c)
    (H' : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y'))
    (roots' : H' ⋙ diagonalForget l (diagonalSurface Y') ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y') l (Fact.out : l.Prime))
    (a' : D'.T.obj ((DerivedCategory.singleFunctor _ 0).obj (diagonalIntegralSource Y')) ≅
      (DerivedCategory.singleFunctor _ 0).obj (D'.ordinary.E.obj (diagonalIntegralSource Y')))
    (b' : D'.T.obj (((DerivedCategory.singleFunctor _ 0).obj
      (diagonalComparisonUnits Y'))⟦(1 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor _ 0).obj H')⟦(2 : ℤ)⟧)
    (c' : Ext (D'.ordinary.E.obj (diagonalIntegralSource Y')) H' 2)
    (ha' : a'.hom = diagonalDerivedSingleCounit l
      (diagonalScalarExtension l (diagonalSurface Y')) D' (diagonalIntegralSource Y'))
    (hc' : c'.hom = a'.inv ≫ D'.T.map (diagonalIntegralBoundary Y').hom ≫ b'.hom)
    (hfin' : FiniteCartierNormalization l Y' hY' D'.ordinary H' roots' c') :
    ∃ (σ : (diagonalTowerPull l (baseW g)).obj
          (D.ordinary.E.obj (diagonalIntegralSource Y)) ⟶
        D'.ordinary.E.obj (diagonalIntegralSource Y'))
      (ρ : (diagonalTowerPull l (baseW g)).obj H ⟶ H'),
      DiagonalSourceTowerPullback l g geometry D.ordinary D'.ordinary σ ∧
      DiagonalRootTowerPullback l (baseW g) H roots H' roots' ρ ∧
      (Ext.mk₀ σ).comp c' (zero_add 2) =
        (c.mapExactFunctor (diagonalTowerPull l (baseW g))).comp (Ext.mk₀ ρ)
          (add_zero 2) := by
  sorry

end Steps

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
