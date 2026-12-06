/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.ClassLimitPresentation.DiagonalClassLimitPresentation
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackEndpoints
public import WeilConjectures.AlgebraicGeometry.DiagonalReductionSingleSquare
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.DiagonalIntegralBoundaryPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullbackCanonicalComparison
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientReference
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientSourcePullback
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Quotient.DiagonalQuotientSourcePullback
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerClass
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackTowerRoots

/-! # Steps of the base change of the completed diagonal class

Let `g : Y' ⟶ Y` and let `W = ℙ¹_Y ×_Y ℙ¹_Y`, `W' = ℙ¹_{Y'} ×_{Y'} ℙ¹_{Y'}`. A completed diagonal
class `δ` on `W` is characterized (`DiagonalTrace.IsDiagonalLimit`, presented by
`DiagonalTrace.ClassLimitPresentation`) by an equation `R(δ) ≫ t = s ≫ Rlim(θ)`, where `θ` is the
tower Cartier–Kummer class, `Rlim` the derived limit and `s`, `t` the limit cones of the completed
source and line. This file states the first step of the base change of this characterization
along `g`, `diagonalCartierClass_towerPullback`: the tower Cartier–Kummer class is natural under
the termwise inverse image, through the reductions of the pullback of the integral source and
through the pullback of the roots of unity. The second step, the commutation of the derived limit
with inverse image, is `diagonalLimitCones_pullback` in `DiagonalCompletedClassPullbackLimit`.

## Main definitions

* `diagonalSingleLimitCone`, `diagonalShiftedSingleLimitCone`: the cones of a limit
  characterization, for an arbitrary exact functor.
* `DiagonalTrace.ClassLimitPresentation.towerClass`: the derived tower Cartier–Kummer class.
* `DiagonalSourceTowerPullback`, `DiagonalRootTowerPullback`: the normalizations of the tower
  comparisons on reduced integral sources and on roots of unity.
* `endpointComposite`: the realization of a completed pullback comparison through the canonical
  comparison of realizations with inverse image and endpoint identifications.

## Implementation details

The cones are stated for an arbitrary exact functor and all identities between them are proved
in that generality: the kernel then checks the identities at the concrete categories only as
instances, which keeps the memory needed by the downstream files low. For the same reason the
tower class is phrased through the presentation `ClassLimitPresentation`, which never mentions
its `Ext` class.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u v w a b
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

open DiagonalTrace

variable (l : ℕ) [Fact l.Prime]

section Cones

/-- The derived cone of an ordinary limit through an exact functor `F`: the comparison of the
derived functor of `F` with single complexes, the identification `s` of `F(P)` with the limit of
the tower `H`, and the canonical map from the limit to the derived limit. -/
def _root_.AlgebraicGeometry.ProEtale.diagonalSingleLimitCone
    {A : Type a} [Category.{v} A] [Abelian A]
    {B : Type b} [Category.{u} B] [Abelian B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
    [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B)] [HasLimitsOfShape ℕᵒᵖ B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (L : DiagonalRlim B) (P : A) (H : ℕᵒᵖ ⥤ B) (s : F.obj P ≅ limit H) :
    F.mapDerivedCategory.obj ((DerivedCategory.singleFunctor _ 0).obj P) ⟶
      L.R.obj ((DerivedCategory.singleFunctor _ 0).obj H) :=
  (F.mapDerivedCategorySingleFunctor 0).hom.app P ≫
    (DerivedCategory.singleFunctor _ 0).map s.hom ≫ diagonalOrdinaryRlim L H

/-- The shift by two of `diagonalSingleLimitCone`, through the shift compatibilities of the
derived functor of `F` and of the derived limit. -/
def _root_.AlgebraicGeometry.ProEtale.diagonalShiftedSingleLimitCone
    {A : Type a} [Category.{v} A] [Abelian A]
    {B : Type b} [Category.{u} B] [Abelian B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
    [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B)] [HasLimitsOfShape ℕᵒᵖ B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (L : DiagonalRlim B) (P : A) (H : ℕᵒᵖ ⥤ B) (s : F.obj P ≅ limit H) :
    F.mapDerivedCategory.obj (((DerivedCategory.singleFunctor _ 0).obj P)⟦(2 : ℤ)⟧) ⟶
      L.R.obj (((DerivedCategory.singleFunctor _ 0).obj H)⟦(2 : ℤ)⟧) :=
  shiftedComparison F.mapDerivedCategory L.R (diagonalSingleLimitCone F L P H s) 2

/-- The source comparison of a limit characterization is its cone followed by the derived limit
of the inverse of the source identification. -/
theorem _root_.AlgebraicGeometry.ProEtale.diagonalSingleLimitComparison_eq_cone
    {A : Type a} [Category.{v} A] [Abelian A]
    {B : Type b} [Category.{u} B] [Abelian B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
    [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B)] [HasLimitsOfShape ℕᵒᵖ B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (L : DiagonalRlim B) (P : A) (H : ℕᵒᵖ ⥤ B) (K : DerivedCategory (ℕᵒᵖ ⥤ B))
    (s : F.obj P ≅ limit H) (a : K ≅ (DerivedCategory.singleFunctor _ 0).obj H) :
    diagonalSingleLimitComparison F L P H K s a =
      diagonalSingleLimitCone F L P H s ≫ L.R.map a.inv := by
  simp only [diagonalSingleLimitComparison, diagonalSingleLimitCone, Category.assoc]

/-- The shifted target comparison of a limit characterization is its shifted cone followed by
the derived limit of the inverse of the target identification. -/
theorem _root_.AlgebraicGeometry.ProEtale.diagonalShiftedSingleLimitComparison_eq_cone
    {A : Type a} [Category.{v} A] [Abelian A]
    {B : Type b} [Category.{u} B] [Abelian B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
    [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B)] [HasLimitsOfShape ℕᵒᵖ B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (L : DiagonalRlim B) (P : A) (H : ℕᵒᵖ ⥤ B) (K : DerivedCategory (ℕᵒᵖ ⥤ B))
    (s : F.obj P ≅ limit H) (a : K ≅ ((DerivedCategory.singleFunctor _ 0).obj H)⟦(2 : ℤ)⟧) :
    diagonalShiftedSingleLimitComparison F L P H K s a =
      diagonalShiftedSingleLimitCone F L P H s ≫ L.R.map a.inv := by
  simp only [diagonalShiftedSingleLimitComparison, diagonalShiftedSingleLimitCone,
    shiftedComparison, diagonalSingleLimitCone, Category.assoc]

/-- A characterizing equation `R(δ) ≫ target = source ≫ J(f)`, where `source` and `target` end
with the inverses of identifications `a`, `b`, is equivalent to `R(δ) ≫ t = s ≫ J(θ)` for the
conjugate `θ = a⁻¹ ≫ f ≫ b` of `f`. -/
theorem comp_map_eq_iff_of_conj {C D E : Type*} [Category C] [Category D] [Category E]
    (R : C ⥤ D) (J : E ⥤ D) {P Q : C} {K₁ K₂ V W : E} (δ : P ⟶ Q) (f : K₁ ⟶ K₂)
    (a : K₁ ≅ V) (b : K₂ ≅ W) (θ : V ⟶ W) (s : R.obj P ⟶ J.obj V) (t : R.obj Q ⟶ J.obj W)
    (source : R.obj P ⟶ J.obj K₁) (target : R.obj Q ⟶ J.obj K₂)
    (hs : source = s ≫ J.map a.inv) (ht : target = t ≫ J.map b.inv)
    (hθ : θ = a.inv ≫ f ≫ b.hom) :
    R.map δ ≫ target = source ≫ J.map f ↔ R.map δ ≫ t = s ≫ J.map θ := by
  subst hs ht hθ
  constructor
  · intro h
    have h' := h =≫ J.map b.hom
    simp only [Category.assoc, ← J.map_comp, Iso.inv_hom_id, J.map_id, Category.comp_id] at h'
    rw [h']
  · intro h
    rw [← Category.assoc, h]
    simp only [Category.assoc, ← J.map_comp, Iso.hom_inv_id, Category.comp_id]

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
    (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj
        (E.E.obj (diagonalIntegralSource Y)) ⟶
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
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l f)).obj H ⟶ H') : Prop :=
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

/-- The derived tower Cartier–Kummer class of a limit presentation: the image of the Kummer
boundary of the diagonal under the derived reduction, read through the source and target
identifications. -/
def _root_.AlgebraicGeometry.ProEtale.DiagonalTrace.ClassLimitPresentation.towerClass
    {Y : Scheme.{u}} [DiagonalTraceLocalizations l (diagonalSurface Y)]
    {hY : IsUnit (l : Γ(Y, ⊤))}
    {D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y))}
    (d : ClassLimitPresentation l Y hY D) :=
  d.a.homCongr d.b (D.T.map (diagonalIntegralBoundary Y).hom)

/-- The tower Cartier–Kummer class of the diagonal is natural under the termwise inverse image
along `baseW g`: for limit presentations `d`, `d'` of `Y`, `Y'`, there are termwise comparisons
`σ` of the reduced integral sources and `ρ` of the root towers, normalized by the integral source
pullback and by the roots of unity, under which the inverse image of the tower class of `d` is
the tower class of `d'`. -/
theorem diagonalCartierClass_towerPullback (geometry : BaseSquares g)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (d : ClassLimitPresentation l Y hY D) (d' : ClassLimitPresentation l Y' hY' D') :
    ∃ (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj
          (D.ordinary.E.obj (diagonalIntegralSource Y)) ⟶
        D'.ordinary.E.obj (diagonalIntegralSource Y'))
      (ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj d.H ⟶ d'.H),
      DiagonalSourceTowerPullback l g geometry D.ordinary D'.ordinary σ ∧
      DiagonalRootTowerPullback l (baseW g) d.H d.roots d'.H d'.roots ρ ∧
      ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
          (diagonalRlimPull l (baseW g))).mapDerivedCategory.map d.towerClass ≫
          (((Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
            ((DerivedCategory.singleFunctor _ 0).obj d.H) ≫
          (((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategorySingleFunctor 0).hom.app d.H ≫
            (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧') =
        (((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategorySingleFunctor 0).hom.app
            (D.ordinary.E.obj (diagonalIntegralSource Y))) ≫
          (DerivedCategory.singleFunctor _ 0).map σ) ≫ d'.towerClass := by
  obtain ⟨σ, ρ, hσ, hcl⟩ := diagonalTowerClass_pullback_exists l g geometry hY hY' D D' d d'
  exact ⟨σ, ρ, hσ,
    diagonalRootTower_of_classEquation l g geometry hY hY' D D' d d' σ ρ hσ hcl, hcl⟩

end Steps

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
