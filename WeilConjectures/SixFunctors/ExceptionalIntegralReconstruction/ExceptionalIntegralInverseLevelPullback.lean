/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelRepresentative
import all WeilConjectures.CategoryTheory.DerivedExactSquareComposition
import WeilConjectures.Tactic.TransportExact

/-!
# The pullback constituents of the level realization on representatives

The level inverse image of a derived image, the intrinsic derived pullback square and the counit
of the intrinsic equivalence after pullback are computed on the image of a cochain complex, as
constituents of `derivedInverseLevelNat`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace CategoryTheory.Equivalence

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- The counit of `e.mapDerivedCategory`, followed by an exact functor, through
representatives. -/
theorem map_mapDerivedCategory_counitIso_hom_app_rep (e : C ≌ D) [e.functor.Additive]
    [e.inverse.Additive] {D' : Type*} [Category D'] [Abelian D'] [HasDerivedCategory D']
    (H : D ⥤ D') [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {O : DerivedCategory D} {K : CochainComplex D ℤ} (c : O ⟶ DerivedCategory.Q.obj K) :
    H.mapDerivedCategory.map (e.mapDerivedCategory.counitIso.hom.app O) ≫
      H.mapDerivedCategory.map c ≫ H.mapDerivedCategoryFactors.hom.app K =
    H.mapDerivedCategory.map (e.functor.mapDerivedCategory.map
        (e.inverse.mapDerivedCategory.map c ≫ e.inverse.mapDerivedCategoryFactors.hom.app K) ≫
        e.functor.mapDerivedCategoryFactors.hom.app ((e.inverse.mapHomologicalComplex _).obj K)) ≫
      H.mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map ((H.mapHomologicalComplex _).map
        ((NatTrans.mapHomologicalComplex e.counit (.up ℤ)).app K)) := by
  have hn := e.mapDerivedCategory.counitIso.hom.naturality c
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [← Functor.map_comp_assoc, ← hn, Functor.map_comp, Category.assoc,
    mapDerivedCategory_counitIso_hom_app_Q]
  simp only [Functor.map_comp, Category.assoc]
  erw [H.mapDerivedCategoryFactors.hom.naturality]
  rfl

end CategoryTheory.Equivalence

namespace CategoryTheory.Functor

variable {A B B' E : Type*} [Category A] [Category B] [Category B'] [Category E]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory B'] [HasDerivedCategory E]
  {F₁ : A ⥤ B} {F₂ : B ⥤ E} {G₁ : A ⥤ B'} {G₂ : B' ⥤ E}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]

/-- The square `mapDerivedCategorySquareIso e`, through representatives. -/
theorem mapDerivedCategorySquareIso_hom_app_rep (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) {O : DerivedCategory A}
    {K : CochainComplex A ℤ} (c : O ⟶ DerivedCategory.Q.obj K) :
    (mapDerivedCategorySquareIso e).hom.app O ≫
      G₂.mapDerivedCategory.map (G₁.mapDerivedCategory.map c ≫
        G₁.mapDerivedCategoryFactors.hom.app K) ≫
      G₂.mapDerivedCategoryFactors.hom.app ((G₁.mapHomologicalComplex _).obj K) =
    F₂.mapDerivedCategory.map (F₁.mapDerivedCategory.map c ≫
        F₁.mapDerivedCategoryFactors.hom.app K) ≫
      F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex _).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K) := by
  have hn := (mapDerivedCategorySquareIso e).hom.naturality c
  dsimp only [Functor.comp_map] at hn
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% hn, exactSquare_fac, Functor.map_comp,
    Category.assoc]

end CategoryTheory.Functor

namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

attribute [local implicit_reducible] coefficientSequenceHasDerived

section Representatives

variable {T S : Scheme.{u}} (g : T ⟶ S)
  {P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g}
  {PS : ExceptionalProEvaluation S (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PT : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (PD : SheafOfModules.CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
    (J := ProEt.topology S) (K := ProEt.topology T) _ _ _ _ _ P PS PT)
  (n : ℕ) (X : CochainComplex (coefficientSequenceModules l E S) ℤ)

private theorem repNoOuter {C : Type*} [Category C] {A B At Bt Z₁ Z W₁ W : C} {ηO : A ⟶ B}
    {ηQ : At ⟶ Bt} {Fc : A ⟶ At} {Gc : B ⟶ Bt} {u₁ : Bt ⟶ Z₁} {u₂ : Z₁ ⟶ Z} {v₁ : At ⟶ W₁}
    {v₂ : W₁ ⟶ W} {m : W ⟶ Z} {can : A ⟶ W} {can' : B ⟶ Z}
    (hn : Fc ≫ ηQ = ηO ≫ Gc) (hrep : ηQ ≫ u₁ ≫ u₂ = v₁ ≫ v₂ ≫ m)
    (hcan : can = Fc ≫ v₁ ≫ v₂) (hcan' : can' = Gc ≫ u₁ ≫ u₂) :
    ηO ≫ can' = can ≫ m := by
  rw [hcan, hcan', ← reassoc_of% hn, hrep]
  simp only [Category.assoc]

/-- The image of a complex under the underlying functor of a factorization through
`DerivedCategory.Q`. -/
private abbrev objOfFactors {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] {F : DerivedCategory C ⥤ DerivedCategory D}
    {f : C ⥤ D} [f.Additive]
    (_φ : DerivedCategory.Q ⋙ F ≅ f.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (K : CochainComplex C ℤ) : CochainComplex D ℤ :=
  (f.mapHomologicalComplex (.up ℤ)).obj K

private theorem step₅ :
    (integralExceptionalProLevelInverse l E g P n (PD.level n)).hom.app
        ((PS.evaluation n).obj ((coordinates l E S).functor.obj (DerivedCategory.Q.obj X))) ≫
      canUpS =
    canLevT ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
      (integralExceptionalProInverse l E g P n).inv (.up ℤ)).app
        (objOfFactors (PS.evaluationFactors n)
          (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X))) := by
  refine repNoOuter ((integralExceptionalProLevelInverse l E g P n (PD.level n)).hom.naturality
      ((PS.evaluation n).map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
        (PS.evaluationFactors n).hom.app _))
    (integralExceptionalProLevelInverse_hom_app_Q l E g P n (PD.level n) _) ?_ ?_
  · simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  · simp only [Functor.comp_map, Functor.map_comp, Category.assoc]

private theorem step₈ :
    (sfIntrinsicDerivedPullbackSquare (Padic.coefficientExtensionRing l E (n + 1)) g).hom.app
        ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          ((coefficientSequenceDerivedEvaluation l E S n).obj (DerivedCategory.Q.obj X))) ≫
      canPullIota =
    canIotaUp ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
      ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).funInvIdAssoc
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g ⋙
          (sfIntrinsicModuleEquivalence T
            (Padic.coefficientExtensionRing l E (n + 1))).functor)).symm.hom (.up ℤ)).app
      (((sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapHomologicalComplex (.up ℤ)).obj
          (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj X))) := by
  rw [Category.assoc]
  transport_exact Functor.mapDerivedCategorySquareIso_hom_app_rep
    ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).funInvIdAssoc
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g ⋙
        (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor)).symm
    ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X) ≫
      (sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapDerivedCategoryFactors.hom.app
        (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj X))

private theorem step₉ :
    (finiteDerivedPullback l E n g).map
        ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E
          (n + 1))).counitIso.hom.app
          ((coefficientSequenceDerivedEvaluation l E S n).obj (DerivedCategory.Q.obj X))) ≫
      canEnd =
    canPullIota ≫ DerivedCategory.Q.map
      (((sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g).mapHomologicalComplex
        (.up ℤ)).map ((NatTrans.mapHomologicalComplex (sfIntrinsicModuleEquivalence S
          (Padic.coefficientExtensionRing l E (n + 1))).counit (.up ℤ)).app
            (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj X))) := by
  rw [Category.assoc]
  transport_exact Equivalence.map_mapDerivedCategory_counitIso_hom_app_rep
    (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1)))
    (sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g)
    ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X)

end Representatives

end WeilConjectures.ExceptionalIntegralReconstruction
