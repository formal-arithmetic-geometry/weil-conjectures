/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelRepresentative
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleRealization
import WeilConjectures.Tactic.HEqCongr

/-!
# The coordinate constituents of the level realization on representatives

The comparison `coordinatesFixedIso` is computed on the image of a cochain complex
(`coordinatesFixed_hom_app_Q`), and so are the constituents of `derivedInverseLevelNat` built
from it, before and after sequence pullback.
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

namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

private theorem coordinatesFixedChase {C D : Type*} [Category C] [Category D] (R : C ⥤ D)
    {A₀ A₁ A₁' A₂ A₃ A₄ B₀ B₁ B₂ B₃ Lz : C} {D₁ D₂ D₃ D₄ D₅ D₆ D₇ Dq : D}
    {m₁ : A₀ ⟶ A₁} {m₂ : A₁ ⟶ A₂} {m₃ : A₂ ⟶ A₃} {m₄ : A₃ ⟶ A₄} {a : A₀ ⟶ B₀} {e' : B₀ ⟶ A₁'}
    {cφ : A₁ ⟶ A₁'} {f₀ : A₁' ⟶ B₁} {evalF : B₀ ⟶ B₁} {s₁ : B₁ ⟶ B₂} {qi : B₂ ⟶ A₂}
    {q : A₂ ⟶ B₂} {q' : A₃ ⟶ B₃} {s₂ : B₂ ⟶ B₃} {ψl : A₄ ⟶ Lz} {φl : Lz ⟶ B₃}
    {k₁ : R.obj A₄ ⟶ D₁} {k₂ : D₁ ⟶ D₂} {ψi : D₂ ⟶ D₃} {φι : D₃ ⟶ D₄} {k₁q : R.obj Lz ⟶ D₅}
    {ψc : D₁ ⟶ D₅} {k₂q : D₅ ⟶ D₃} {φρ : R.obj B₃ ⟶ D₆} {s₃ : D₆ ⟶ D₇} {qi'' : D₇ ⟶ D₅}
    {q'' : D₅ ⟶ D₇} {s₄ : D₇ ⟶ D₄} {s₁₂ : B₁ ⟶ B₃} {φρ' : R.obj B₁ ⟶ Dq} {t : Dq ⟶ D₆}
    {s : Dq ⟶ D₄}
    (hm₁ : a ≫ e' = m₁ ≫ cφ) (hm₀ : e' ≫ f₀ = evalF) (hm₂ : m₂ = cφ ≫ f₀ ≫ s₁ ≫ qi)
    (hq : qi ≫ q = 𝟙 _) (hm₃ : m₃ ≫ q' = q ≫ s₂) (hm₄ : m₄ ≫ ψl ≫ φl = q')
    (hψ₁ : R.map ψl ≫ k₁q = k₁ ≫ ψc) (hψ₂ : ψc ≫ k₂q = k₂ ≫ ψi)
    (hk₁ : k₁q = R.map φl ≫ φρ ≫ s₃ ≫ qi'') (hk₂ : k₂q ≫ φι = q'' ≫ s₄)
    (hq'' : qi'' ≫ q'' = 𝟙 _) (hs : s₁ ≫ s₂ = s₁₂) (hρ : R.map s₁₂ ≫ φρ = φρ' ≫ t)
    (hcx : t ≫ s₃ ≫ s₄ = s) :
    R.map (m₁ ≫ m₂ ≫ m₃ ≫ m₄) ≫ k₁ ≫ k₂ ≫ ψi ≫ φι = R.map (a ≫ evalF) ≫ φρ' ≫ s := by
  have e₁ : k₁ ≫ k₂ ≫ ψi ≫ φι = R.map ψl ≫ k₁q ≫ k₂q ≫ φι := by
    rw [← reassoc_of% hψ₂, ← reassoc_of% hψ₁]
  have e₂ : k₁q ≫ k₂q ≫ φι = R.map φl ≫ φρ ≫ s₃ ≫ s₄ := by
    rw [hk₂, hk₁]
    simp [reassoc_of% hq'']
  have e₃ : m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ ψl ≫ φl = a ≫ evalF ≫ s₁ ≫ s₂ := by
    rw [hm₄, hm₃, hm₂]
    simp only [Category.assoc, reassoc_of% hq]
    rw [← reassoc_of% hm₁, reassoc_of% hm₀]
  calc R.map (m₁ ≫ m₂ ≫ m₃ ≫ m₄) ≫ k₁ ≫ k₂ ≫ ψi ≫ φι =
        R.map (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ ψl ≫ φl) ≫ φρ ≫ s₃ ≫ s₄ := by
          rw [e₁, e₂]
          simp
    _ = R.map (a ≫ evalF) ≫ R.map s₁₂ ≫ φρ ≫ s₃ ≫ s₄ := by
          rw [e₃, ← hs]
          simp
    _ = _ := by rw [reassoc_of% hρ, hcx]

theorem coordinatesFixed_hom_app_Q (W : Scheme.{u})
    (PW : ExceptionalProEvaluation W (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)) (n : ℕ)
    (Y : CochainComplex (coefficientSequenceModules l E W) ℤ) :
    (coordinatesFixedIso l E W PW n).hom.app (DerivedCategory.Q.obj Y) ≫
      (sfIntrinsicDerivedEquivalence W (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom.app Y) ≫
      (sfIntrinsicModuleEquivalence W
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapDerivedCategoryFactors.hom.app
        (((coefficientSequenceEvaluation l E W n).mapHomologicalComplex (.up ℤ)).obj Y) =
    (integralExceptionalProRealization l E W n).mapDerivedCategory.map
        ((PW.evaluation n).map
          ((integralExceptionalCoordinates l E W).mapDerivedCategoryFactors.hom.app Y) ≫
        (PW.evaluationFactors n).hom.app
          (((integralExceptionalCoordinates l E W).mapHomologicalComplex (.up ℤ)).obj Y)) ≫
      (integralExceptionalProRealization l E W n).mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (integralExceptionalLevelFixed l E W n).hom (.up ℤ)).app
          (((coefficientSequenceEvaluation l E W n).mapHomologicalComplex (.up ℤ)).obj Y)) := by
  have := (sfIntrinsicModuleEquivalence W
    (Padic.coefficientExtensionRing l E (n + 1))).inverse_additive
  have hm₁ := (integralExceptionalProEvaluationModel l E W PW n).hom.naturality
    ((integralExceptionalCoordinates l E W).mapDerivedCategoryFactors.hom.app Y)
  have hm₀ := (integralExceptionalProEvaluationModel_existsUnique l E W PW n).exists.choose_spec
    (((integralExceptionalCoordinates l E W).mapHomologicalComplex (.up ℤ)).obj Y)
  have hm₂ := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj (integralExceptionalCoordinates l E W)
    (coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology W)
      (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n) Y
  have hm₃ := Functor.mapDerivedCategoryNatIso_fac
    (eqToIso (integralExceptionalCoordinatesEvaluation l E W n)) Y
  have hm₄ := Functor.mapDerivedCategoryCompIso_hom_app_factors
    (coefficientSequenceEvaluation l E W n) (integralExceptionalLevel l E W n) Y
  have hψ₁ := ((integralExceptionalLevel l E W n).mapDerivedCategoryCompIso
    (integralExceptionalProRealization l E W n)).hom.naturality
      ((coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom.app Y)
  have hψ₂ := (Functor.mapDerivedCategoryNatIso
    (integralExceptionalLevelFixed l E W n)).hom.naturality
      ((coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom.app Y)
  have hk₁ := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj (integralExceptionalLevel l E W n)
    (integralExceptionalProRealization l E W n)
      (((coefficientSequenceEvaluation l E W n).mapHomologicalComplex (.up ℤ)).obj Y)
  have hk₂ := Functor.mapDerivedCategoryNatIso_fac (integralExceptionalLevelFixed l E W n)
      (((coefficientSequenceEvaluation l E W n).mapHomologicalComplex (.up ℤ)).obj Y)
  simp only [coordinatesFixedIso, NatIso.ofComponents_hom_app, integralExceptionalCoordinatesFixed,
    integralExceptionalDerivedLevelFixed,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc]
  refine coordinatesFixedChase (integralExceptionalProRealization l E W n).mapDerivedCategory
    hm₁ hm₀ hm₂ (Iso.inv_hom_id_app _ _) hm₃ hm₄ hψ₁ hψ₂ hk₁ hk₂ (Iso.inv_hom_id_app _ _)
    (DerivedCategory.Q.map_comp _ _).symm
    ((integralExceptionalProRealization l E W n).mapDerivedCategoryFactors.hom.naturality _) ?_
  dsimp only [Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

private local instance levelRealizationZero (W : Scheme.{u}) (n : ℕ) :
    (integralExceptionalLevel l E W n ⋙
      integralExceptionalProRealization l E W n).PreservesZeroMorphisms :=
  inferInstance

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

private theorem invRepChase {C : Type*} [Category C] {A O V V' B Qy U : C} {iO : A ⟶ O}
    {Fc : O ⟶ V} {R₁ : V ⟶ V'} {R₂ : V' ⟶ B} {Gc : A ⟶ Qy} {iQ : Qy ⟶ V} {hQ : V ⟶ Qy}
    {u : Qy ⟶ U} {m : B ⟶ U} {mi : U ⟶ B} {can : O ⟶ B} {can' : A ⟶ U}
    (hrep : hQ ≫ u = R₁ ≫ R₂ ≫ m) (hnat : Gc ≫ iQ = iO ≫ Fc) (hih : iQ ≫ hQ = 𝟙 _)
    (hm : m ≫ mi = 𝟙 _) (hcan : can = Fc ≫ R₁ ≫ R₂) (hcan' : can' = Gc ≫ u) :
    iO ≫ can = can' ≫ mi := by
  rw [hcan, hcan', Category.assoc, ← reassoc_of% hnat]
  congr 1
  rw [← Category.comp_id R₂, ← hm, ← reassoc_of% hrep, reassoc_of% hih]

private theorem step₂ :
    (coordinatesFixedIso l E T PT n).inv.app ((pull l E g).obj (DerivedCategory.Q.obj X)) ≫
      canCoordT =
    canFixT ≫ DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
      (integralExceptionalLevelFixed l E T n) (.up ℤ)).inv.app
        (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj
          (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X))) := by
  have hrep : (coordinatesFixedIso l E T PT n).hom.app
      (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q).obj X) ≫ _ = _ ≫ _ :=
    coordinatesFixed_hom_app_Q l E T PT n
      (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X)
  have hnat := (coordinatesFixedIso l E T PT n).inv.naturality
    ((pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.hom.app X)
  refine invRepChase hrep hnat (Iso.inv_hom_id_app _ _) ?_ ?_ ?_
  · exact (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
      (integralExceptionalLevelFixed l E T n) (.up ℤ)).app _)).hom_inv_id
  · simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
    rfl
  · simp only [Functor.comp_map, Functor.map_comp, Category.assoc]

private theorem repOuter {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {At Bt W₁ W Z : C} {W' Z' : D} {ηQ : At ⟶ Bt} {u : Bt ⟶ Z} {v₁ : At ⟶ W₁}
    {v₂ : W₁ ⟶ W} {m : W ⟶ Z} {φ₀ : G.obj W ⟶ W'} {φ₁ : G.obj Z ⟶ Z'} {m' : W' ⟶ Z'}
    {can : G.obj At ⟶ W'} {can' : G.obj Bt ⟶ Z'} (hrep : ηQ ≫ u = v₁ ≫ v₂ ≫ m)
    (hφ : G.map m ≫ φ₁ = φ₀ ≫ m') (hcan : can = G.map (v₁ ≫ v₂) ≫ φ₀)
    (hcan' : can' = G.map u ≫ φ₁) :
    G.map ηQ ≫ can' = can ≫ m' := by
  rw [hcan, hcan', ← G.map_comp_assoc, hrep]
  simp only [G.map_comp, Category.assoc, hφ]

private theorem step₆ :
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
        ((coordinatesFixedIso l E S PS n).hom.app (DerivedCategory.Q.obj X)) ≫
      canUpFixS =
    canUpS ≫ DerivedCategory.Q.map (((ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapHomologicalComplex
        (.up ℤ)).map ((NatTrans.mapHomologicalComplex (integralExceptionalLevelFixed l E S n).hom
          (.up ℤ)).app (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex
            (.up ℤ)).obj X))) :=
  repOuter _ (coordinatesFixed_hom_app_Q l E S PS n X)
    ((ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E
        (n + 1)))) g).mapDerivedCategoryFactors.hom.naturality
        _) (by heq_congr) rfl

end Representatives

end WeilConjectures.ExceptionalIntegralReconstruction
