/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelNat
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleRealization
import all WeilConjectures.CategoryTheory.DerivedExactSquareComposition
import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# Representatives of the pro-étale level realization of sequence pullback

The natural transformation `derivedInverseLevelNat` is computed on cochain representatives and
compared with the cochain normalization of `pullbackTensorDerivedEvaluation`
(`derivedInverseLevelNat_eq`).

## Implementation details

Each constituent isomorphism is computed on the image of a cochain complex through its
factorization through `DerivedCategory.Q`. The chases are done through abstract lemmas whose
hypotheses are the library equations, so that the unifier, rather than rewriting, identifies the
various presentations of the same objects.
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

/-- The counit of `e.mapDerivedCategory` on the image of a cochain complex. -/
theorem mapDerivedCategory_counitIso_hom_app_Q (e : C ≌ D) [e.functor.Additive]
    [e.inverse.Additive] (K : CochainComplex D ℤ) :
    e.mapDerivedCategory.counitIso.hom.app (DerivedCategory.Q.obj K) =
      e.functor.mapDerivedCategory.map (e.inverse.mapDerivedCategoryFactors.hom.app K) ≫
        e.functor.mapDerivedCategoryFactors.hom.app ((e.inverse.mapHomologicalComplex _).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.counit (.up ℤ)).app K) := by
  simp only [mapDerivedCategory, Equivalence.mk, Iso.trans_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Category.assoc]
  rw [Functor.mapHomologicalComplexCompIso_refl_hom_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [Functor.mapDerivedCategoryIdIso_hom_app,
    Functor.mapDerivedCategoryNatIso_fac_assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp]
  congr 3
  ext i
  simp

/-- The inverse counit of `e.mapDerivedCategory`, through representatives. -/
theorem mapDerivedCategory_counitIso_inv_app_rep (e : C ≌ D) [e.functor.Additive]
    [e.inverse.Additive] {O : DerivedCategory D} {K : CochainComplex D ℤ}
    (c : O ⟶ DerivedCategory.Q.obj K) :
    e.mapDerivedCategory.counitIso.inv.app O ≫
      e.functor.mapDerivedCategory.map (e.inverse.mapDerivedCategory.map c ≫
        e.inverse.mapDerivedCategoryFactors.hom.app K) ≫
      e.functor.mapDerivedCategoryFactors.hom.app ((e.inverse.mapHomologicalComplex _).obj K) =
      c ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.counitInv (.up ℤ)).app K) := by
  have hn := e.mapDerivedCategory.counitIso.inv.naturality c
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% hn]
  congr 1
  rw [← cancel_epi (e.mapDerivedCategory.counitIso.hom.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app_assoc, mapDerivedCategory_counitIso_hom_app_Q, Category.assoc,
    Category.assoc, ← DerivedCategory.Q.map_comp, ← NatTrans.comp_app,
    ← NatTrans.mapHomologicalComplex_comp]
  simp only [Iso.hom_inv_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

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

/-- The composite of a composition isomorphism with the inverse of the identity one. -/
theorem Q_map_mapHomologicalComplexCompIso {C₁ C₂ C₃ : Type*} [Category C₁]
    [Category C₂] [Category C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [HasDerivedCategory C₃]
    {C₂' : Type*} [Category C₂'] [Abelian C₂'] {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃}
    {F' : C₁ ⥤ C₂'} {G' : C₂' ⥤ C₃} [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
    (e : F ⋙ G ≅ F' ⋙ G') (K : CochainComplex C₁ ℤ) :
    DerivedCategory.Q.map ((mapHomologicalComplexCompIso e (.up ℤ)).hom.app K ≫
      (mapHomologicalComplexCompIso (Iso.refl (F' ⋙ G')) (.up ℤ)).inv.app K) =
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K) := by
  have h : (mapHomologicalComplexCompIso (Iso.refl (F' ⋙ G')) (.up ℤ)).inv.app K = 𝟙 _ := by
    ext n
    simp
  rw [h, Category.comp_id]
  rfl

end CategoryTheory.Functor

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

/-- The map of complexes induced by the underlying functor of a factorization through
`DerivedCategory.Q`. -/
private abbrev mapOfFactors {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] {F : DerivedCategory C ⥤ DerivedCategory D}
    {f : C ⥤ D} [f.Additive]
    (_φ : DerivedCategory.Q ⋙ F ≅ f.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    {K K' : CochainComplex C ℤ} (a : K ⟶ K') :
    (f.mapHomologicalComplex (.up ℤ)).obj K ⟶ (f.mapHomologicalComplex (.up ℤ)).obj K' :=
  (f.mapHomologicalComplex (.up ℤ)).map a

set_option hygiene false in
/-- The representative of the evaluation of sequence pullback. -/
scoped notation "canEvT" => ((coefficientSequenceDerivedEvaluation l E T n).map
      ((pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.hom.app X) ≫
    (coefficientSequenceEvaluation l E T n).mapDerivedCategoryFactors.hom.app _ :
    (coefficientSequenceDerivedEvaluation l E T n).obj ((pull l E g).obj
      (DerivedCategory.Q.obj X)) ⟶
      DerivedCategory.Q.obj (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex
        (.up ℤ)).obj (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex
          (.up ℤ)).obj X)))

set_option hygiene false in
/-- The representative of the fixed realization of the evaluation of sequence pullback. -/
scoped notation "canFixT" =>
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
      canEvT ≫
    (sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapDerivedCategoryFactors.hom.app _

set_option hygiene false in
/-- The representative of `ι ι⁻¹` of the evaluation of sequence pullback. -/
scoped notation "canIotaT" =>
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
      canFixT ≫
    (sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategoryFactors.hom.app _

private theorem step₁ :
    (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counitIso.inv.app
        _ ≫ canIotaT =
      canEvT ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counitInv
          (.up ℤ)).app (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj
            (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X))) :=
  Equivalence.mapDerivedCategory_counitIso_inv_app_rep _ _

set_option hygiene false in
/-- The representative of the coordinate realization of sequence pullback. -/
scoped notation "canCoordT" =>
  (integralExceptionalProRealization l E T n).mapDerivedCategory.map ((PT.evaluation n).map
      ((integralExceptionalCoordinates l E T).mapDerivedCategory.map
        ((pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.hom.app X) ≫
      (integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app _) ≫
      (PT.evaluationFactors n).hom.app _) ≫
    (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app _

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

private theorem bridgeCancel {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {W₀ W₁ W₂ W₃ : D} {Y Z : C} {a : W₀ ⟶ W₁} {b : W₁ ⟶ W₂} {q q' : W₂ ⟶ W₃}
    {e : W₃ ⟶ F.obj Y} {f : Y ⟶ Z} {f' : Z ⟶ Y} {e' : F.obj Y ⟶ W₃} (hq : q = q')
    (hf : f ≫ f' = 𝟙 _) (he : e ≫ e' = 𝟙 _) :
    a ≫ b ≫ q ≫ e ≫ F.map f ≫ F.map f' ≫ e' = a ≫ b ≫ q' := by
  rw [← F.map_comp_assoc, hf, F.map_id, Category.id_comp, he, Category.comp_id, hq]

theorem derivedInverseBridge_hom_app_Q :
    (derivedInverseBridge l E g PD).hom.app (DerivedCategory.Q.obj X) ≫
      (integralExceptionalCoordinates l E T).mapDerivedCategory.map
        ((pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.hom.app X) ≫
      (integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app
        (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X) =
    PD.system.inverse.map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
      PD.system.inverseFactors.hom.app
        (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (ordinaryInverseBridge l E g P).hom
        (.up ℤ)).app X) := by
  simp only [derivedInverseBridge, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    Category.comp_id, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Category.assoc]
  refine bridgeCancel (integralExceptionalCoordinates l E T).mapDerivedCategory ?_
    (Iso.inv_hom_id_app _ _) (Iso.inv_hom_id_app _ _)
  exact CategoryTheory.Functor.Q_map_mapHomologicalComplexCompIso _ _

private theorem invOfHomRep {C : Type*} [Category C] {P₀ P₁ Q₀ Q₁ M : C} {hom : P₀ ⟶ P₁}
    {inv : P₁ ⟶ P₀} {y : P₁ ⟶ Q₁} {x₁ : P₀ ⟶ M} {x₂ : M ⟶ Q₀} {b : Q₀ ⟶ Q₁} {bi : Q₁ ⟶ Q₀}
    (h : hom ≫ y = x₁ ≫ x₂ ≫ b) (hi : inv ≫ hom = 𝟙 _) (hb : b ≫ bi = 𝟙 _) :
    inv ≫ x₁ ≫ x₂ = y ≫ bi := by
  rw [← Category.comp_id x₂, ← hb, ← reassoc_of% h, reassoc_of% hi]

private theorem twoFunctorStep {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) {P₀ P₁ Q₀ Q₁ : C} {R₀ R₁ : D} {S₀ S₁ : E} {inv : P₀ ⟶ P₁}
    {x : P₁ ⟶ Q₁} {y : P₀ ⟶ Q₀} {b : Q₀ ⟶ Q₁} (h : inv ≫ x = y ≫ b) {ε₀ : F.obj Q₀ ⟶ R₀}
    {ε₁ : F.obj Q₁ ⟶ R₁} {b' : R₀ ⟶ R₁} (hε : F.map b ≫ ε₁ = ε₀ ≫ b') {φ₀ : G.obj R₀ ⟶ S₀}
    {φ₁ : G.obj R₁ ⟶ S₁} {b'' : S₀ ⟶ S₁} (hφ : G.map b' ≫ φ₁ = φ₀ ≫ b'') :
    G.map (F.map inv) ≫ G.map (F.map x ≫ ε₁) ≫ φ₁ = (G.map (F.map y ≫ ε₀) ≫ φ₀) ≫ b'' := by
  simp only [← G.map_comp_assoc, ← F.map_comp_assoc, h, F.map_comp, Category.assoc, hε]
  simp only [G.map_comp, Category.assoc, hφ]

set_option hygiene false in
/-- The representative of the inverse image of the coordinates of a complex. -/
scoped notation "canInvT" =>
  (integralExceptionalProRealization l E T n).mapDerivedCategory.map ((PT.evaluation n).map
      (PD.system.inverse.map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
      PD.system.inverseFactors.hom.app _) ≫
      (PT.evaluationFactors n).hom.app _) ≫
    (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app _

/-- The inverse of the ordinary bridge on a complex, through the evaluation functor. The
objects are given explicitly so that they match the representatives `canCoordT` and `canInvT`
syntactically. -/
private abbrev bridgeInvRep :=
  mapOfFactors (PT.evaluationFactors n)
    (K := ((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj
      (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X))
    (K' := (P.inverse.mapHomologicalComplex (.up ℤ)).obj
      (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X))
    ((NatIso.mapHomologicalComplex (ordinaryInverseBridge l E g P) (.up ℤ)).inv.app X)

private theorem step₃ :
    (PT.evaluation n ⋙ (integralExceptionalProRealization l E T n).mapDerivedCategory).map
        ((derivedInverseBridge l E g PD).inv.app (DerivedCategory.Q.obj X)) ≫
      canInvT =
    canCoordT ≫ DerivedCategory.Q.map
      (((integralExceptionalProRealization l E T n).mapHomologicalComplex (.up ℤ)).map
        (bridgeInvRep l E g (P := P) (PT := PT) n X)) := by
  have h := invOfHomRep (derivedInverseBridge_hom_app_Q l E g PD X) (Iso.inv_hom_id_app _ _)
    (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (ordinaryInverseBridge l E g P)
      (.up ℤ)).app X)).hom_inv_id
  refine twoFunctorStep (PT.evaluation n)
    (integralExceptionalProRealization l E T n).mapDerivedCategory
    (b' := DerivedCategory.Q.map (bridgeInvRep l E g (P := P) (PT := PT) n X)) h ?_ ?_
  · exact (PT.evaluationFactors n).hom.naturality
      (X := ((integralExceptionalCoordinates l E T).mapHomologicalComplex (.up ℤ)).obj
          (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X))
      (Y := (P.inverse.mapHomologicalComplex (.up ℤ)).obj
          (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X))
      ((NatIso.mapHomologicalComplex (ordinaryInverseBridge l E g P) (.up ℤ)).inv.app X)
  · exact (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.naturality
      (bridgeInvRep l E g (P := P) (PT := PT) n X)

private theorem repStep {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {A B At Bt Wm W Z : C} {W' Z' : D} {ηO : A ⟶ B} {ηQ : At ⟶ Bt} {Fc : A ⟶ At}
    {Gc : B ⟶ Bt} {u : Bt ⟶ Z} {v₁ : At ⟶ Wm} {v₂ : Wm ⟶ W} {m : W ⟶ Z}
    {φ₀ : G.obj W ⟶ W'} {φ₁ : G.obj Z ⟶ Z'} {m' : W' ⟶ Z'} {can : G.obj A ⟶ W'}
    {can' : G.obj B ⟶ Z'} (hn : Fc ≫ ηQ = ηO ≫ Gc) (hrep : ηQ ≫ u = v₁ ≫ v₂ ≫ m)
    (hφ : G.map m ≫ φ₁ = φ₀ ≫ m') (hcan : can = G.map (Fc ≫ v₁ ≫ v₂) ≫ φ₀)
    (hcan' : can' = G.map (Gc ≫ u) ≫ φ₁) :
    G.map ηO ≫ can' = can ≫ m' := by
  rw [hcan, hcan', ← G.map_comp_assoc, ← reassoc_of% hn, hrep]
  simp only [Category.assoc, G.map_comp, hφ]

set_option hygiene false in
/-- The representative of the level evaluation of the coordinates of a complex. -/
scoped notation "canLevT" =>
  (integralExceptionalProRealization l E T n).mapDerivedCategory.map
      ((PD.level n).inverse.map ((PS.evaluation n).map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
        (PS.evaluationFactors n).hom.app _) ≫
      (PD.level n).inverseFactors.hom.app _) ≫
    (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app _

private theorem step₄ :
    (integralExceptionalProRealization l E T n).mapDerivedCategory.map
        ((PD.inverseEvaluation n).hom.app ((coordinates l E S).functor.obj
          (DerivedCategory.Q.obj X))) ≫
      canLevT =
    canInvT ≫ DerivedCategory.Q.map
      (((integralExceptionalProRealization l E T n).mapHomologicalComplex (.up ℤ)).map
        ((NatIso.mapHomologicalComplex (P.inverseEvaluation n) (.up ℤ)).hom.app
          (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X))) := by
  refine repStep (integralExceptionalProRealization l E T n).mapDerivedCategory
    ((PD.inverseEvaluation n).hom.naturality
      ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X))
    (PD.inverseEvaluation_rep n _)
    ((integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.naturality _) ?_ ?_
  · simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  · simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
    rfl

end Representatives

end WeilConjectures.ExceptionalIntegralReconstruction
