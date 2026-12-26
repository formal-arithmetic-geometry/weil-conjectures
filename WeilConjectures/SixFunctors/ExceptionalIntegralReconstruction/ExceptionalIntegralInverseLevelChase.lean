/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelRepresentative
import all WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelRepresentative
import WeilConjectures.Tactic.TransportExact

/-!
# The pro-étale level realization of sequence pullback on representatives

Continuation of `ExceptionalIntegralInverseLevelRepresentative`: the remaining constituents of
`derivedInverseLevelNat` are computed on representatives.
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

set_option hygiene false in
/-- The representative of the pullback of the realized evaluation of the coordinates. -/
local notation "canUpS" =>
  (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
      ((integralExceptionalProRealization l E S n).mapDerivedCategory.map ((PS.evaluation n).map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
        (PS.evaluationFactors n).hom.app _) ≫
      (integralExceptionalProRealization l E S n).mapDerivedCategoryFactors.hom.app _) ≫
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E
        (n + 1)))) g).mapDerivedCategoryFactors.hom.app
        _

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

private theorem repOuter {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {At Bt W₁ W Z : C} {W' Z' : D} {ηQ : At ⟶ Bt} {u : Bt ⟶ Z} {v₁ : At ⟶ W₁}
    {v₂ : W₁ ⟶ W} {m : W ⟶ Z} {φ₀ : G.obj W ⟶ W'} {φ₁ : G.obj Z ⟶ Z'} {m' : W' ⟶ Z'}
    {can : G.obj At ⟶ W'} {can' : G.obj Bt ⟶ Z'} (hrep : ηQ ≫ u = v₁ ≫ v₂ ≫ m)
    (hφ : G.map m ≫ φ₁ = φ₀ ≫ m') (hcan : can = G.map (v₁ ≫ v₂) ≫ φ₀)
    (hcan' : can' = G.map u ≫ φ₁) :
    G.map ηQ ≫ can' = can ≫ m' := by
  rw [hcan, hcan', ← G.map_comp_assoc, hrep]
  simp only [G.map_comp, Category.assoc, hφ]

set_option hygiene false in
/-- The representative of the pullback of the fixed realization of the evaluation. -/
local notation "canUpFixS" =>
  (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
      ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X) ≫
      (sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapDerivedCategoryFactors.hom.app _) ≫
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E
        (n + 1)))) g).mapDerivedCategoryFactors.hom.app
        _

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
        _) rfl rfl

set_option hygiene false in
/-- The representative of `ι_T` applied to the pullback of the fixed realization. -/
local notation "canIotaUp" =>
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
      canUpFixS ≫
    (sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategoryFactors.hom.app _

set_option hygiene false in
/-- The representative of the intrinsic pullback of `ι_S ι_S⁻¹` of the evaluation. -/
local notation "canPullIota" =>
  (sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g).mapDerivedCategory.map
      ((sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategory.map
        ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
          ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X) ≫
        (sfIntrinsicModuleEquivalence S
          (Padic.coefficientExtensionRing l E
            (n + 1))).inverse.mapDerivedCategoryFactors.hom.app _) ≫
      (sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategoryFactors.hom.app _) ≫
    (sfIntrinsicPullback (Padic.coefficientExtensionRing l E
      (n + 1)) g).mapDerivedCategoryFactors.hom.app
      _

set_option hygiene false in
/-- The representative of the intrinsic pullback of the evaluation. -/
local notation "canEnd" =>
  (sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g).mapDerivedCategory.map
      ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X) ≫
    (sfIntrinsicPullback (Padic.coefficientExtensionRing l E
      (n + 1)) g).mapDerivedCategoryFactors.hom.app
      _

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

private theorem finalChain {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X₀ X₃ X₄ Zend Zp Zi E₀ : D} {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ U₀ U₁ U₂ U₃ U₄ U₅ : C}
    {Z₀ Z₁ Z₂ Z₃ Z₄ : D}
    {r₁ : X₀ ⟶ F.obj Y₀} {g₁ : Y₀ ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ Y₃} {g₄ : Y₃ ⟶ Y₄}
    {g₅ : Y₄ ⟶ Y₅} {r₃ : F.obj Y₅ ⟶ X₃} {r₄ : X₃ ⟶ X₄} {cEnd : X₄ ⟶ Zend} {cPull : X₃ ⟶ Zp}
    {q₉ : Zp ⟶ Zend} {cIU : F.obj Y₅ ⟶ Zi} {q₈ : Zi ⟶ Zp} {c₀ : Y₀ ⟶ U₀} {c₁ : Y₁ ⟶ U₁}
    {c₂ : Y₂ ⟶ U₂} {c₃ : Y₃ ⟶ U₃} {c₄ : Y₄ ⟶ U₄} {c₅ : Y₅ ⟶ U₅} {a₁ : U₀ ⟶ U₁}
    {a₂ : U₁ ⟶ U₂} {a₃ : U₂ ⟶ U₃} {a₄ : U₃ ⟶ U₄} {a₅ : U₄ ⟶ U₅} {φ₀ : F.obj U₀ ⟶ Z₀}
    {φ₁ : F.obj U₁ ⟶ Z₁} {φ₂ : F.obj U₂ ⟶ Z₂} {φ₃ : F.obj U₃ ⟶ Z₃} {φ₄ : F.obj U₄ ⟶ Z₄}
    {φ₅ : F.obj U₅ ⟶ Zi} {b₁ : Z₀ ⟶ Z₁} {b₂ : Z₁ ⟶ Z₂} {b₃ : Z₂ ⟶ Z₃} {b₄ : Z₃ ⟶ Z₄}
    {b₅ : Z₄ ⟶ Zi} {cEv : X₀ ⟶ E₀} {q₁ : E₀ ⟶ Z₀} {cIT : F.obj Y₀ ⟶ Z₀}
    (h₉ : r₄ ≫ cEnd = cPull ≫ q₉) (h₈ : r₃ ≫ cPull = cIU ≫ q₈) (hIU : cIU = F.map c₅ ≫ φ₅)
    (h₆ : g₅ ≫ c₅ = c₄ ≫ a₅) (h₅ : g₄ ≫ c₄ = c₃ ≫ a₄) (h₄ : g₃ ≫ c₃ = c₂ ≫ a₃)
    (h₃ : g₂ ≫ c₂ = c₁ ≫ a₂) (h₂ : g₁ ≫ c₁ = c₀ ≫ a₁)
    (n₁ : F.map a₁ ≫ φ₁ = φ₀ ≫ b₁) (n₂ : F.map a₂ ≫ φ₂ = φ₁ ≫ b₂)
    (n₃ : F.map a₃ ≫ φ₃ = φ₂ ≫ b₃) (n₄ : F.map a₄ ≫ φ₄ = φ₃ ≫ b₄)
    (n₅ : F.map a₅ ≫ φ₅ = φ₄ ≫ b₅) (hIT : cIT = F.map c₀ ≫ φ₀) (h₁ : r₁ ≫ cIT = cEv ≫ q₁) :
    r₁ ≫ F.map g₁ ≫ F.map g₂ ≫ F.map g₃ ≫ F.map g₄ ≫ F.map g₅ ≫ r₃ ≫ r₄ ≫ cEnd =
      cEv ≫ q₁ ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ ≫ b₅ ≫ q₈ ≫ q₉ := by
  rw [h₉, reassoc_of% h₈, hIU]
  simp only [Category.assoc, ← F.map_comp_assoc, h₆, reassoc_of% h₅, reassoc_of% h₄,
    reassoc_of% h₃, reassoc_of% h₂]
  simp only [F.map_comp, Category.assoc, reassoc_of% n₅, reassoc_of% n₄, reassoc_of% n₃,
    reassoc_of% n₂, reassoc_of% n₁]
  rw [← reassoc_of% hIT, reassoc_of% h₁]

attribute [local implicit_reducible] integralCoefficientSheaf integralCoefficientCommRingSheaf
  pullbackTensorSequenceDerived in
private theorem pullbackTensorDerivedEvaluation_hom_app_Q
    (K : CochainComplex (coefficientSequenceModules l E S) ℤ) :
    (pullbackTensorDerivedEvaluation l E g n).hom.app (DerivedCategory.Q.obj K) ≫
      (finiteDerivedPullback l E n g).map
        ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app K) ≫
      (sfIntrinsicPullback
        (finiteCoefficientRing l E (n + 1)) g).mapDerivedCategoryFactors.hom.app _ =
    (coefficientSequenceDerivedEvaluation l E T n).map
        ((pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.hom.app K) ≫
      (coefficientSequenceEvaluation l E T n).mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map ((pullbackTensorInverseEvaluationComplex l E g n).inv.app K) ≫
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
        (pullbackTensorLevelIntrinsic l E g n) (.up ℤ)).hom.app
          (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj K)) := by
  have h := (pullbackTensorDerivedEvaluation_existsUnique l E g n).exists.choose_spec
  unfold pullbackTensorDerivedEvaluationNormalization at h
  exact h K

private theorem lhs_rep :
    (pullbackTensorDerivedEvaluation l E g n).hom.app (DerivedCategory.Q.obj X) ≫ canEnd =
      canEvT ≫
        DerivedCategory.Q.map ((pullbackTensorInverseEvaluationComplex l E g n).inv.app X) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (pullbackTensorLevelIntrinsic l E g n) (.up ℤ)).hom.app
            (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj X)) := by
  rw [Category.assoc]
  exact pullbackTensorDerivedEvaluation_hom_app_Q l E g n X

private theorem eq_of_chain {C : Type*} [Category C] {A B C' : C} {u : A ⟶ B} {u' : B ⟶ A}
    {v : B ⟶ C'} {v' : C' ⟶ B} {w : A ⟶ C'} {L : C' ⟶ A} (hw : u ≫ v = w)
    (hL : w ≫ L = 𝟙 A) (hu : u' ≫ u = 𝟙 B) (hv : v' ≫ v = 𝟙 C') : L = v' ≫ u' := by
  calc L = v' ≫ u' ≫ (u ≫ v ≫ L) := by
        rw [reassoc_of% hu, reassoc_of% hv]
    _ = v' ≫ u' := by rw [reassoc_of% hw, hL, Category.comp_id]

private theorem cancel_chain {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {x₀ x₁ x₂ x₃ x₄ x₅ : C} {y z : D}
    {t₁ : x₀ ⟶ x₁} {t₂ : x₁ ⟶ x₂} {t₃ : x₂ ⟶ x₃} {t₄ : x₃ ⟶ x₄} {t₅ : x₄ ⟶ x₅}
    {a₁ : x₁ ⟶ x₀} {a₂ : x₂ ⟶ x₁} {a₃ : x₃ ⟶ x₂} {a₄ : x₄ ⟶ x₃} {a₅ : x₅ ⟶ x₄}
    {e : F.obj x₅ ⟶ y} {e' : y ⟶ F.obj x₅} {φ : F.obj x₀ ⟶ z} {ψ : z ⟶ F.obj x₀}
    (h₁ : t₁ ≫ a₁ = 𝟙 _) (h₂ : t₂ ≫ a₂ = 𝟙 _) (h₃ : t₃ ≫ a₃ = 𝟙 _) (h₄ : t₄ ≫ a₄ = 𝟙 _)
    (h₅ : t₅ ≫ a₅ = 𝟙 _) (he : e ≫ e' = 𝟙 _) (hφ : φ ≫ ψ = 𝟙 _) :
    (F.map (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) ≫ e) ≫ e' ≫ F.map a₅ ≫ F.map a₄ ≫ F.map a₃ ≫
      F.map a₂ ≫ F.map a₁ ≫ φ ≫ ψ = 𝟙 _ := by
  simp only [Category.assoc, reassoc_of% he, ← F.map_comp_assoc, reassoc_of% h₅,
    reassoc_of% h₄, reassoc_of% h₃, reassoc_of% h₂, h₁, F.map_id, Category.id_comp, hφ]

private theorem map_chain_eq {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    (Q : C₂ ⥤ D) (H : C₁ ⥤ C₂) {A₀ A₁ A₂ A₃ : C₂} {B₀ B₁ B₂ B₃ B₄ B₅ : C₁}
    {x₁ : A₀ ⟶ H.obj B₀} {x₂ : B₀ ⟶ B₁} {x₃ : B₁ ⟶ B₂} {x₄ : B₂ ⟶ B₃} {x₅ : B₃ ⟶ B₄}
    {x₆ : B₄ ⟶ B₅} {x₇ : H.obj B₅ ⟶ A₁} {x₈ : A₁ ⟶ A₂} {y₁ : A₀ ⟶ A₃} {y₂ : A₃ ⟶ A₂}
    (h : x₁ ≫ H.map x₂ ≫ H.map x₃ ≫ H.map x₄ ≫ H.map x₅ ≫ H.map x₆ ≫ x₇ ≫ x₈ = y₁ ≫ y₂) :
    Q.map x₁ ≫ (H ⋙ Q).map x₂ ≫ (H ⋙ Q).map x₃ ≫ (H ⋙ Q).map x₄ ≫ (H ⋙ Q).map x₅ ≫
      (H ⋙ Q).map x₆ ≫ Q.map x₇ ≫ Q.map x₈ = Q.map y₁ ≫ Q.map y₂ := by
  rw [← Q.map_comp y₁ y₂, ← h]
  simp only [Functor.comp_map, Functor.map_comp]

private instance canEnd_isIso : IsIso canEnd := by
  infer_instance

/-- The degreewise form of `derivedInverseLevelNat_eq`: on a single sequence of modules, the
composite of the constituents is the ordinary comparison of `pullbackTensorLevelIntrinsic`. -/
private theorem inverseLevel_degree (M : coefficientSequenceModules l E S) :
    (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counitInv.app
        ((coefficientSequenceEvaluation l E T n).obj
          ((pullbackTensorSequenceInverse l E g).obj M)) ≫
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        ((integralExceptionalLevelFixed l E T n).inv.app
          ((coefficientSequenceEvaluation l E T n).obj
            ((pullbackTensorSequenceInverse l E g).obj M))) ≫
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        ((integralExceptionalProRealization l E T n).map
          ((coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology T)
            (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E)
              n).map ((ordinaryInverseBridge l E g P).inv.app M))) ≫
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        ((integralExceptionalProRealization l E T n).map
          ((P.inverseEvaluation n).hom.app ((integralExceptionalCoordinates l E S).obj M))) ≫
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        ((integralExceptionalProInverse l E g P n).inv.app _) ≫
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        ((ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
          ((integralExceptionalLevelFixed l E S n).hom.app
            ((coefficientSequenceEvaluation l E S n).obj M))) ≫
      ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).funInvIdAssoc
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g ⋙
          (sfIntrinsicModuleEquivalence T
            (Padic.coefficientExtensionRing l E (n + 1))).functor)).inv.app
        ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          ((coefficientSequenceEvaluation l E S n).obj M)) ≫
      (sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g).map
        ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).counit.app
          ((coefficientSequenceEvaluation l E S n).obj M)) =
    (pullbackTensorSequenceInverseEvaluation l E g n).inv.app M ≫
      (pullbackTensorLevelIntrinsic l E g n).hom.app
        ((coefficientSequenceEvaluation l E S n).obj M) := by
  refine eq_of_chain (inverseLevelOrdinary_eq l E g P n M) ?_ (Iso.hom_inv_id_app _ _)
    (Iso.inv_hom_id_app _ _)
  refine cancel_chain (sfIntrinsicModuleEquivalence T
    (Padic.coefficientExtensionRing l E (n + 1))).functor ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1}
      (Padic.coefficientExtensionRing l E (n + 1)))) g).mapIso
        ((integralExceptionalLevelFixed l E S n).app _)).inv_hom_id
  · exact (integralExceptionalProInverse l E g P n).hom_inv_id_app _
  · exact ((integralExceptionalProRealization l E T n).mapIso
      ((P.inverseEvaluation n).app _)).inv_hom_id
  · exact ((integralExceptionalProRealization l E T n).mapIso
      ((coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology T)
        (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E)
          n).mapIso ((ordinaryInverseBridge l E g P).app _))).hom_inv_id
  · exact (integralExceptionalLevelFixed l E T n).hom_inv_id_app _
  · exact (sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).counitIso.hom_inv_id_app _
  · exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((CategoryTheory.Functor.congr_map (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1}
        (Padic.coefficientExtensionRing l E (n + 1)))) g ⋙ (sfIntrinsicModuleEquivalence T
          (Padic.coefficientExtensionRing l E (n + 1))).functor)
        ((sfIntrinsicModuleEquivalence S
          (Padic.coefficientExtensionRing l E (n + 1))).unit_inverse_comp _)).trans
        (CategoryTheory.Functor.map_id _ _))

/-- The nine representative computations, assembled along the derived functors. -/
private theorem chain_eq : type_of% (finalChain (sfIntrinsicDerivedEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).functor (step₉ l E g n X) (step₈ l E g n X) rfl
    (step₆ l E g n X) (step₅ l E g PD n X) (step₄ l E g PD n X) (step₃ l E g PD n X)
    (step₂ l E g n X)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    rfl (step₁ l E g n X)) :=
  finalChain (sfIntrinsicDerivedEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).functor (step₉ l E g n X) (step₈ l E g n X) rfl
    (step₆ l E g n X) (step₅ l E g PD n X) (step₄ l E g PD n X) (step₃ l E g PD n X)
    (step₂ l E g n X)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E
        (n + 1))).functor.mapDerivedCategoryFactors.hom.naturality _)
    rfl (step₁ l E g n X)

/-- The second factor of the right-hand side of an equation `a = f ≫ t`. -/
private abbrev tailOf {C : Type*} [Category C] {X Y Z : C} {a : X ⟶ Z} {f : X ⟶ Y} {t : Y ⟶ Z}
    (_ : a = f ≫ t) : Y ⟶ Z :=
  t

/-- After the representatives are cancelled, the remaining identity of images of maps of
complexes holds degreewise by `inverseLevel_degree`. -/
private theorem chain_tail_eq :
    tailOf (chain_eq l E g PD n X) = tailOf (lhs_rep l E g n X) := by
  refine map_chain_eq DerivedCategory.Q
    ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).functor.mapHomologicalComplex (.up ℤ))
    (B₀ := ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapHomologicalComplex (.up ℤ)).obj
        (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex (.up ℤ)).obj
          (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex (.up ℤ)).obj X)))
    (B₅ := ((ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapHomologicalComplex
        (.up ℤ)).obj (((sfIntrinsicModuleEquivalence S
          (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapHomologicalComplex (.up ℤ)).obj
            (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj X))) ?_
  apply HomologicalComplex.hom_ext
  intro i
  dsimp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, NatIso.mapHomologicalComplex_hom_app_f,
    NatIso.mapHomologicalComplex_inv_app_f, Iso.symm_hom]
  have hR : ((pullbackTensorInverseEvaluationComplex l E g n).inv.app X).f i =
      (pullbackTensorSequenceInverseEvaluation l E g n).inv.app (X.X i) := by
    simp [pullbackTensorInverseEvaluationComplex]
  rw [hR]
  exact inverseLevel_degree l E g (P := P) n (X.X i)

attribute [local implicit_reducible] integralCoefficientSheaf integralCoefficientCommRingSheaf in
attribute [local irreducible] HasDerivedCategory.standard in
/-- The pro-étale level realization of sequence pullback is the evaluation comparison
`pullbackTensorDerivedEvaluation`. -/
theorem derivedInverseLevelNat_eq :
    derivedInverseLevelNat l E g PD n = (pullbackTensorDerivedEvaluation l E g n).hom := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
  intro X
  rw [← cancel_mono canEnd]
  simp only [derivedInverseLevelNat, derivedInverseLevelFixedNat, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc, Functor.map_comp]
  exact (chain_eq l E g PD n X).trans ((congrArg (canEvT ≫ ·)
    (chain_tail_eq l E g PD n X)).trans (lhs_rep l E g n X).symm)

end Representatives

end WeilConjectures.ExceptionalIntegralReconstruction
