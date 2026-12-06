/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelRepresentative
import all WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelRepresentative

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

/-- The representative of the pullback of the realized evaluation of the coordinates. -/
private def canUpS :=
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
      canUpS l E g (PS := PS) n X =
    canLevT l E g PD n X ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
      (integralExceptionalProInverse l E g P n).inv (.up ℤ)).app
        (objOfFactors (PS.evaluationFactors n)
          (((integralExceptionalCoordinates l E S).mapHomologicalComplex (.up ℤ)).obj X))) := by
  refine repNoOuter ((integralExceptionalProLevelInverse l E g P n (PD.level n)).hom.naturality
      ((PS.evaluation n).map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
        (PS.evaluationFactors n).hom.app _))
    (integralExceptionalProLevelInverse_hom_app_Q l E g P n (PD.level n) _) ?_ ?_
  · simp only [canLevT, Functor.comp_map, Functor.map_comp, Category.assoc]
  · simp only [canUpS, Functor.comp_map, Functor.map_comp, Category.assoc]

private theorem repOuter {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {At Bt W₁ W Z : C} {W' Z' : D} {ηQ : At ⟶ Bt} {u : Bt ⟶ Z} {v₁ : At ⟶ W₁}
    {v₂ : W₁ ⟶ W} {m : W ⟶ Z} {φ₀ : G.obj W ⟶ W'} {φ₁ : G.obj Z ⟶ Z'} {m' : W' ⟶ Z'}
    {can : G.obj At ⟶ W'} {can' : G.obj Bt ⟶ Z'} (hrep : ηQ ≫ u = v₁ ≫ v₂ ≫ m)
    (hφ : G.map m ≫ φ₁ = φ₀ ≫ m') (hcan : can = G.map (v₁ ≫ v₂) ≫ φ₀)
    (hcan' : can' = G.map u ≫ φ₁) :
    G.map ηQ ≫ can' = can ≫ m' := by
  rw [hcan, hcan', ← G.map_comp_assoc, hrep]
  simp only [G.map_comp, Category.assoc, hφ]

/-- The representative of the pullback of the fixed realization of the evaluation. -/
private def canUpFixS :=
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
      canUpFixS l E g n X =
    canUpS l E g (PS := PS) n X ≫ DerivedCategory.Q.map (((ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapHomologicalComplex
        (.up ℤ)).map ((NatTrans.mapHomologicalComplex (integralExceptionalLevelFixed l E S n).hom
          (.up ℤ)).app (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex
            (.up ℤ)).obj X))) :=
  repOuter _ (coordinatesFixed_hom_app_Q l E S PS n X)
    ((ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E
        (n + 1)))) g).mapDerivedCategoryFactors.hom.naturality
        _) rfl rfl

/-- The representative of `ι_T` applied to the pullback of the fixed realization. -/
private def canIotaUp :=
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
      (canUpFixS l E g n X) ≫
    (sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategoryFactors.hom.app _

/-- The representative of the intrinsic pullback of `ι_S ι_S⁻¹` of the evaluation. -/
private def canPullIota :=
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

/-- The representative of the intrinsic pullback of the evaluation. -/
private def canEnd :=
  (sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g).mapDerivedCategory.map
      ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X) ≫
    (sfIntrinsicPullback (Padic.coefficientExtensionRing l E
      (n + 1)) g).mapDerivedCategoryFactors.hom.app
      _

private theorem step₈ :
    (sfIntrinsicDerivedPullbackSquare (Padic.coefficientExtensionRing l E (n + 1)) g).hom.app
        ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          ((coefficientSequenceDerivedEvaluation l E S n).obj (DerivedCategory.Q.obj X))) ≫
      canPullIota l E g n X =
    canIotaUp l E g n X ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
      ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).funInvIdAssoc
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g ⋙
          (sfIntrinsicModuleEquivalence T
            (Padic.coefficientExtensionRing l E (n + 1))).functor)).symm.hom (.up ℤ)).app
      (((sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapHomologicalComplex (.up ℤ)).obj
          (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj X))) := by
  rw [canIotaUp, canUpFixS, Category.assoc]
  exact Functor.mapDerivedCategorySquareIso_hom_app_rep _ _

private theorem step₉ :
    (finiteDerivedPullback l E n g).map
        ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E
          (n + 1))).counitIso.hom.app
          ((coefficientSequenceDerivedEvaluation l E S n).obj (DerivedCategory.Q.obj X))) ≫
      canEnd l E g n X =
    canPullIota l E g n X ≫ DerivedCategory.Q.map
      (((sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g).mapHomologicalComplex
        (.up ℤ)).map ((NatTrans.mapHomologicalComplex (sfIntrinsicModuleEquivalence S
          (Padic.coefficientExtensionRing l E (n + 1))).counit (.up ℤ)).app
            (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj X))) := by
  rw [canPullIota, Category.assoc]
  exact Equivalence.map_mapDerivedCategory_counitIso_hom_app_rep _ _ _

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
    (pullbackTensorDerivedEvaluation l E g n).hom.app (DerivedCategory.Q.obj X) ≫ canEnd l E g n X =
      canEvT l E g n X ≫
        DerivedCategory.Q.map ((pullbackTensorInverseEvaluationComplex l E g n).inv.app X) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (pullbackTensorLevelIntrinsic l E g n) (.up ℤ)).hom.app
            (((coefficientSequenceEvaluation l E S n).mapHomologicalComplex (.up ℤ)).obj X)) := by
  rw [canEvT, Category.assoc]
  exact pullbackTensorDerivedEvaluation_hom_app_Q l E g n X

private theorem Q_map_chain {C : Type*} {_ : Category C} {_ : Abelian C} {_ : HasDerivedCategory C}
    {K₀ K₁ K₂ K₃ K₄ K₅ K₆ K₇ K₈ K₉ Kw : CochainComplex C ℤ} {a₁ : K₀ ⟶ K₁} {a₂ : K₁ ⟶ K₂}
    {a₃ : K₂ ⟶ K₃} {a₄ : K₃ ⟶ K₄} {a₅ : K₄ ⟶ K₅} {a₆ : K₅ ⟶ K₆} {a₇ : K₆ ⟶ K₇} {a₈ : K₇ ⟶ K₈}
    {a₉ : K₈ ⟶ K₉} {w₁ : K₀ ⟶ Kw} {w₂ : Kw ⟶ K₉}
    (h : a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ a₆ ≫ a₇ ≫ a₈ ≫ a₉ = w₁ ≫ w₂) :
    DerivedCategory.Q.map a₁ ≫ DerivedCategory.Q.map a₂ ≫ DerivedCategory.Q.map a₃ ≫
      DerivedCategory.Q.map a₄ ≫ DerivedCategory.Q.map a₅ ≫ DerivedCategory.Q.map a₆ ≫
      DerivedCategory.Q.map a₇ ≫ DerivedCategory.Q.map a₈ ≫ DerivedCategory.Q.map a₉ =
    DerivedCategory.Q.map w₁ ≫ DerivedCategory.Q.map w₂ := by
  simp only [← Functor.map_comp, h]

private instance canEnd_isIso : IsIso (canEnd l E g n X) := by
  unfold canEnd
  infer_instance

set_option maxHeartbeats 4000000 in
-- The chase composes nine representative computations of derived functors.
attribute [local implicit_reducible] integralCoefficientSheaf integralCoefficientCommRingSheaf in
attribute [local irreducible] HasDerivedCategory.standard in
theorem derivedInverseLevelNat_eq :
    derivedInverseLevelNat l E g PD n = (pullbackTensorDerivedEvaluation l E g n).hom := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
  intro X
  rw [← cancel_mono (canEnd l E g n X)]
  simp only [derivedInverseLevelNat, derivedInverseLevelFixedNat, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc, Functor.map_comp]
  refine (finalChain (sfIntrinsicDerivedEquivalence T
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
    rfl (step₁ l E g n X)).trans ?_
  rw [lhs_rep]
  refine congrArg (canEvT l E g n X ≫ ·) ?_
  -- Remaining: the identity of cochain maps underlying both sides (degreewise, this is
  -- `inverseLevelOrdinary_eq`); combining the `Q.map`s times out (see report).
  sorry

end Representatives

end WeilConjectures.ExceptionalIntegralReconstruction
