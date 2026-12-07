/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelCounit

/-!
# The ordinary evaluation comparison of sequence pullback through pro-étale images

For a morphism `g : T ⟶ S` and a pro-étale ordinary image `P` of `g`, the ordinary comparison
`pullbackTensorSequenceInverse g ⋙ eval_T ≅ eval_S ⋙ sfIntrinsicPullback g` (the inverse-image
evaluation comparison followed by `pullbackTensorLevelIntrinsic`) is identified with the
comparison `inverseLevelOrdinaryInv` built from the pro-étale construction: the bridge
`ordinaryInverseBridge`, the level evaluation of `P`, the realization
`integralExceptionalProInverse` and the fixed comparisons `integralExceptionalLevelFixed`.

## Main statements

* `ordinaryInverseBridge_hom_counit`: the bridge followed by the sequence counit is the system
  counit `systemCounit`.
* `inverseLevelOrdinary_eq`: the identification of the two ordinary comparisons.

## Implementation details

Both comparisons are maps into `pullbackTensorSequenceInverse g ⋙ eval_T`, so they are
determined by their composites with the counit of the sequence adjunction
(`natTrans_ext_of_counit`); these composites are computed through the level counit of `P`
(`levelCounit_counit`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open SheafOfModules

section Abstract

variable {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']

/-- The comparison of right adjoints in the shape of `rightBridge`. -/
private def rightBridgeOf (cS : A ≌ B) (cT : A' ≌ B') {ps : A' ⥤ A} {Pr : B' ⥤ B}
    (rC : ps ⋙ cS.functor ≅ cT.functor ⋙ Pr) :
    cT.inverse ⋙ ps ≅ Pr ⋙ cS.inverse :=
  Functor.isoWhiskerLeft cT.inverse
      ((Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft _ cS.unitIso ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight rC cS.inverse ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight cT.counitIso _ ≪≫
    Functor.leftUnitor _

private theorem conjugate_rightBridgeOf_counit (cS : A ≌ B) (cT : A' ≌ B')
    {pl : A ⥤ A'} {ps : A' ⥤ A}
    {Pi : B ⥤ B'} {Pr : B' ⥤ B} (adjSeq : pl ⊣ ps) (adjSys : Pi ⊣ Pr)
    (rC : ps ⋙ cS.functor ≅ cT.functor ⋙ Pr)
    (s : ∀ N : A', Pi.obj (cS.functor.obj (ps.obj N)) ⟶ cT.functor.obj N)
    (hs : ∀ N, rC.hom.app N = adjSys.homEquiv _ _ (s N))
    (hsn : ∀ {N N' : A'} (f : N ⟶ N'),
      Pi.map (cS.functor.map (ps.map f)) ≫ s N' = s N ≫ cT.functor.map f) (N : A') :
    ((conjugateIsoEquiv (adjSeq.comp cT.toAdjunction) (cS.toAdjunction.comp adjSys)).symm
        (rightBridgeOf cS cT rC)).hom.app (ps.obj N) ≫ cT.functor.map (adjSeq.counit.app N) =
      s N := by
  have key (X : B') : ((conjugateIsoEquiv (adjSeq.comp cT.toAdjunction)
      (cS.toAdjunction.comp adjSys)).symm (rightBridgeOf cS cT rC)).hom.app
        (ps.obj (cT.inverse.obj X)) ≫ cT.functor.map (adjSeq.counit.app (cT.inverse.obj X)) =
      s (cT.inverse.obj X) := by
    have h₁ := conjugateEquiv_counit_symm (adjSeq.comp cT.toAdjunction)
      (cS.toAdjunction.comp adjSys) (rightBridgeOf cS cT rC).hom X
    simp only [Adjunction.comp_counit_app, Equivalence.toAdjunction_counit] at h₁
    rw [← cancel_mono (cT.counit.app X)]
    refine (Category.assoc _ _ _).trans (h₁.symm.trans ?_)
    simp [rightBridgeOf, hs, Adjunction.homEquiv_unit]
  let u := cT.unit.app N
  have hβ := ((conjugateIsoEquiv (adjSeq.comp cT.toAdjunction)
    (cS.toAdjunction.comp adjSys)).symm (rightBridgeOf cS cT rC)).hom.naturality (ps.map u)
  have hε := adjSeq.counit.naturality u
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at hβ hε
  rw [← cancel_mono (cT.functor.map u), Category.assoc, ← Functor.map_comp, ← hε,
    Functor.map_comp, ← Category.assoc, ← hβ, Category.assoc, key, hsn]

/-- Natural transformations into `F ⋙ H₂` are determined by their composites with the counit
on the image of the right adjoint. -/
private theorem natTrans_ext_of_counit {A A' C D : Type*} [Category A] [Category A'] [Category C]
    [Category D] {F : A ⥤ A'} {G : A' ⥤ A} (adj : F ⊣ G) {H₁ : A ⥤ C} {H₂ : A' ⥤ D}
    {K : C ⥤ D} (σ σ' : H₁ ⋙ K ⟶ F ⋙ H₂)
    (h : ∀ N, σ.app (G.obj N) ≫ H₂.map (adj.counit.app N) =
      σ'.app (G.obj N) ≫ H₂.map (adj.counit.app N)) : σ = σ' := by
  ext Y
  have e (τ : H₁ ⋙ K ⟶ F ⋙ H₂) : τ.app Y =
      K.map (H₁.map (adj.unit.app Y)) ≫ τ.app (G.obj (F.obj Y)) ≫
        H₂.map (adj.counit.app (F.obj Y)) := by
    have hτ := τ.naturality (adj.unit.app Y)
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hτ
    rw [reassoc_of% hτ, ← H₂.map_comp, Adjunction.left_triangle_components,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [e σ, e σ', h]

end Abstract

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {T S : Scheme.{u}} (g : T ⟶ S)
  (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g)


private theorem levelIntrinsic_inv_counit (n : ℕ) (V : normalizedDVRModules l E T n) :
    (pullbackTensorLevelIntrinsic l E g n).inv.app
        ((coefficientProEtaleModuleDirectImage.{u, u} g
          (CommRingCat.of (ULift.{u + 1} (finiteCoefficientRing l E (n + 1))))).obj V) ≫
      (coefficientProEtaleModuleAdjunction.{u, u} g
        (CommRingCat.of (ULift.{u + 1} (finiteCoefficientRing l E (n + 1))))).counit.app V =
    (sfIntrinsicConstantModuleAdjunction g (finiteCoefficientRing l E (n + 1))).counit.app V := by
  let adj₁ := coefficientProEtaleModuleAdjunction.{u, u} g
    (CommRingCat.of (ULift.{u + 1} (finiteCoefficientRing l E (n + 1))))
  let adj₂ : sfIntrinsicPullback (finiteCoefficientRing l E (n + 1)) g ⊣
      coefficientProEtaleModuleDirectImage.{u, u} g
        (CommRingCat.of (ULift.{u + 1} (finiteCoefficientRing l E (n + 1)))) :=
    sfIntrinsicConstantModuleAdjunction g (finiteCoefficientRing l E (n + 1))
  have he : pullbackTensorLevelIntrinsic l E g n = adj₁.leftAdjointUniq adj₂ := by
    apply (pullbackTensorLevelIntrinsic_existsUnique l E g n).unique
      (pullbackTensorLevelIntrinsic_existsUnique l E g n).exists.choose_spec
    intro M U x
    exact congrArg (fun a ↦ a.val.app (op U) x)
      (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ M)
  rw [he]
  have h := Adjunction.leftAdjointUniq_hom_counit adj₁ adj₂
  have h' := congr_app h V
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h'
  rw [← h', Iso.inv_hom_id_app_assoc]

private theorem ordinaryEvaluation_inv_counit (n : ℕ) (N : coefficientSequenceModules l E T) :
    (pullbackTensorLevelIntrinsic l E g n).inv.app ((coefficientSequenceEvaluation l E S n).obj
        ((pullbackTensorSequenceDirect l E g).obj N)) ≫
      (pullbackTensorSequenceInverseEvaluation l E g n).hom.app
        ((pullbackTensorSequenceDirect l E g).obj N) ≫
      (coefficientSequenceEvaluation l E T n).map
        ((pullbackTensorSequenceAdjunction l E g).counit.app N) =
    (sfIntrinsicPullback (finiteCoefficientRing l E (n + 1)) g).map
        ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N) ≫
      (sfIntrinsicConstantModuleAdjunction g (finiteCoefficientRing l E (n + 1))).counit.app
        ((coefficientSequenceEvaluation l E T n).obj N) := by
  let adj₁ := coefficientProEtaleModuleAdjunction.{u, u} g
    (CommRingCat.of (ULift.{u + 1} (finiteCoefficientRing l E (n + 1))))
  have hs := (pullbackTensorSequenceInverseEvaluation_existsUnique l E g n).exists.choose_spec
    ((pullbackTensorSequenceDirect l E g).obj N)
  have hd := (pullbackTensorSequenceDirectEvaluation l E g n).hom.naturality
    ((pullbackTensorSequenceAdjunction l E g).counit.app N)
  have key : (pullbackTensorSequenceInverseEvaluation l E g n).hom.app
        ((pullbackTensorSequenceDirect l E g).obj N) ≫
      (coefficientSequenceEvaluation l E T n).map
        ((pullbackTensorSequenceAdjunction l E g).counit.app N) =
      (adj₁.homEquiv _ _).symm ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N) := by
    apply (adj₁.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right]
    erw [Equiv.apply_symm_apply, hs]
    rw [Category.assoc]
    dsimp only [Functor.comp_map] at hd
    erw [← hd]
    rw [← Category.assoc, ← Functor.map_comp, Adjunction.right_triangle_components]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  rw [key, Adjunction.homEquiv_counit]
  have hn : (pullbackTensorLevelIntrinsic l E g n).inv.app
    ((coefficientSequenceEvaluation l E S n).obj
        ((pullbackTensorSequenceDirect l E g).obj N)) ≫
      (coefficientProEtaleModulePullback.{u, u} g
        (CommRingCat.of (ULift.{u + 1} (finiteCoefficientRing l E (n + 1))))).map
        ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N) =
      (sfIntrinsicPullback (finiteCoefficientRing l E (n + 1)) g).map
        ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N) ≫
      (pullbackTensorLevelIntrinsic l E g n).inv.app
        ((coefficientProEtaleModuleDirectImage.{u, u} g
          (CommRingCat.of (ULift.{u + 1} (finiteCoefficientRing l E (n + 1))))).obj
            ((coefficientSequenceEvaluation l E T n).obj N)) :=
    ((pullbackTensorLevelIntrinsic l E g n).inv.naturality
      ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N)).symm
  rw [reassoc_of% hn]
  rw [levelIntrinsic_inv_counit]


/-- The bridge `ordinaryInverseBridge`, followed by the counit of the sequence adjunction, is the
system counit `systemCounit`. -/
theorem ordinaryInverseBridge_hom_counit (N : coefficientSequenceModules l E T) :
    (ordinaryInverseBridge l E g P).hom.app ((pullbackTensorSequenceDirect l E g).obj N) ≫
      (integralExceptionalCoordinates l E T).map
        ((pullbackTensorSequenceAdjunction l E g).counit.app N) =
    systemCounit l E g P N :=
  conjugate_rightBridgeOf_counit (integralExceptionalCoordinates l E S).asEquivalence
    (integralExceptionalCoordinates l E T).asEquivalence (pullbackTensorSequenceAdjunction l E g)
    P.systemAdj (asIso (rightComparison l E g P)) (systemCounit l E g P) (fun _ ↦ rfl)
    (fun f ↦ systemCounit_naturality l E g P f) N

/-- The inverse of the pro-étale level realization of the evaluation comparison. -/
def inverseLevelOrdinaryInv (n : ℕ) :
    coefficientSequenceEvaluation l E S n ⋙ sfIntrinsicPullback (finiteCoefficientRing l E
      (n + 1)) g ⟶
      pullbackTensorSequenceInverse l E g ⋙ coefficientSequenceEvaluation l E T n :=
  let τ₁ : coefficientSequenceEvaluation l E S n ⋙
        (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse ⋙
        ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g ⟶
      (integralExceptionalCoordinates l E S ⋙ coefficientEvaluation.{u + 1, u, u + 1}
          (J := Scheme.ProEt.topology S) (O := integralExceptionalIntegers l E)
          (ell := integralExceptionalUniformizer l E) n) ⋙
        integralExceptionalProRealization l E S n ⋙
        ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g :=
    Functor.whiskerRight (Functor.whiskerLeft (coefficientSequenceEvaluation l E S n)
      (integralExceptionalLevelFixed l E S n).inv) (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g)
  let τ₂ := Functor.whiskerLeft (integralExceptionalCoordinates l E S ⋙
    coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology S)
      (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n)
    (integralExceptionalProInverse l E g P n).hom
  let τ₃ := Functor.whiskerLeft (integralExceptionalCoordinates l E S)
    (Functor.whiskerRight (P.inverseEvaluation n).inv (integralExceptionalProRealization l E T n))
  let τ₄ := Functor.whiskerRight (ordinaryInverseBridge l E g P).hom
    (coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology T)
      (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n ⋙
      integralExceptionalProRealization l E T n)
  let τ₅ : (pullbackTensorSequenceInverse l E g ⋙ coefficientSequenceEvaluation l E T n) ⋙
        integralExceptionalLevel l E T n ⋙ integralExceptionalProRealization l E T n ⟶
      (pullbackTensorSequenceInverse l E g ⋙ coefficientSequenceEvaluation l E T n) ⋙
        (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse :=
    Functor.whiskerLeft _ (integralExceptionalLevelFixed l E T n).hom
  Functor.whiskerRight (τ₁ ≫ τ₂ ≫ τ₃ ≫ τ₄ ≫ τ₅)
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor ≫
    Functor.whiskerLeft _
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counit

private theorem inverseLevel_fixed_counit (n : ℕ) (N : coefficientSequenceModules l E T) :
    (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
        ((integralExceptionalLevelFixed l E S n).inv.app
          ((coefficientSequenceEvaluation l E S n).obj
          ((pullbackTensorSequenceDirect l E g).obj N))) ≫
      (integralExceptionalProInverse l E g P n).hom.app _ ≫
      (integralExceptionalProRealization l E T n).map ((P.inverseEvaluation n).inv.app
        ((integralExceptionalCoordinates l E S).obj ((pullbackTensorSequenceDirect l E g).obj N))) ≫
      (integralExceptionalProRealization l E T n).map
        ((coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology T)
          (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n).map
          ((ordinaryInverseBridge l E g P).hom.app ((pullbackTensorSequenceDirect l E g).obj N))) ≫
      (integralExceptionalLevelFixed l E T n).hom.app _ ≫
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceEvaluation l E T n).map
          ((pullbackTensorSequenceAdjunction l E g).counit.app N)) =
    (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
        ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
          ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N)) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
        ((integralExceptionalLevelFixed l E S n).inv.app
          ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).obj
            ((coefficientSequenceEvaluation l E T n).obj N))) ≫
      (integralExceptionalProInverse l E g P n).hom.app _ ≫
      (integralExceptionalProRealization l E T n).map
        (levelCounit l E g P n ((coefficientSequenceEvaluation l E T n).obj N)) ≫
      (integralExceptionalLevelFixed l E T n).hom.app _ := by
  have h₁ := (integralExceptionalLevelFixed l E T n).hom.naturality
    ((coefficientSequenceEvaluation l E T n).map
      ((pullbackTensorSequenceAdjunction l E g).counit.app N))
  have h₂ : (coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology T)
      (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n).map
        ((ordinaryInverseBridge l E g P).hom.app ((pullbackTensorSequenceDirect l E g).obj N)) ≫
      (integralExceptionalLevel l E T n).map ((coefficientSequenceEvaluation l E T n).map
        ((pullbackTensorSequenceAdjunction l E g).counit.app N)) =
      (P.inverseEvaluation n).hom.app
          ((integralExceptionalCoordinates l E S).obj
            ((pullbackTensorSequenceDirect l E g).obj N)) ≫
        (P.lift n).modules.map ((integralExceptionalLevel l E S n).map
          ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N)) ≫
        levelCounit l E g P n ((coefficientSequenceEvaluation l E T n).obj N) := by
    have hb := congrArg (coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology T)
      (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n).map
        (ordinaryInverseBridge_hom_counit l E g P N)
    rw [Functor.map_comp] at hb
    exact hb
  have h₄ := (integralExceptionalProInverse l E g P n).hom.naturality
    ((integralExceptionalLevel l E S n).map
      ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N))
  have h₅ := (integralExceptionalLevelFixed l E S n).inv.naturality
    ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₁ h₄ h₅
  rw [← h₁, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h₂,
    Iso.inv_hom_id_app_assoc, Functor.map_comp, Category.assoc, ← reassoc_of% h₄,
    ← Functor.map_comp_assoc, ← h₅, Functor.map_comp_assoc]
  rfl

private theorem inverseLevelOrdinaryInv_counit (n : ℕ) (N : coefficientSequenceModules l E T) :
    (inverseLevelOrdinaryInv l E g P n).app ((pullbackTensorSequenceDirect l E g).obj N) ≫
      (coefficientSequenceEvaluation l E T n).map
        ((pullbackTensorSequenceAdjunction l E g).counit.app N) =
    (sfIntrinsicPullback (finiteCoefficientRing l E (n + 1)) g).map
        ((pullbackTensorSequenceDirectEvaluation l E g n).hom.app N) ≫
      (sfIntrinsicConstantModuleAdjunction g (finiteCoefficientRing l E (n + 1))).counit.app
        ((coefficientSequenceEvaluation l E T n).obj N) := by
  have hc := (sfIntrinsicModuleEquivalence T
    (Padic.coefficientExtensionRing l E (n + 1))).counit.naturality
      ((coefficientSequenceEvaluation l E T n).map
        ((pullbackTensorSequenceAdjunction l E g).counit.app N))
  have hf := congrArg (sfIntrinsicModuleEquivalence T
    (Padic.coefficientExtensionRing l E (n + 1))).functor.map
      (inverseLevel_fixed_counit l E g P n N)
  have hk := levelCounit_counit l E g P n ((coefficientSequenceEvaluation l E T n).obj N)
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hc
  simp only [Functor.map_comp] at hf hk
  simp only [inverseLevelOrdinaryInv, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.map_comp, Category.assoc]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  rw [← hc]
  erw [reassoc_of% hf]
  exact congrArg (fun k ↦ _ ≫ k) hk

/-- The ordinary evaluation comparison of sequence pullback is the pro-étale level
realization. -/
theorem inverseLevelOrdinary_eq (n : ℕ) (Y : coefficientSequenceModules l E S) :
    (pullbackTensorLevelIntrinsic l E g n).inv.app ((coefficientSequenceEvaluation l E S n).obj Y) ≫
      (pullbackTensorSequenceInverseEvaluation l E g n).hom.app Y =
    (inverseLevelOrdinaryInv l E g P n).app Y := by
  have h := natTrans_ext_of_counit (pullbackTensorSequenceAdjunction l E g)
    (Functor.whiskerLeft (coefficientSequenceEvaluation l E S n)
        (pullbackTensorLevelIntrinsic l E g n).inv ≫
      (pullbackTensorSequenceInverseEvaluation l E g n).hom)
    (inverseLevelOrdinaryInv l E g P n) (fun N ↦ by
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
      rw [ordinaryEvaluation_inv_counit, inverseLevelOrdinaryInv_counit])
  exact congr_app h Y

end WeilConjectures.ExceptionalIntegralReconstruction
