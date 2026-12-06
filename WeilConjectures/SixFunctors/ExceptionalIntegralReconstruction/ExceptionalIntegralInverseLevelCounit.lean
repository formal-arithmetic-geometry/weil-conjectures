/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseImageBridge
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProBaseChangeRealization

/-!
# The intrinsic pullback counit through a pro-étale ordinary image

For a morphism `g : T ⟶ S` and a pro-étale ordinary image `P` of `g`, the counit of the
intrinsic finite adjunction `sfIntrinsicConstantModuleAdjunction g` is expressed through the
level counit `levelCounit` of `P`, the realization `integralExceptionalProInverse` of the level
inverse image of `P` and the fixed comparisons `integralExceptionalLevelFixed`
(`levelCounit_counit`).

## Implementation details

Transposing through the finite adjunctions reduces the statement to the comparison
`levelDirectGamma` of direct images, which is checked on scalar-unit sections at realized
objects and transported to all objects by naturality.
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

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {T S : Scheme.{u}} (g : T ⟶ S)
  (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g)

private theorem fixedUnit_inv_apply (W : Scheme.{u}) (n : ℕ)
    (M : Sheaf (ProEt.topology W)
      (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))
    (U : W.ProEtᵒᵖ) (m : M.obj.obj U) :
    ((integralExceptionalFixedUnit l E W n).inv.app M).hom.app U m =
      sfIntrinsicRealizationUnit W (Padic.coefficientExtensionRing l E (n + 1)) M U m := by
  have h := (integralExceptionalFixedUnit_existsUnique l E W n).exists.choose_spec M U m
  have h' := congrArg (fun x ↦ ((integralExceptionalFixedUnit l E W n).inv.app M).hom.app U x) h
  dsimp only at h'
  rw [← h']
  exact (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.hom.app U)
    ((integralExceptionalFixedUnit l E W n).hom_inv_id_app M)) _)

private theorem directImageComparison_inv_apply (n : ℕ)
    (M : Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))
    (U : S.ProEtᵒᵖ) (m : M.obj.obj ((proEtaleBaseChange g).op.obj U)) :
    ((sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).inv.app
      M).val.app U (sfIntrinsicRealizationUnit S (Padic.coefficientExtensionRing l E (n + 1))
        ((ProEtale.lowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).obj M) U m) =
      sfIntrinsicRealizationUnit T (Padic.coefficientExtensionRing l E (n + 1)) M
        ((proEtaleBaseChange g).op.obj U) m := by
  have h := (sfIntrinsicDirectImageComparison_existsUnique g
    (Padic.coefficientExtensionRing l E (n + 1))).exists.choose_spec M U m
  have h' := congrArg (fun x ↦ ((sfIntrinsicDirectImageComparison g
    (Padic.coefficientExtensionRing l E (n + 1))).inv.app M).val.app U x) h
  dsimp only at h'
  rw [← h']
  exact (ConcreteCategory.congr_hom (congrArg (fun f ↦ f.val.app U)
    ((sfIntrinsicDirectImageComparison g
      (Padic.coefficientExtensionRing l E (n + 1))).hom_inv_id_app M)) _)

private theorem levelCounit_transpose_underlying (n : ℕ) (V : normalizedDVRModules l E T n) :
    (modSets (quotientRing l E S n)).map ((P.levelAdj n).homEquiv _ _
        (levelCounit l E g P n V)) ≫ (P.rightUnderlying n).hom.app _ =
      (directLevelUnderlying l E g n V).hom := by
  have hU := P.levelTranspose n _ _ (levelCounit l E g P n V)
  refine hU.trans ?_
  have hc := levelCounit_underlying l E g P n V
  erw [hc, Iso.inv_hom_id_app_assoc]
  erw [← Adjunction.homEquiv_counit, Equiv.apply_symm_apply]

private theorem levelCounit_transpose_apply (n : ℕ) (V : normalizedDVRModules l E T n)
    (U : S.ProEtᵒᵖ) (x : ((modSets (quotientRing l E S n)).obj
      ((integralExceptionalLevel l E S n).obj ((levelDirect l E g n).obj V))).obj.obj U) :
    ((P.rightUnderlying n).hom.app ((integralExceptionalLevel l E T n).obj V)).hom.app U
      (((modSets (quotientRing l E S n)).map
        ((P.levelAdj n).homEquiv _ _ (levelCounit l E g P n V))).hom.app U x) = x :=
  congrArg (fun f ↦ f.hom.app U x) (levelCounit_transpose_underlying l E g P n V)

private theorem levelCounit_core (n : ℕ) (V₀ : Sheaf (ProEt.topology T)
    (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))) :
    (integralExceptionalProRealization l E S n).map ((integralExceptionalLevel l E S n).map
      ((sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).inv.app
        V₀)) ≫
    (integralExceptionalProRealization l E S n).map ((P.levelAdj n).homEquiv _ _
      (levelCounit l E g P n ((sfIntrinsicModuleEquivalence T
        (Padic.coefficientExtensionRing l E (n + 1))).functor.obj V₀))) ≫
    (integralExceptionalProRight l E g P n).hom.app _ ≫
    (ProEtale.lowerStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
      ((integralExceptionalFixedUnit l E T n).hom.app V₀) =
    (integralExceptionalFixedUnit l E S n).hom.app _ := by
  rw [← cancel_epi ((integralExceptionalFixedUnit l E S n).inv.app _), Iso.inv_hom_id_app]
  ext W m
  let A := Padic.coefficientExtensionRing l E (n + 1)
  let ι := sfIntrinsicModuleEquivalence T A
  let f₂ := (P.levelAdj n).homEquiv _ _ (levelCounit l E g P n (ι.functor.obj V₀))
  let f₃ := (integralExceptionalProRight l E g P n).hom.app
    ((integralExceptionalLevel l E T n).obj (ι.functor.obj V₀))
  let f₄ := (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) g).map
    ((integralExceptionalFixedUnit l E T n).hom.app V₀)
  let y := sfIntrinsicRealizationUnit T A V₀ ((proEtaleBaseChange g).op.obj W) m
  have e₁ := directImageComparison_inv_apply l E g n V₀ W m
  have e₃ : f₃.hom.app W ((integralExceptionalProRealization l E S n).map f₂ |>.hom.app W y) =
      y :=
    ((integralExceptionalProRight_existsUnique l E g P n).exists.choose_spec _ W _).trans
      (levelCounit_transpose_apply l E g P n (ι.functor.obj V₀) W y)
  have e₄ : f₄.hom.app W y = m :=
    (integralExceptionalFixedUnit_existsUnique l E T n).exists.choose_spec V₀ _ m
  have e₀ := fixedUnit_inv_apply l E S n
    ((ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) g).obj V₀) W m
  refine Eq.trans ?_ ((congrArg (fun z ↦ f₄.hom.app W (f₃.hom.app W
    ((integralExceptionalProRealization l E S n).map f₂ |>.hom.app W z))) e₁).trans
      ((congrArg (fun z ↦ f₄.hom.app W z) e₃).trans e₄))
  exact congrArg (fun z ↦ f₄.hom.app W (f₃.hom.app W
    ((integralExceptionalProRealization l E S n).map f₂ |>.hom.app W
      (((sfIntrinsicDirectImageComparison g A).inv.app V₀).val.app W z)))) e₀

/-- The scalar-unit normalized fixed comparison at a realized object. -/
private theorem levelFixed_hom_app_functor (W : Scheme.{u}) (n : ℕ)
    (M : Sheaf (ProEt.topology W)
      (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))) :
    (integralExceptionalLevelFixed l E W n).hom.app
        ((sfIntrinsicModuleEquivalence W (Padic.coefficientExtensionRing l E (n + 1))).functor.obj
          M) =
      (integralExceptionalFixedUnit l E W n).hom.app M ≫
        (sfIntrinsicModuleEquivalence W (Padic.coefficientExtensionRing l E
          (n + 1))).unit.app M := by
  have h : (integralExceptionalLevelFixed l E W n).hom.app
      ((sfIntrinsicModuleEquivalence W (Padic.coefficientExtensionRing l E (n + 1))).functor.obj
        M) ≫ (sfIntrinsicModuleEquivalence W
          (Padic.coefficientExtensionRing l E (n + 1))).unitIso.inv.app M =
      (integralExceptionalFixedUnit l E W n).hom.app M :=
    (integralExceptionalLevelFixed_existsUnique l E W n).exists.choose_spec M
  rw [← h]
  simp

private theorem levelFixed_inv_app_functor (W : Scheme.{u}) (n : ℕ)
    (M : Sheaf (ProEt.topology W)
      (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))) :
    (integralExceptionalLevelFixed l E W n).inv.app
        ((sfIntrinsicModuleEquivalence W (Padic.coefficientExtensionRing l E (n + 1))).functor.obj
          M) =
      (sfIntrinsicModuleEquivalence W (Padic.coefficientExtensionRing l E (n + 1))).unitInv.app M ≫
        (integralExceptionalFixedUnit l E W n).inv.app M := by
  rw [← cancel_epi ((integralExceptionalLevelFixed l E W n).hom.app _), Iso.hom_inv_id_app,
    levelFixed_hom_app_functor]
  simp

/-- The comparison `Γ_V : ι_S⁻¹(D V) ⟶ g_*(ι_T⁻¹ V)` of fixed and level direct images. -/
private def levelDirectGamma (n : ℕ) (V : normalizedDVRModules l E T n) :
    (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
        ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).obj V) ⟶
      (ProEtale.lowerStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).obj
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          V) :=
  (integralExceptionalLevelFixed l E S n).inv.app _ ≫
    (integralExceptionalProRealization l E S n).map ((P.levelAdj n).homEquiv _ _
      (levelCounit l E g P n V)) ≫
    (integralExceptionalProRight l E g P n).hom.app _ ≫
    (ProEtale.lowerStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
      ((integralExceptionalLevelFixed l E T n).hom.app V)

private theorem levelDirectGamma_functor (n : ℕ) (V₀ : Sheaf (ProEt.topology T)
    (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))) :
    levelDirectGamma l E g P n
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.obj
          V₀) =
      (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
          ((sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).hom.app
            V₀) ≫
        (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).unitInv.app
          _ ≫
        (ProEtale.lowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
          ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).unit.app
            V₀) := by
  have hn := (integralExceptionalLevelFixed l E S n).inv.naturality
    ((sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).inv.app V₀)
  have hc := levelCounit_core l E g P n V₀
  have hf : (integralExceptionalLevelFixed l E S n).inv.app
      ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).obj
        ((sfIntrinsicModuleEquivalence T
          (Padic.coefficientExtensionRing l E (n + 1))).functor.obj V₀)) =
      (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
          ((sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).hom.app
            V₀) ≫
        (integralExceptionalLevelFixed l E S n).inv.app
          ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).functor.obj
            ((ProEtale.lowerStar (ModuleCat.{u + 1}
              (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).obj V₀)) ≫
        (integralExceptionalProRealization l E S n).map ((integralExceptionalLevel l E S n).map
          ((sfIntrinsicDirectImageComparison g
            (Padic.coefficientExtensionRing l E (n + 1))).inv.app V₀)) := by
    erw [← hn]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rfl
  rw [levelDirectGamma, hf, levelFixed_inv_app_functor, levelFixed_hom_app_functor]
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% hc]
  simp

private theorem levelDirectGamma_key_functor (n : ℕ) (V₀ : Sheaf (ProEt.topology T)
    (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))) :
    (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).counitInv.app
        ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).obj
          ((sfIntrinsicModuleEquivalence T
            (Padic.coefficientExtensionRing l E (n + 1))).functor.obj V₀)) ≫
      (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        (levelDirectGamma l E g P n ((sfIntrinsicModuleEquivalence T
            (Padic.coefficientExtensionRing l E (n + 1))).functor.obj V₀)) ≫
      (sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).inv.app
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          ((sfIntrinsicModuleEquivalence T
            (Padic.coefficientExtensionRing l E (n + 1))).functor.obj V₀)) ≫
      (proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).map
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counit.app
          ((sfIntrinsicModuleEquivalence T
            (Padic.coefficientExtensionRing l E (n + 1))).functor.obj V₀)) = 𝟙 _ := by
  have hd := (sfIntrinsicDirectImageComparison g
    (Padic.coefficientExtensionRing l E (n + 1))).inv.naturality
      ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).unit.app V₀)
  rw [levelDirectGamma_functor]
  simp only [Functor.map_comp, Equivalence.fun_inv_map, Category.assoc]
  erw [reassoc_of% hd]
  simp only [Functor.id_obj]
  rw [← Functor.map_comp, Equivalence.functor_unit_comp, CategoryTheory.Functor.map_id]
  simp

private theorem levelDirectGamma_naturality (n : ℕ) {V V' : normalizedDVRModules l E T n}
    (h : V ⟶ V') :
    levelDirectGamma l E g P n V ≫
        (ProEtale.lowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
          ((sfIntrinsicModuleEquivalence T
            (Padic.coefficientExtensionRing l E (n + 1))).inverse.map h) =
      (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
          ((proEtaleConstantModuleDirectImage g
            (Padic.coefficientExtensionRing l E (n + 1))).map h) ≫
        levelDirectGamma l E g P n V' := by
  have h₁ := (integralExceptionalLevelFixed l E T n).hom.naturality h
  have h₂ := (integralExceptionalProRight l E g P n).hom.naturality
    ((integralExceptionalLevel l E T n).map h)
  have h₃ := (integralExceptionalLevelFixed l E S n).inv.naturality
    ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).map h)
  have h₄ : (P.levelAdj n).homEquiv _ _ (levelCounit l E g P n V) ≫
      (P.right n).map ((integralExceptionalLevel l E T n).map h) =
      (integralExceptionalLevel l E S n).map ((levelDirect l E g n).map h) ≫
        (P.levelAdj n).homEquiv _ _ (levelCounit l E g P n V') := by
    rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left,
      levelCounit_naturality]
  simp only [levelDirectGamma, Category.assoc]
  dsimp only [Functor.comp_map] at h₁ h₂ h₃
  rw [← Functor.map_comp, ← h₁, Functor.map_comp]
  erw [← reassoc_of% h₂]
  rw [← Functor.map_comp_assoc]
  erw [h₄]
  rw [Functor.map_comp_assoc]
  rw [reassoc_of% h₃]
  rfl

private theorem levelDirectGamma_key_naturality (n : ℕ) {V V' : normalizedDVRModules l E T n}
    (h : V ⟶ V') :
    ((sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).counitInv.app
        ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).obj V) ≫
      (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        (levelDirectGamma l E g P n V) ≫
      (sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).inv.app
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          V) ≫
      (proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).map
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counit.app
          V)) ≫
      (proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).map h =
    (proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).map h ≫
      (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).counitInv.app
        ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E
          (n + 1))).obj V') ≫
      (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        (levelDirectGamma l E g P n V') ≫
      (sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).inv.app
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          V') ≫
      (proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).map
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counit.app
          V') := by
  have h₁ := (sfIntrinsicModuleEquivalence T
    (Padic.coefficientExtensionRing l E (n + 1))).counit.naturality h
  have h₂ := (sfIntrinsicDirectImageComparison g
    (Padic.coefficientExtensionRing l E (n + 1))).inv.naturality
      ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.map h)
  have h₃ := congrArg (sfIntrinsicModuleEquivalence S
    (Padic.coefficientExtensionRing l E (n + 1))).functor.map
      (levelDirectGamma_naturality l E g P n h)
  have h₄ := (sfIntrinsicModuleEquivalence S
    (Padic.coefficientExtensionRing l E (n + 1))).counitInv.naturality
      ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).map h)
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h₁ h₂ h₃ h₄
  simp only [Functor.map_comp, Category.assoc] at h₃ ⊢
  rw [← Functor.map_comp, ← h₁, Functor.map_comp]
  erw [← reassoc_of% h₂]
  rw [← Functor.map_comp_assoc, levelDirectGamma_naturality, Functor.map_comp_assoc]
  erw [← reassoc_of% h₄]

private theorem levelDirectGamma_key (n : ℕ) (V : normalizedDVRModules l E T n) :
    (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).counitInv.app
        ((proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).obj V) ≫
      (sfIntrinsicModuleEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        (levelDirectGamma l E g P n V) ≫
      (sfIntrinsicDirectImageComparison g (Padic.coefficientExtensionRing l E (n + 1))).inv.app
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
          V) ≫
      (proEtaleConstantModuleDirectImage g (Padic.coefficientExtensionRing l E (n + 1))).map
        ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counit.app
          V) = 𝟙 _ := by
  have h := levelDirectGamma_key_naturality l E g P n
    ((sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counit.app V)
  dsimp only [Functor.comp_obj, Functor.id_obj] at h
  rw [levelDirectGamma_key_functor] at h
  erw [Category.id_comp] at h
  rw [← cancel_epi ((proEtaleConstantModuleDirectImage g
    (Padic.coefficientExtensionRing l E (n + 1))).map ((sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).counit.app V))]
  erw [Category.comp_id]
  exact h.symm

/-- Transposing through `integralExceptionalProInverse`: it is the mate of
`integralExceptionalProRight`. -/
theorem proInverse_homEquiv (n : ℕ)
    {X : coefficientLevelModules (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n}
    {Y : coefficientLevelModules (J := Scheme.ProEt.topology T)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n}
    (h : (P.lift n).modules.obj X ⟶ Y) :
    (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).homEquiv _ _
      ((integralExceptionalProInverse l E g P n).hom.app X ≫
        (integralExceptionalProRealization l E T n).map h) =
      (integralExceptionalProRealization l E S n).map ((P.levelAdj n).homEquiv _ _ h) ≫
        (integralExceptionalProRight l E g P n).hom.app Y := by
  have hu := unit_mateEquiv_symm (P.levelAdj n) (ProEtale.upperStarLowerStarAdjunction
    (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g)
    (integralExceptionalProRight l E g P n).hom X
  have hn := (integralExceptionalProRight l E g P n).hom.naturality h
  dsimp only [Functor.comp_map, Functor.comp_obj] at hu hn
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Adjunction.homEquiv_unit, Functor.map_comp,
    Category.assoc]
  erw [hn, ← reassoc_of% hu]

private theorem toAdjunction_homEquiv_map_counit {C D : Type*} [Category C] [Category D]
    (e : C ≌ D)
    {X : C} {Y : D} (f : X ⟶ e.inverse.obj Y) :
    e.toAdjunction.homEquiv X Y (e.functor.map f ≫ e.counit.app Y) = f := by
  rw [Adjunction.homEquiv_unit]
  simp

/-- The counit of the intrinsic finite adjunction, through the level counit of `P`. -/
theorem levelCounit_counit (n : ℕ) (V : normalizedDVRModules l E T n) :
    (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        ((ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
            ((integralExceptionalLevelFixed l E S n).inv.app
              ((proEtaleConstantModuleDirectImage g
                (Padic.coefficientExtensionRing l E (n + 1))).obj V)) ≫
          (integralExceptionalProInverse l E g P n).hom.app _ ≫
          (integralExceptionalProRealization l E T n).map (levelCounit l E g P n V) ≫
          (integralExceptionalLevelFixed l E T n).hom.app V) ≫
      (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counit.app V =
    (sfIntrinsicConstantModuleAdjunction g (Padic.coefficientExtensionRing l E (n + 1))).counit.app
      V := by
  have hA2 : (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).homEquiv _ _
      ((ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
            ((integralExceptionalLevelFixed l E S n).inv.app
              ((proEtaleConstantModuleDirectImage g
                (Padic.coefficientExtensionRing l E (n + 1))).obj V)) ≫
          (integralExceptionalProInverse l E g P n).hom.app _ ≫
          (integralExceptionalProRealization l E T n).map (levelCounit l E g P n V) ≫
          (integralExceptionalLevelFixed l E T n).hom.app V) = levelDirectGamma l E g P n V := by
    rw [Adjunction.homEquiv_naturality_left, ← Category.assoc,
      Adjunction.homEquiv_naturality_right]
    dsimp only [Functor.comp_obj]
    rw [proInverse_homEquiv]
    simp only [levelDirectGamma, Category.assoc]
  apply ((sfIntrinsicConstantModuleAdjunction g
    (Padic.coefficientExtensionRing l E (n + 1))).homEquiv _ _).injective
  conv_rhs => rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
  rw [sfIntrinsicConstantModuleAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  erw [Equiv.trans_apply, Equiv.trans_apply]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  erw [toAdjunction_homEquiv_map_counit
    (sfIntrinsicModuleEquivalence T (Padic.coefficientExtensionRing l E (n + 1)))]
  dsimp only [Equivalence.symm_functor]
  rw [hA2, Adjunction.homEquiv_unit]
  simp only [Equivalence.symm_inverse, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.id_comp, Category.assoc]
  erw [Category.comp_id]
  exact levelDirectGamma_key l E g P n V

end WeilConjectures.ExceptionalIntegralReconstruction
