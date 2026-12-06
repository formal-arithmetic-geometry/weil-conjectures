/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelAdjunctionRealization
public import WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicDerivedPullbackSquare
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelChase
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleRealization

/-!
# Finite evaluation of sequence pullback through pro-étale realizations

For a morphism `g : T ⟶ S` and a derived pro-étale image `PD` of `g`, the level-`n` evaluation
of sequence pullback on `coordinates⁻¹ N` is identified with the finite pullback of the
evaluation of `coordinates⁻¹ N`, using only the pro-étale construction `PD`: the derived inverse
bridge `derivedInverseBridge`, the coordinate/evaluation comparisons
`integralExceptionalCoordinatesInvFixed`, the inverse-image evaluation of `PD`, the level
realization `integralExceptionalProLevelInverse` and the intrinsic pullback square.

## Main definitions

* `derivedInverseCoordinates`: sequence pullback of `coordinates⁻¹ N` is `coordinates⁻¹` of the
  pro-étale inverse image of `N`.
* `derivedInverseLevelFixed`, `derivedInverseLevelRealization`: the level-`n` evaluation of
  sequence pullback of `coordinates⁻¹ N` is the pullback of the evaluation of `coordinates⁻¹ N`,
  on fixed and on intrinsic pro-étale sheaves.

## Main statements

* `pullbackTensorDerivedEvaluation_hom_app_coordinatesInv`: the evaluation comparison of
  sequence pullback is `derivedInverseLevelRealization`.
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
  {T S : Scheme.{u}} (g : T ⟶ S)
  {P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g}
  {PS : ExceptionalProEvaluation S (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PT : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (PD : SheafOfModules.CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
    (J := ProEt.topology S) (K := ProEt.topology T) _ _ _ _ _ P PS PT)

/-- Sequence pullback of `coordinates⁻¹ N` is `coordinates⁻¹` of the pro-étale inverse image. -/
def derivedInverseCoordinates
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (pull l E g).obj ((coordinates l E S).inverse.obj N) ≅
      (coordinates l E T).inverse.obj (PD.system.inverse.obj N) :=
  (coordinates l E T).unitIso.app _ ≪≫
    (coordinates l E T).inverse.mapIso
      ((derivedInverseBridge l E g PD).symm.app ((coordinates l E S).inverse.obj N) ≪≫
        PD.system.inverse.mapIso ((coordinates l E S).counitIso.app N))

/-- The level-`n` evaluation of sequence pullback of `coordinates⁻¹ N`, on fixed pro-étale
sheaves, is the fixed pullback of the evaluation of `coordinates⁻¹ N`. -/
def derivedInverseLevelFixed (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
      ((coefficientSequenceDerivedEvaluation l E T n).obj
        ((pull l E g).obj ((coordinates l E S).inverse.obj N))) ≅
    (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.obj
      ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
        ((coefficientSequenceDerivedEvaluation l E S n).obj
          ((coordinates l E S).inverse.obj N))) :=
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapIso
      ((coefficientSequenceDerivedEvaluation l E T n).mapIso
        (derivedInverseCoordinates l E g PD N)) ≪≫
    integralExceptionalCoordinatesInvFixed l E T PT (PD.system.inverse.obj N) n ≪≫
    (integralExceptionalProRealization l E T n).mapDerivedCategory.mapIso
      ((PD.inverseEvaluation n).app N) ≪≫
    (integralExceptionalProLevelInverse l E g P n (PD.level n)).app ((PS.evaluation n).obj N) ≪≫
    (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.mapIso
      (integralExceptionalCoordinatesInvFixed l E S PS N n).symm

/-- The level-`n` evaluation of sequence pullback of `coordinates⁻¹ N` is the finite pullback
of the evaluation of `coordinates⁻¹ N`: `derivedInverseLevelFixed`, transported to intrinsic
sheaves. -/
def derivedInverseLevelRealization (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E T n).obj
        ((pull l E g).obj ((coordinates l E S).inverse.obj N)) ≅
      (finiteDerivedPullback l E n g).obj ((coefficientSequenceDerivedEvaluation l E S n).obj
        ((coordinates l E S).inverse.obj N)) :=
  let A := Padic.coefficientExtensionRing l E (n + 1)
  (sfIntrinsicDerivedEquivalence T A).counitIso.symm.app _ ≪≫
    (sfIntrinsicDerivedEquivalence T A).functor.mapIso (derivedInverseLevelFixed l E g PD n N) ≪≫
    (sfIntrinsicDerivedPullbackSquare A g).app _ ≪≫
    (finiteDerivedPullback l E n g).mapIso ((sfIntrinsicDerivedEquivalence S A).counitIso.app _)

private theorem fixedChase {C : Type*} [Category C] {A₀ A₁ A₂ A₃ A₄ B B' R U U' V : C}
    {i₁ : A₀ ⟶ A₁} {i₂ : A₁ ⟶ A₂} {i₃ : A₂ ⟶ A₃} {b : A₃ ⟶ B} {c : A₀ ⟶ A₄} {d : A₄ ⟶ B}
    {e : B ⟶ B'} {Bp : C} {p : A₄ ⟶ Bp} {q : Bp ⟶ B'} {r : B' ⟶ R} {Rs : C} {s : Bp ⟶ Rs}
    {t : Rs ⟶ R} {w : R ⟶ U} {Ux : C} {x : Rs ⟶ Ux} {z : Ux ⟶ U} {z' : U ⟶ U'} {v : U' ⟶ V}
    {m : Ux ⟶ V} {a : A₀ ⟶ A₃} (ha : i₁ ≫ i₂ ≫ i₃ = a) (h₁ : a ≫ b = c ≫ d) (h₂ : d ≫ e = p ≫ q)
      (h₃ : q ≫ r = s ≫ t)
    (h₄ : t ≫ w = x ≫ z) (h₅ : z ≫ z' ≫ v = m) :
    i₁ ≫ i₂ ≫ i₃ ≫ b ≫ e ≫ r ≫ w ≫ z' ≫ v = c ≫ p ≫ s ≫ x ≫ m := by
  rw [reassoc_of% ha, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅]

/-- `derivedInverseLevelFixed` is a component of `derivedInverseLevelFixedNat`. -/
theorem derivedInverseLevelFixed_eq (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (derivedInverseLevelFixed l E g PD n N).hom =
      (derivedInverseLevelFixedNat l E g PD n).app ((coordinates l E S).inverse.obj N) := by
  simp only [derivedInverseLevelFixed, derivedInverseCoordinates,
    integralExceptionalCoordinatesInvFixed,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Iso.trans_inv, Iso.symm_inv, Functor.map_comp, Category.assoc, derivedInverseLevelFixedNat,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  let M := (coordinates l E S).inverse.obj N
  let φ := (coordinates l E T).unitIso.hom.app ((pull l E g).obj M) ≫
    (coordinates l E T).inverse.map ((derivedInverseBridge l E g PD).inv.app M ≫
      PD.system.inverse.map ((coordinates l E S).counitIso.hom.app N))
  have hn : (integralExceptionalProRealization l E T n).mapDerivedCategory.map
      ((PT.evaluation n).map ((coordinates l E T).functor.map φ)) ≫
      (integralExceptionalCoordinatesFixed l E T PT
        ((coordinates l E T).inverse.obj (PD.system.inverse.obj N)) n).hom =
      (integralExceptionalCoordinatesFixed l E T PT ((pull l E g).obj M) n).hom ≫
      (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E T n).map φ) :=
    integralExceptionalCoordinatesFixed_naturality l E T PT φ n
  have h₁ : (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E
    (n + 1))).inverse.map
      ((coefficientSequenceDerivedEvaluation l E T n).map φ) ≫
      (integralExceptionalCoordinatesFixed l E T PT
        ((coordinates l E T).inverse.obj (PD.system.inverse.obj N)) n).inv =
      (integralExceptionalCoordinatesFixed l E T PT ((pull l E g).obj M) n).inv ≫
        (integralExceptionalProRealization l E T n).mapDerivedCategory.map
          ((PT.evaluation n).map ((coordinates l E T).functor.map φ)) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
  have h₂ : (integralExceptionalProRealization l E T n).mapDerivedCategory.map
      ((PT.evaluation n).map ((coordinates l E T).functor.map φ)) ≫
      (integralExceptionalProRealization l E T n).mapDerivedCategory.map ((PT.evaluation n).map
        ((coordinates l E T).counitIso.hom.app (PD.system.inverse.obj N))) =
      (PT.evaluation n ⋙ (integralExceptionalProRealization l E T n).mapDerivedCategory).map
          ((derivedInverseBridge l E g PD).inv.app M) ≫
        (integralExceptionalProRealization l E T n).mapDerivedCategory.map ((PT.evaluation n).map
          (PD.system.inverse.map ((coordinates l E S).counitIso.hom.app N))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, Functor.comp_map, ← Functor.map_comp,
      ← Functor.map_comp]
    congr 2
    simp [φ]
  have ha : (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E
    (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E T n).map
          ((coordinates l E T).unitIso.hom.app ((pull l E g).obj M))) ≫
      (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E T n).map
          ((coordinates l E T).inverse.map ((derivedInverseBridge l E g PD).inv.app M))) ≫
      (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E T n).map ((coordinates l E T).inverse.map
          (PD.system.inverse.map ((coordinates l E S).counitIso.hom.app N)))) =
      (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E T n).map φ) := by
    simp only [φ, Functor.map_comp]
  have h₃ := congrArg (integralExceptionalProRealization l E T n).mapDerivedCategory.map
    ((PD.inverseEvaluation n).hom.naturality ((coordinates l E S).counitIso.hom.app N))
  have h₄ := (integralExceptionalProLevelInverse l E g P n (PD.level n)).hom.naturality
    ((PS.evaluation n).map ((coordinates l E S).counitIso.hom.app N))
  simp only [Functor.comp_map, Functor.map_comp] at h₃ h₄
  have h₅ : (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
        ((integralExceptionalProRealization l E S n).mapDerivedCategory.map
          ((PS.evaluation n).map ((coordinates l E S).counitIso.hom.app N))) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
        ((integralExceptionalProRealization l E S n).mapDerivedCategory.map
          ((PS.evaluation n).map ((coordinates l E S).counitIso.inv.app N))) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
        (integralExceptionalCoordinatesFixed l E S PS M n).hom =
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
        ((coordinatesFixedIso l E S PS n).hom.app M) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp_assoc, ← Functor.map_comp,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rfl
  exact fixedChase ha h₁ h₂ h₃ h₄ h₅

/-- `derivedInverseLevelRealization` is a component of `derivedInverseLevelNat`. -/
theorem derivedInverseLevelRealization_eq (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (derivedInverseLevelRealization l E g PD n N).hom =
      (derivedInverseLevelNat l E g PD n).app ((coordinates l E S).inverse.obj N) := by
  simp only [derivedInverseLevelRealization, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Functor.mapIso_hom, derivedInverseLevelFixed_eq, derivedInverseLevelNat,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rfl



/-- At level `n`, the evaluation comparison of sequence pullback is, on `coordinates⁻¹ N`, the
pro-étale identification `derivedInverseLevelRealization`. -/
theorem pullbackTensorDerivedEvaluation_hom_app_coordinatesInv (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (pullbackTensorDerivedEvaluation l E g n).hom.app ((coordinates l E S).inverse.obj N) =
      (derivedInverseLevelRealization l E g PD n N).hom := by
  rw [derivedInverseLevelRealization_eq, derivedInverseLevelNat_eq]

end WeilConjectures.ExceptionalIntegralReconstruction
