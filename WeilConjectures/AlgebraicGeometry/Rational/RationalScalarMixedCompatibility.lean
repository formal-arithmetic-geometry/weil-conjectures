/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Rational.RationalScalarMixedOrdinaryCompatibility
public import WeilConjectures.AlgebraicGeometry.Rational.RationalModuleRealizationMap
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarAmbientOperations

/-! # Compatibility of the mixed rational square on integral objects

After the completion units cancel against the strict scalar comparison, the mixed square is an
equation of ordinary derived comparisons, which is checked on K-flat representatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Scheme

attribute [local irreducible] Functor.sheafPullbackConstruction.sheafPullback
  proEtaleRingInverseImageComp LocallyRingedSpace.comp PresheafedSpace.comp

variable (l : ℕ) [Fact l.Prime]
variable (E F : Type u) [Field E] [Field F]
  [Algebra ℚ_[l] E] [Algebra ℚ_[l] F]
  [FiniteDimensional ℚ_[l] E] [FiniteDimensional ℚ_[l] F]
variable (i : E →ₐ[ℚ_[l]] F)
variable {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
  [Fact (∃ n : ℕ, topologicalKrullDim X ≤ n)]
  [Fact (∃ n : ℕ, topologicalKrullDim Y ≤ n)]
  [Fact (∀ x : X, IsUnit (l : X.presheaf.stalk x))]
  [Fact (∀ y : Y, IsUnit (l : Y.presheaf.stalk y))]
variable (g : X ⟶ Y)

omit [IsNoetherian X] [IsNoetherian Y]
  [Fact (∃ n : ℕ, topologicalKrullDim X ≤ n)]
  [Fact (∃ n : ℕ, topologicalKrullDim Y ≤ n)]
  [Fact (∀ x : X, IsUnit (l : X.presheaf.stalk x))]
  [Fact (∀ y : Y, IsUnit (l : Y.presheaf.stalk y))] in
/-- The strict scalar/pullback comparison turns the completion unit of `E` into that of `F`. -/
theorem rationalScalarStrictBeta_unit (A : PbcCompletedDerived Y (pbcIntegralDatum l E)) :
    (pbcEmbeddingAmbientTensor l E F i X).map
        ((pbcActualStrictCompletedPullUnit (pbcIntegralDatum l E) g).app A) ≫
      (rationalScalarStrictBeta l E F i g).hom.app A =
    (pbcScalarOrdinaryPullIso l E F i g).inv.app A ≫
      (pbcActualStrictCompletedPullUnit (pbcIntegralDatum l F) g).app
        ((pbcEmbeddingAmbientTensor l E F i Y).obj A) := by
  let dE := pbcIntegralDatum l E
  let dF := pbcIntegralDatum l F
  have hE := (pbcActualAmbientCompletedPullback_tower dE g).exists.choose_spec A
  have hF := (pbcActualAmbientCompletedPullback_tower dF g).exists.choose_spec
    ((pbcEmbeddingAmbientTensor l E F i Y).obj A)
  have hc : (pbcActualCompletionUnit dF X).app ((pbcEmbeddingAmbientTensor l E F i X).obj
        ((pbcActualDerivedPull g dE).obj A)) ≫
      (pbcScalarCompletionIso l E F i X).hom.app ((pbcActualDerivedPull g dE).obj A) =
      (pbcEmbeddingAmbientTensor l E F i X).map
        ((pbcActualCompletionUnit dE X).app ((pbcActualDerivedPull g dE).obj A)) := by
    unfold pbcScalarCompletionIso
    exact (pbcScalarCompletionIso_exists l E F i X).exists.choose_spec _
  have hn := (pbcActualCompletionUnit dF X).naturality
    ((pbcScalarOrdinaryPullIso l E F i g).hom.app A)
  have hP := pbcScalarCompletedPullIso_hom l E F i g A
  have hU : (pbcActualCompletedPullUnit g dF).app ((pbcEmbeddingAmbientTensor l E F i Y).obj A) ≫
      (pbcScalarCompletedPullIso l E F i g).hom.app A =
      (pbcScalarOrdinaryPullIso l E F i g).hom.app A ≫
        (pbcEmbeddingAmbientTensor l E F i X).map ((pbcActualCompletedPullUnit g dE).app A) := by
    rw [hP]
    dsimp only [pbcActualCompletedPullUnit, Functor.whiskerLeft_app] at hn ⊢
    erw [reassoc_of% hn.symm, hc]
  rw [← cancel_mono ((pbcActualAmbientCompletedPullbackIso dF g).hom.app
    ((pbcEmbeddingAmbientTensor l E F i Y).obj A))]
  simp only [rationalScalarStrictBeta, rationalScalarReflectedBeta, Iso.trans_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc]
  rw [← Functor.map_comp_assoc]
  erw [hE, hF]
  rw [← cancel_epi ((pbcScalarOrdinaryPullIso l E F i g).hom.app A), Iso.hom_inv_id_app_assoc,
    ← reassoc_of% hU]
  erw [Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

variable {E} in
/-- The pullback alpha on a raw integral object, solved from its normalization. -/
theorem RationalRealizationPullbackComparison.alpha_hom_app
    {sX : RationalModuleRealization l E X} {sY : RationalModuleRealization l E Y}
    (a : RationalRealizationPullbackComparison l E g sX sY)
    (K : PbcBoundedConstructibleComplete Y (pbcIntegralDatum l E)) :
    a.alpha.hom.app ((pbcRationalization Y (pbcIntegralDatum l E) (pbcUniformizer l E)).obj K) =
      sX.J.map (eqToHom (a.raw_objects K)) ≫
        eqToHom (sX.objects ((a.integral.completedFunctor l E).obj K)) ≫
        @CategoryTheory.inv _ _ _ _ ((pbcDerivedExtend (rationalPullScalar l E sX)).map
          ((pbcActualStrictCompletedPullUnit (pbcIntegralDatum l E) g).app K.obj))
          (@Functor.map_isIso _ _ _ _ _ _ _ _ (a.integral.unit_isIso K)) ≫
        a.ordinaryComparison.hom.app K.obj ≫
        (rationalPullDerived l E g a.rationalCoefficient).map
          (eqToHom (sY.objects K).symm) := by
  rw [← a.alpha_normalization K]
  simp only [Category.assoc, eqToHom_map, IsIso.inv_hom_id_assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]

variable (sXE : RationalModuleRealization l E X) (sYE : RationalModuleRealization l E Y)
  (sXF : RationalModuleRealization l F X) (sYF : RationalModuleRealization l F Y)
  (aE : RationalRealizationPullbackComparison l E g sXE sYE)
  (aF : RationalRealizationPullbackComparison l F g sXF sYF)

/-- The mixed square at the strict completed pullback of an object, when both completion units
are invertible: the units cancel against the strict scalar comparison. -/
theorem rationalMixedStrictCompatibility (A : PbcCompletedDerived Y (pbcIntegralDatum l E))
    [IsIso ((pbcActualStrictCompletedPullUnit (pbcIntegralDatum l E) g).app A)]
    [IsIso ((pbcActualStrictCompletedPullUnit (pbcIntegralDatum l F) g).app
      ((pbcEmbeddingAmbientTensor l E F i Y).obj A))] :
    (rationalBalancedS l E F i X sXE sXF
        ((pbcActualStrictCompletedPull (pbcIntegralDatum l E) g).obj A)).hom ≫
      (rationalBalancedT l E F i X sXE
        ((pbcActualStrictCompletedPull (pbcIntegralDatum l E) g).obj A)).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (inv ((pbcDerivedExtend (rationalPullScalar l E sXE)).map
          ((pbcActualStrictCompletedPullUnit (pbcIntegralDatum l E) g).app A))) ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (aE.ordinaryComparison.hom.app A) ≫
      (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.app
        ((pbcDerivedExtend (rationalPullScalar l E sYE)).obj A) =
    (pbcDerivedExtend (rationalPullScalar l F sXF)).map
        ((rationalScalarStrictBeta l E F i g).hom.app A) ≫
      inv ((pbcDerivedExtend (rationalPullScalar l F sXF)).map
        ((pbcActualStrictCompletedPullUnit (pbcIntegralDatum l F) g).app
          ((pbcEmbeddingAmbientTensor l E F i Y).obj A))) ≫
      aF.ordinaryComparison.hom.app ((pbcEmbeddingAmbientTensor l E F i Y).obj A) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        (rationalBalancedS l E F i Y sYE sYF A).hom ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        (rationalBalancedT l E F i Y sYE A).inv := by
  let u := (pbcActualStrictCompletedPullUnit (pbcIntegralDatum l E) g).app A
  let DF := pbcDerivedExtend (rationalPullScalar l F sXF)
  let T := pbcEmbeddingAmbientTensor l E F i X
  have hβ : DF.map ((rationalScalarStrictBeta l E F i g).hom.app A) ≫
      inv (DF.map ((pbcActualStrictCompletedPullUnit (pbcIntegralDatum l F) g).app
        ((pbcEmbeddingAmbientTensor l E F i Y).obj A))) =
      inv (DF.map (T.map u)) ≫ DF.map ((pbcScalarOrdinaryPullIso l E F i g).inv.app A) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp,
      ← Functor.map_comp, rationalScalarStrictBeta_unit]
  have hS := rationalBalancedDerivedNaturality (pbcScalarCoefficientMap l E F i X)
    (sXF.integralIso.hom ≫ sXF.inclusion)
    ((sXE.integralIso.hom ≫ sXE.inclusion) ≫ rationalBalancedCoefficient l E F i X)
    (rationalBalancedCoefficient_square l E F i X sXE sXF) u
  have hT := rationalBalancedDerivedNaturality (sXE.integralIso.hom ≫ sXE.inclusion)
    (rationalBalancedCoefficient l E F i X)
    ((sXE.integralIso.hom ≫ sXE.inclusion) ≫ rationalBalancedCoefficient l E F i X) rfl u
  have hST : ((rationalBalancedS l E F i X sXE sXF
        ((pbcActualStrictCompletedPull (pbcIntegralDatum l E) g).obj A)).hom ≫
      (rationalBalancedT l E F i X sXE
        ((pbcActualStrictCompletedPull (pbcIntegralDatum l E) g).obj A)).inv) ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (inv ((pbcDerivedExtend (rationalPullScalar l E sXE)).map u)) =
      inv (DF.map (T.map u)) ≫
        (rationalBalancedS l E F i X sXE sXF
          ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj A)).hom ≫
        (rationalBalancedT l E F i X sXE
          ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj A)).inv := by
    rw [IsIso.eq_inv_comp]
    have hT' : (pbcDerivedExtend ((sXE.integralIso.hom ≫ sXE.inclusion) ≫
          rationalBalancedCoefficient l E F i X)).map u ≫
        (rationalBalancedT l E F i X sXE
          ((pbcActualStrictCompletedPull (pbcIntegralDatum l E) g).obj A)).inv =
        (rationalBalancedT l E F i X sXE
          ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj A)).inv ≫
        (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
          ((pbcDerivedExtend (sXE.integralIso.hom ≫ sXE.inclusion)).map u) := by
      rw [Iso.comp_inv_eq,
        Category.assoc (obj := DerivedCategory (pbcModules X (rationalCoefficientSheaf l X F))),
        Iso.eq_inv_comp]
      exact hT.symm
    simp only [Category.assoc]
    erw [reassoc_of% hS]
    slice_lhs 2 3 => rw [hT']
    simp only [Category.assoc]
    rw [← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rfl
  simp only [← Category.assoc]
  rw [hST, hβ]
  simp only [Category.assoc]
  rw [rationalMixedOrdinaryCompatibility]
  simp only [Functor.map_comp]
  rfl

end AlgebraicGeometry.Scheme
