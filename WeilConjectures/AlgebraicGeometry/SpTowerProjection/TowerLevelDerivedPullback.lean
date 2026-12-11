/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelDerivedSquare
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelChainIdentity
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerFiniteProperProjection
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.TensorSheaf
import all Mathlib.Algebra.Homology.Localization
import all Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The derived realization square of the pullback

The realization equivalences carry the derived pullback `L u` of pro-étale sheaves of modules
over a finite ring to the derived constant-ring pullback: `realizationPullbackSquare A f`. On the
localization of a complex it is the localization of the ordinary square `pullbackRealizationIso`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The derived realization square of the pullback: `N_Y ⋙ D(p) ≅ L u ⋙ N_X`. -/
def realizationPullbackSquare :
    (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory ⋙
        (proEtaleConstantRingPullback A f).mapDerivedCategory ≅
      (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctor ⋙
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory :=
  Functor.mapDerivedCategorySquareIso (pullbackRealizationIso A f) ≪≫
    Functor.isoWhiskerRight (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A))
      f).leftDerivedFunctorIsoMapDerivedCategory.symm _

/-- The derived pullback on the localization of a complex: `L u (Q K) ≅ Q (u K)`. -/
def upperStarQIso (K : CochainComplex (Sheaf (ProEt.topology Y)
    (ModuleCat.{u + 1} (ULift.{u + 1} A))) ℤ) :
    (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctor.obj
      (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
          (.up ℤ)).obj K) :=
  (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A))
      f).leftDerivedFunctorIsoMapDerivedCategory.app _ ≪≫
    (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapDerivedCategoryFactors.app K

/-- `realizationPullbackSquare` on the localization of a complex. -/
theorem realizationPullbackSquare_hom_app_Q
    (K : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} A))) ℤ) :
    (realizationPullbackSquare A f).hom.app (DerivedCategory.Q.obj K) ≫
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (upperStarQIso A f K).hom ≫
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj K) =
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
          ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app K) ≫
        (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app K) := by
  rw [← Functor.mapDerivedCategorySquareIso_hom_app_Q_obj_comp]
  simp [realizationPullbackSquare, upperStarQIso]

/-- The factorization `Functor.mapDerivedCategoryFactorsh` on the image of a complex is the
factorization `Functor.mapDerivedCategoryFactors`. -/
private lemma mapDerivedCategoryFactorsh_hom_app_quotient {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] (K : CochainComplex C ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient C (.up ℤ)).obj K) =
      F.mapDerivedCategoryFactors.hom.app K := by
  rw [Functor.mapDerivedCategoryFactorsh_hom_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id]

omit [Finite A] in
/-- The counit of the derived pullback on the localization of a complex is `upperStarQIso`. -/
private lemma leftDerivedFunctorCounit_app_quotient
    (K : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} A))) ℤ) :
    (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctorCounit.app
      ((HomotopyCategory.quotient _ (.up ℤ)).obj K) = (upperStarQIso A f K).hom := by
  rw [← Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_fac]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
    mapDerivedCategoryFactorsh_hom_app_quotient]
  rfl

section Generic

open MonoidalCategory

variable {𝒜 : Type*} [Category.{u + 1} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{u + 1} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [SymmetricCategory 𝒜] [MonoidalClosed 𝒜]
  [Abelian.HasFunctorialFlatResolution 𝒜] [ProEtale.UpperStarPreservesFlat 𝒜]

omit [ProEtale.UpperStarPreservesFlat 𝒜] in
/-- The tensorator of the localization functor `Q` is the one of `Qh`. -/
private lemma μ_Q_eq_μ_Qh {T : Scheme.{u}} (K L : CochainComplex (Sheaf (ProEt.topology T) 𝒜) ℤ) :
    Functor.LaxMonoidal.μ DerivedCategory.Q K L = Functor.LaxMonoidal.μ DerivedCategory.Qh
      ((HomotopyCategory.quotient _ (.up ℤ)).obj K)
      ((HomotopyCategory.quotient _ (.up ℤ)).obj L) := by
  have : Functor.LaxMonoidal.μ DerivedCategory.Q K L =
      ((DerivedCategory.quotientCompQhIso _).inv.app K ⊗ₘ
        (DerivedCategory.quotientCompQhIso _).inv.app L) ≫
      Functor.LaxMonoidal.μ (HomotopyCategory.quotient _ (.up ℤ) ⋙ DerivedCategory.Qh) K L ≫
        (DerivedCategory.quotientCompQhIso _).hom.app (K ⊗ L) := rfl
  rw [this, Functor.LaxMonoidal.comp_μ]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, id_tensorHom_id,
    Category.id_comp]

/-- `leftDerivedUpperStarTensorComparison_app_app_Q` for a general coefficient category, where
the kernel does not unfold the tensor products of complexes. -/
private lemma leftDerivedUpperStarTensorComparison_app_app_Q_of_counit
    (e : ∀ K : CochainComplex (Sheaf (ProEt.topology Y) 𝒜) ℤ,
      (ProEtale.upperStar 𝒜 f).leftDerivedFunctor.obj (DerivedCategory.Q.obj K) ≅
        DerivedCategory.Q.obj (((ProEtale.upperStar 𝒜 f).mapHomologicalComplex (.up ℤ)).obj K))
    (he : ∀ K, (ProEtale.upperStar 𝒜 f).leftDerivedFunctorCounit.app
      ((HomotopyCategory.quotient _ (.up ℤ)).obj K) = (e K).hom)
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) 𝒜) ℤ) :
    ((ProEtale.leftDerivedUpperStarTensorComparison 𝒜 f).app (DerivedCategory.Q.obj P)).app
        (DerivedCategory.Q.obj Q) ≫ ((e P).hom ⊗ₘ (e Q).hom) ≫
      Functor.LaxMonoidal.μ DerivedCategory.Q
        (((ProEtale.upperStar 𝒜 f).mapHomologicalComplex (.up ℤ)).obj P)
        (((ProEtale.upperStar 𝒜 f).mapHomologicalComplex (.up ℤ)).obj Q) =
    (ProEtale.upperStar 𝒜 f).leftDerivedFunctor.map
        (Functor.LaxMonoidal.μ DerivedCategory.Q P Q) ≫ (e (P ⊗ Q)).hom ≫
      DerivedCategory.Q.map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
        (ProEtale.upperStar 𝒜 f)).app P).app Q) := by
  have h := ProEtale.leftDerivedUpperStarTensorComparison_app_app_fac f
    ((HomotopyCategory.quotient _ (.up ℤ)).obj P) ((HomotopyCategory.quotient _ (.up ℤ)).obj Q)
  rw [ProEtale.leftDerivedUpperStarDerivedTensorCounit_app_app,
    ProEtale.derivedTensorLeftDerivedUpperStarCounit_app_app, he, he] at h
  erw [he (P ⊗ Q)] at h
  rw [MonoidalCategory.tensorHom_def, Category.assoc, μ_Q_eq_μ_Qh, μ_Q_eq_μ_Qh]
  refine h.trans ?_
  rw [Category.assoc]
  rfl

end Generic

omit [Finite A] in
open MonoidalCategory in
/-- The tensor comparison of the derived pullback on localizations of complexes: it is the
localization of the tensor comparison `δ` of the pullback of complexes. -/
theorem leftDerivedUpperStarTensorComparison_app_app_Q
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} A))) ℤ) :
    ((ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1} A))
        f).app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj Q) ≫
      ((upperStarQIso A f P).hom ⊗ₘ (upperStarQIso A f Q).hom) ≫
      Functor.LaxMonoidal.μ DerivedCategory.Q
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
          (.up ℤ)).obj P)
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
          (.up ℤ)).obj Q) =
    (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctor.map
        (Functor.LaxMonoidal.μ DerivedCategory.Q P Q) ≫
      (upperStarQIso A f (P ⊗ Q)).hom ≫
      DerivedCategory.Q.map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
        (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f)).app P).app Q) :=
  leftDerivedUpperStarTensorComparison_app_app_Q_of_counit f (upperStarQIso A f)
    (leftDerivedFunctorCounit_app_quotient A f) P Q

end AlgebraicGeometry.ProEtale.SpTowerProjection
