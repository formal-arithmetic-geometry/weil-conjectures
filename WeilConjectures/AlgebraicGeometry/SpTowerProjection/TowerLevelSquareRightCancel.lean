/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelDerivedPullback
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationRepresentativesTensor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelSquareRightSteps

/-!
# The cancellation step of the level side of the compatibility of the realization square

The pullback of the hypothesis `hY` of the level side of the compatibility of the realization
square (`AlgebraicGeometry.ProEtale.SpTowerProjection.realizationSquare_right`), cancelled against
the tensor comparison of the localization.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The pullback of the realization of the tensor comparison of the localization, followed by the
pullback of the representative tensor identification, is the identity. -/
theorem realizationSquare_right_μ_tensorIso
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q) :
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          ((realizationRepresentativesTensorIso Y A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩))) = 𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (congrArg _ ((congrArg _ ((realizationRepresentativesTensorIso Y A).inv_hom_id_app
    (⟨P, hP⟩, ⟨Q, hQ⟩))).trans (CategoryTheory.Functor.map_id _ _))).trans
    (CategoryTheory.Functor.map_id _ _)

/-- The pullback of the hypothesis `hY` of `realizationSquare_right`. -/
theorem realizationSquare_right_pullback_tensor
    (CSY : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology Y)
      (proEtaleConstantRing Y A))
    (TBY : Models.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A) CSY)
    (aY : Functor.uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y) ⋙
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory) ⋙ CSY.tensor)
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q)
    (hY : (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
            ((realizationRepresentativesTensorIso Y A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩)) ≫
          aY.hom.app (_root_.DerivedCategory.Q.obj P, _root_.DerivedCategory.Q.obj Q) ≫
          CSY.tensor.map (Prod.mkHom
            ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
            ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
          TBY.comparison.inv.app (⟨_, hP.1⟩, ⟨_, hQ.1⟩) ≫
          _root_.DerivedCategory.Q.map ((realizationTotalTensorIso Y A).hom.app (P, Q)) =
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app
          ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
            (Sheaf (ProEt.topology Y)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
              (.up ℤ) (.up ℤ) (.up ℤ))).obj (P, Q))) :
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          ((realizationRepresentativesTensorIso Y A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩))) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        (aY.hom.app (DerivedCategory.Q.obj P, DerivedCategory.Q.obj Q)) ≫
      (CSY.tensor ⋙ (proEtaleConstantRingPullback A f).mapDerivedCategory).map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map (TBY.comparison.inv.app
        (⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P, hP.1⟩,
          ⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q,
            hQ.1⟩)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        (DerivedCategory.Q.map ((realizationTotalTensorIso Y A).hom.app (P, Q))) =
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
      ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app (P ⊗ Q)) := by
  have h := congrArg (proEtaleConstantRingPullback A f).mapDerivedCategory.map hY
  simp only [Functor.map_comp] at h
  exact h

/-- A morphism `x` equals `i ≫ y` if `i` has a left inverse `r` with `r ≫ x = y`. -/
private theorem eq_comp_of_hom_inv_id {D : Type*} [Category* D] {a b c : D} {i : a ⟶ b}
    {r : b ⟶ a} {x : a ⟶ c} {y : b ⟶ c} (hρ : i ≫ r = 𝟙 a) (h : r ≫ x = y) : x = i ≫ y := by
  rw [← h, reassoc_of% hρ]


/-- The pullback of the hypothesis `hY` of `realizationSquare_right`, cancelled against the
tensor comparison of the localization and followed by the naturality of the comparison of the
pullback with its derived functor. -/
theorem realizationSquare_right_pullback_tensor_factors
    (CSY : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology Y)
      (proEtaleConstantRing Y A))
    (TBY : Models.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A) CSY)
    (aY : Functor.uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y) ⋙
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory) ⋙ CSY.tensor)
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q)
    (hY : (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
            ((realizationRepresentativesTensorIso Y A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩)) ≫
          aY.hom.app (_root_.DerivedCategory.Q.obj P, _root_.DerivedCategory.Q.obj Q) ≫
          CSY.tensor.map (Prod.mkHom
            ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
            ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
          TBY.comparison.inv.app (⟨_, hP.1⟩, ⟨_, hQ.1⟩) ≫
          _root_.DerivedCategory.Q.map ((realizationTotalTensorIso Y A).hom.app (P, Q)) =
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app
          ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
            (Sheaf (ProEt.topology Y)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
              (.up ℤ) (.up ℤ) (.up ℤ))).obj (P, Q))) :
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        (aY.hom.app (DerivedCategory.Q.obj P, DerivedCategory.Q.obj Q)) ≫
      (CSY.tensor ⋙ (proEtaleConstantRingPullback A f).mapDerivedCategory).map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map (TBY.comparison.inv.app
        (⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P, hP.1⟩,
          ⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q,
            hQ.1⟩)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
        ((totalTensor.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)).obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P,
            ((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) ≫
      DerivedCategory.Q.map (((proEtaleConstantRingPullback A f).mapHomologicalComplex
        (.up ℤ)).map (realizationTotalIso Y A P Q).hom) =
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app (P ⊗ Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj
          (P ⊗ Q)) := by
  rw [realizationSquare_right_factors_naturality A f P Q]
  exact (reassoc_of% (eq_comp_of_hom_inv_id (realizationSquare_right_μ_tensorIso A f P Q hP hQ)
    (realizationSquare_right_pullback_tensor A f CSY TBY aY P Q hP hQ hY))) _

/-- The right-hand diagram chase of the compatibility of the realization square, with the
cancellation of the tensor comparison and the naturality square already combined. -/
theorem realization_chase_rest_of_comp {D : Type*} [Category* D]
    {s a₁ a₂ t₆ c₁ c₂ c₃ c₄ c₅ c₆ v₁ v₂ w : D}
    (αi : s ⟶ a₁) (pmY : a₁ ⟶ a₂) (K : a₂ ⟶ t₆) (pCS : a₂ ⟶ c₁) (pTB : c₁ ⟶ c₃)
    (pfacT : c₃ ⟶ c₂) (Qpt : c₂ ⟶ c₄) (Qan : c₄ ⟶ w) (QFδ : w ⟶ t₆) (pNμ : a₁ ⟶ c₆)
    (pfacY : c₆ ⟶ c₅) (pfacF : c₅ ⟶ c₄) (NLμ : s ⟶ v₁) (Nε : v₁ ⟶ v₂) (facU : v₂ ⟶ w)
    (hK : K = pCS ≫ pTB ≫ pfacT ≫ Qpt ≫ Qan ≫ QFδ)
    (h₁₁ : pmY ≫ pCS ≫ pTB ≫ pfacT ≫ Qpt = pNμ ≫ pfacY ≫ pfacF)
    (h₁₂ : αi ≫ pNμ ≫ pfacY ≫ pfacF ≫ Qan = NLμ ≫ Nε ≫ facU) :
    αi ≫ pmY ≫ K = NLμ ≫ Nε ≫ facU ≫ QFδ := by
  rw [hK, reassoc_of% h₁₁, reassoc_of% h₁₂]
end AlgebraicGeometry.ProEtale.SpTowerProjection
