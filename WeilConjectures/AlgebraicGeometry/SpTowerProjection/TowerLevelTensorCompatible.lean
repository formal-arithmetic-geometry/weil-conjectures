/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelSquareChase
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelSquareLeft
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelSquareRight
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorIso

/-!
# Compatibility of the level tensor products with the pro-étale ones

Through the derived realization square `realizationPullbackSquare`, the pro-étale tensor
comparison of the derived pullback corresponds to any tensor comparison of the derived
constant-ring pullback admitting a tensor comparison model with unit pure ordinary comparison
(`comparisonCompatible_realizationPullbackSquare`). For the level tensor/pullback comparison of a
tower geometry this gives `AlgebraicGeometry.ProEtale.SpTowerProjection.levelTensorCompatible`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerProjection.comparisonCompatible_realizationPullbackSquare`
* `AlgebraicGeometry.ProEtale.SpTowerProjection.levelTensorCompatible`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

open Functor in
/-- **The realization square is compatible with the pullback tensor comparisons.** Through the
derived realization square `realizationPullbackSquare`, the pro-étale tensor comparison of the
derived pullback corresponds to any tensor comparison `μ` of the derived constant-ring pullback
admitting a tensor comparison model with unit pure ordinary comparison, for any identifications
`aX`, `aY` of the tensor products normalized on realization representatives. -/
theorem comparisonCompatible_realizationPullbackSquare
    (CSY : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology Y)
      (proEtaleConstantRing Y A))
    (TBY : Models.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A) CSY)
    (CSX : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology X)
      (proEtaleConstantRing X A))
    (TBX : Models.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A) CSX)
    (μ : CSY.tensor ⋙ (proEtaleConstantRingPullback A f).mapDerivedCategory ≅
      ((proEtaleConstantRingPullback A f).mapDerivedCategory.prod
        (proEtaleConstantRingPullback A f).mapDerivedCategory) ⋙ CSX.tensor)
    (M₀ : TensorComparisonModel.{u + 1, u, u + 1} (ProEt.topology Y) (ProEt.topology X)
      (proEtaleConstantRing Y A) (proEtaleConstantRing X A) (proEtaleConstantRingPullback A f)
      CSY CSX TBY TBX μ)
    (hM₀ : UnitTensorPure A f M₀.ordinary)
    (aY : uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y) ⋙
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory) ⋙ CSY.tensor)
    (haY : ∀ (P Q : CochainComplex
          (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
        (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q),
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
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
              (.up ℤ) (.up ℤ) (.up ℤ))).obj (P, Q)))
    (aX : uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X) ⋙
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory) ⋙ CSX.tensor)
    (haX : ∀ (P Q : CochainComplex
          (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
        (hP : realizationRepresentatives X A P) (hQ : realizationRepresentatives X A Q),
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
            ((realizationRepresentativesTensorIso X A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩)) ≫
          aX.hom.app (_root_.DerivedCategory.Q.obj P, _root_.DerivedCategory.Q.obj Q) ≫
          CSX.tensor.map (Prod.mkHom
            ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app P)
            ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
          TBX.comparison.inv.app (⟨_, hP.1⟩, ⟨_, hQ.1⟩) ≫
          _root_.DerivedCategory.Q.map ((realizationTotalTensorIso X A).hom.app (P, Q)) =
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
            (Sheaf (ProEt.topology X)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
              (.up ℤ) (.up ℤ) (.up ℤ))).obj (P, Q))) :
    Adjunction.ComparisonCompatible (realizationPullbackSquare A f)
      (ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1} A)) f)
      (curriedComparison μ.hom) (curriedIsoOfUncurried aX) (curriedIsoOfUncurried aY) := by
  refine Adjunction.comparisonCompatible_of_essSurj' _ _ _ _ _
    ((realizationRepresentatives Y A).ι ⋙ DerivedCategory.Q) ?_
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩
  simp only [Adjunction.comparisonCompatibleLeft_app_app,
    Adjunction.comparisonCompatibleRight_app_app, curriedIsoOfUncurried_hom_app_app,
    curriedComparison_app_app, Functor.comp_obj, ObjectProperty.ι_obj]
  rw [curry_map_app_comp_map]
  have hk (K : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology Y) (proEtaleConstantRing Y A)) ℤ) (h₁ : _) (h₂ : _) := M₀.kflat K h₁ h₂
  have hP' := realizationRepresentatives_upperStar A f hk hP
  have hQ' := realizationRepresentatives_upperStar A f hk hQ
  have hL := realizationSquare_left A f CSX TBX aX P Q hP' hQ' (haX _ _ hP' hQ')
  have hR := realizationSquare_right A f CSY TBY CSX TBX μ M₀ hM₀ aY P Q hP hQ
    (haY P Q hP hQ) hP' hQ'
  refine levelSquare_eq_of_comp_isIso _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ _ hL hR
  · have h₁ : IsIso (Prod.mkHom (upperStarQIso A f P).hom (upperStarQIso A f Q).hom) :=
      (Iso.prod (upperStarQIso A f P) (upperStarQIso A f Q)).isIso_hom
    exact Functor.map_isIso _ _
  · exact Functor.map_isIso _ (Iso.prod
      ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.app _)
      ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.app _)).hom
  · exact (TBX.comparison.app _).isIso_inv
  · exact Functor.map_isIso _ ((realizationTotalTensorIso X A).app _).hom

section Level

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

attribute [local instance 2000] CommRing.toRing

/-- **Compatibility of the level tensor products with the pro-étale ones.** For a tower geometry
`g` of a morphism `f : X ⟶ Y`, the level `n` equivalences carry the pro-étale derived tensor
products to the level tensor products and the pro-étale tensor comparison of `Lf^*` to the level
tensor/pullback comparison `levelTensorPullbackIso` of `g`. -/
theorem levelTensorCompatible (b : SpTowerShriek.Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : SpTowerShriek.Geometry l E b f) (n : ℕ) : LevelTensorCompatible l E b g n := by
  obtain ⟨M₀, h₀⟩ := exists_levelTensorPullbackIso_unitPureModel l E b g n
  obtain ⟨aX, haX⟩ := ProEtale.exists_realizationDerivedTensorIso X (SpTowerShriek.R l E n)
    ((b.calculus X).levelClosed n) ((b.calculus X).levelTensorModels n)
  obtain ⟨aY, haY⟩ := ProEtale.exists_realizationDerivedTensorIso Y (SpTowerShriek.R l E n)
    ((b.calculus Y).levelClosed n) ((b.calculus Y).levelTensorModels n)
  exact ⟨realizationPullbackSquare (SpTowerShriek.R l E n) f, curriedIsoOfUncurried aX,
    curriedIsoOfUncurried aY, comparisonCompatible_realizationPullbackSquare
      (SpTowerShriek.R l E n) f _ _ _ _ _ M₀ h₀ aY haY aX haX⟩

end Level

end AlgebraicGeometry.ProEtale.SpTowerProjection
