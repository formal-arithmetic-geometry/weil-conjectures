/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationDerivedTensor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelComparisonExt
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorCompatibleData

/-!
# The level tensor identification

The level `n` equivalence carries the pro-étale derived tensor product to the level tensor product
(`AlgebraicGeometry.ProEtale.SpTowerProjection.exists_levelTensorIso`), normalized on pairs of
realization representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek Scheme Functor

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

attribute [local instance 2000] CommRing.toRing

/-- Currying of an isomorphism of uncurried bifunctors precomposed by a functor on both sides. -/
def curriedIsoOfUncurried {C D : Type*} [Category* C] [Category* D]
    {T_C : C ⥤ C ⥤ C} {N : C ⥤ D} {T_D : D × D ⥤ D}
    (a : uncurry.obj T_C ⋙ N ≅ (N.prod N) ⋙ T_D) :
    (postcompose₂.obj N).obj T_C ≅
      (((whiskeringLeft₂ D).obj N).obj N).obj (curry.obj T_D) :=
  NatIso.ofComponents
    (fun x ↦ NatIso.ofComponents (fun y ↦ a.app (x, y))
      (fun {y y'} g ↦ by simpa using a.hom.naturality (Prod.mkHom (𝟙 x) g)))
    (fun {x x'} f ↦ by
      ext y
      simpa using a.hom.naturality (Prod.mkHom f (𝟙 y)))

@[simp]
lemma curriedIsoOfUncurried_hom_app_app {C D : Type*} [Category* C] [Category* D]
    {T_C : C ⥤ C ⥤ C} {N : C ⥤ D} {T_D : D × D ⥤ D}
    (a : uncurry.obj T_C ⋙ N ≅ (N.prod N) ⋙ T_D) (x y : C) :
    ((curriedIsoOfUncurried a).hom.app x).app y = a.hom.app (x, y) :=
  rfl

/-- **The level equivalence carries the pro-étale derived tensor to the level tensor.** The
identification `mX` of `LevelTensorCompatible`, normalized on pairs of realization
representatives as the localization of the total tensor comparison of the realization. -/
theorem exists_levelTensorIso (b : Base l E) (T : Scheme.{u}) (n : ℕ) :
    ∃ m : (postcompose₂.obj (levelEquivalence l E T n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) T) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E T n).functor).obj
        (levelEquivalence l E T n).functor).obj (curry.obj (levelTensor l E b T n)),
      ∀ (X Y : CochainComplex
          (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ)
        (hX : realizationRepresentatives T (R l E n) X)
        (hY : realizationRepresentatives T (R l E n) Y),
        (levelEquivalence l E T n).functor.map
            ((realizationRepresentativesTensorIso T (R l E n)).hom.app (⟨X, hX⟩, ⟨Y, hY⟩)) ≫
          (m.hom.app (_root_.DerivedCategory.Q.obj X)).app (_root_.DerivedCategory.Q.obj Y) ≫
          (levelTensor l E b T n).map (Prod.mkHom
            ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.hom.app X)
            ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.hom.app
              Y)) ≫
          ((b.calculus T).levelTensorModels n).comparison.inv.app (⟨_, hX.1⟩, ⟨_, hY.1⟩) ≫
          _root_.DerivedCategory.Q.map ((realizationTotalTensorIso T (R l E n)).hom.app (X, Y)) =
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.hom.app
          ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
            (Sheaf (ProEt.topology T)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))))).map₂HomologicalComplex
              (.up ℤ) (.up ℤ) (.up ℤ))).obj (X, Y)) := by
  have h := ProEtale.exists_realizationDerivedTensorIso T (R l E n)
    ((b.calculus T).levelClosed n) ((b.calculus T).levelTensorModels n)
  obtain ⟨a, ha⟩ := h
  exact ⟨curriedIsoOfUncurried a, fun X Y hX hY ↦ ha X Y hX hY⟩

/-- The localization of realization representatives. -/
abbrev representativeQ (T : Scheme.{u}) (n : ℕ) :=
  (realizationRepresentatives T (R l E n)).ι ⋙ _root_.DerivedCategory.Q

/-- **Reduction of `LevelTensorCompatible` to realization representatives.** With the square
`levelPullbackSquare` and any identifications `mX`, `mY` of the tensor products, the level
tensor/pullback comparison is compatible with the pro-étale one as soon as the compatibility
equation holds on pairs of realization representatives. -/
theorem levelTensorCompatible_of_representatives (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ)
    (mX : (postcompose₂.obj (levelEquivalence l E X n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) X) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E X n).functor).obj
        (levelEquivalence l E X n).functor).obj (curry.obj (levelTensor l E b X n)))
    (mY : (postcompose₂.obj (levelEquivalence l E Y n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) Y) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E Y n).functor).obj
        (levelEquivalence l E Y n).functor).obj (curry.obj (levelTensor l E b Y n)))
    (h : ∀ P Q : (realizationRepresentatives Y (R l E n)).FullSubcategory,
      ((Adjunction.comparisonCompatibleLeft
          (ProEtale.leftDerivedUpperStarTensorComparison
            (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) mX).app
        ((representativeQ l E Y n).obj P)).app ((representativeQ l E Y n).obj Q) =
      ((Adjunction.comparisonCompatibleRight (levelPullbackSquare l E f n)
          (curriedComparison (levelTensorPullbackIso l E b g n).hom) mY).app
        ((representativeQ l E Y n).obj P)).app ((representativeQ l E Y n).obj Q)) :
    LevelTensorCompatible l E b g n := by
  have : (representativeQ l E Y n).EssSurj :=
    ProEtale.essSurj_realizationRepresentatives Y (R l E n)
  refine ⟨levelPullbackSquare l E f n, mX, mY, ?_⟩
  exact Adjunction.comparisonCompatible_of_essSurj' (levelPullbackSquare l E f n)
    (ProEtale.leftDerivedUpperStarTensorComparison
      (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f)
    (curriedComparison (levelTensorPullbackIso l E b g n).hom) mX mY
    (representativeQ l E Y n) h

end AlgebraicGeometry.ProEtale.SpTowerProjection
