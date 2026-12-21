/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginProjectionComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitorExtension
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalStructure
public import WeilConjectures.Tactic.TransportExact

/-!
# The étale to pro-étale comparison and the left unitor

Let `C = finiteCoefficientIntrinsicDerivedComparison T (R l E n)` be the comparison from the étale
derived category with coefficients `O_E/ℓ^{n+1}` to the level `n` derived category. For the tensor
isomorphisms `finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso` built from a normalized
identification of the realized pro-étale derived tensor product with the level `n` tensor product,
`C` carries the étale left unitor to the level unit constraint `levelTensorUnitIso`, through the
identification `comparisonUnitIso` of `C(𝟙)` with the level `n` evaluation of the coefficient unit
(`AlgebraicGeometry.ProEtale.SpTowerProjection
.map_leftUnitor_hom_finiteCoefficientIntrinsicDerivedComparison`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme SpTowerShriek SpTowerClasses SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

attribute [local instance] Functor.leftDerivedFunctorMonoidal

/-- The comparison of the étale unit is the level `n` evaluation of the coefficient unit: the
commutation `C ≅ Lν^* ⋙ D(F)`, the unit comparison of the monoidal functor `Lν^*` and
`realizationUnitIso`. -/
def comparisonUnitIso (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)] :
    (finiteCoefficientIntrinsicDerivedComparison T (R l E n)).obj (𝟙_ _) ≅
      (Ev l E T n).obj (unit T (Arings l E T)) :=
  ((leftDerivedComparisonUpperStarCompRealizationIso (R l E n) T).app (𝟙_ _)).symm ≪≫
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.mapIso
      (Functor.Monoidal.εIso _).symm ≪≫
    realizationUnitIso l E T n


/-- **The comparison carries the étale left unitor to the level unit constraint.** For a
normalized identification `a` of the realized pro-étale derived tensor product with the level
`n` tensor product, the comparison `C` from étale to pro-étale constant coefficients carries the
left unitor of an étale complex `M` to the tensor isomorphism of `C` at `(𝟙, M)` followed by
`comparisonUnitIso ⊗ 1` and the level unit constraint `levelTensorUnitIso`. -/
theorem map_leftUnitor_hom_finiteCoefficientIntrinsicDerivedComparison (b : Base l E)
    (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)]
    {L : proEtaleDerivedCategory T (R l E n) ⥤ D l E T} (adj : L ⊣ Ev l E T n) [IsIso adj.unit]
    (a : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))) T) ⋙
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory) ⋙
          ((b.calculus T).levelClosed n).tensor)
    (ha : RealizationTensorNormalized T (R l E n) ((b.calculus T).levelClosed n)
        ((b.calculus T).levelTensorModels n) a)
    (M : FiniteCoefficientEtaleDerivedCategory T (ULift.{u + 1, u} (R l E n))) :
    (finiteCoefficientIntrinsicDerivedComparison T (R l E n)).map (λ_ M).hom =
      ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (R l E n) T
          (curriedIsoOfUncurried a)).hom.app (𝟙_ _)).app M ≫
        ((b.calculus T).levelClosed n).tensor.map
          (Prod.mkHom (comparisonUnitIso l E T n).hom (𝟙 _)) ≫
        (levelTensorUnitIso l E b T n adj).hom.app
          ((finiteCoefficientIntrinsicDerivedComparison T (R l E n)).obj M) := by
  have hk : (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
      ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
        T).leftDerivedFunctor.map
        (λ_ M).hom) =
      (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
        (Functor.OplaxMonoidal.δ _ (𝟙_ _) M) ≫
      (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
        (Functor.OplaxMonoidal.η _ ▷ _) ≫
      (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
        (λ_ _).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, Functor.OplaxMonoidal.left_unitality_hom]
  have hw : (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
      (Functor.OplaxMonoidal.η
        (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
          T).leftDerivedFunctor ▷
          (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
            T).leftDerivedFunctor.obj M) ≫ a.hom.app (𝟙_ _,
          (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
            T).leftDerivedFunctor.obj M) =
      a.hom.app ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
            T).leftDerivedFunctor.obj (𝟙_ _),
          (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
            T).leftDerivedFunctor.obj M) ≫
        ((b.calculus T).levelClosed n).tensor.map (Prod.mkHom
          ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
            (Functor.OplaxMonoidal.η _)) (𝟙 _)) := by
    have hn := a.hom.naturality (Prod.mkHom (Functor.OplaxMonoidal.η
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))) T).leftDerivedFunctor)
        (𝟙 ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
          T).leftDerivedFunctor.obj M)))
    dsimp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map] at hn
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at hn
    transport_exact hn
  have key := Functor.eq_comp_map_unitor_of_comp ((b.calculus T).levelClosed n).tensor
    (levelTensorUnitIso l E b T n adj).hom
    ((leftDerivedComparisonUpperStarCompRealizationIso (R l E n) T).inv.app (𝟙_ _ ⊗ M))
    _ ((leftDerivedComparisonUpperStarCompRealizationIso (R l E n) T).app M) _ _ _
    (a.hom.app (𝟙_ _, (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
      T).leftDerivedFunctor.obj M)) (realizationUnitIso l E T n).hom _ _
    ((leftDerivedComparisonUpperStarCompRealizationIso (R l E n) T).app (𝟙_ _)) hk
    (map_leftUnitor_hom_realization l E b T n adj a ha _) hw
  have hC := (leftDerivedComparisonUpperStarCompRealizationIso (R l E n) T).hom.naturality
    (λ_ M).hom
  have hC' : (finiteCoefficientIntrinsicDerivedComparison T (R l E n)).map (λ_ M).hom =
      (leftDerivedComparisonUpperStarCompRealizationIso (R l E n) T).inv.app (𝟙_ _ ⊗ M) ≫
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
          ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))
            T).leftDerivedFunctor.map (λ_ M).hom) ≫
        (leftDerivedComparisonUpperStarCompRealizationIso (R l E n) T).hom.app M := by
    rw [← Functor.comp_map, hC, Iso.inv_hom_id_app_assoc]
  rw [hC', finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso,
    Adjunction.tensorIsoOfIso_hom_app_app, Adjunction.tensorCompIso_hom_app_app,
    curriedIsoOfUncurried_hom_app_app]
  simp only [asIso_hom, Functor.curry_obj_map_app, Functor.curry_obj_obj_map, comparisonUnitIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.Monoidal.εIso_inv, Iso.app_inv,
    Iso.app_hom, Category.assoc] at key ⊢
  rw [Functor.leftDerivedFunctorMonoidal_δ] at key
  transport_exact key

end AlgebraicGeometry.ProEtale.SpTowerProjection
