/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitorModels

/-!
# The realization of the pro-étale left unitor on representatives, at level `n`

For a normalized identification `a` of the realized pro-étale derived tensor product with the
level `n` tensor product, the derived realization carries the left unitor of the localization of
a realization representative to `a`, followed by `realizationUnitIso ⊗ 1` and the level unit
constraint `levelTensorUnitIso`
(`AlgebraicGeometry.ProEtale.SpTowerProjection.map_leftUnitor_hom_realization_Q`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme SpTowerShriek SpTowerClasses SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

/-- **The realization of the pro-étale left unitor on representatives.** Let `P` be a complex of
pro-étale sheaves whose realization is isomorphic to the level `n` evaluation of a K-flat complex
of strict systems with flat terms. Then the derived realization carries the left unitor of
`Q P` to the level unit constraint, through a normalized identification `a` of the realized
derived tensor product with the level tensor product and `realizationUnitIso`. -/
theorem map_leftUnitor_hom_realization_Q (b : Base l E) (T : Scheme.{u}) (n : ℕ)
    [Finite (R l E n)]
    {L : proEtaleDerivedCategory T (R l E n) ⥤ D l E T} (adj : L ⊣ Ev l E T n) [IsIso adj.unit]
    (a : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))) T) ⋙
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory) ⋙
          ((b.calculus T).levelClosed n).tensor)
    (ha : RealizationTensorNormalized T (R l E n) ((b.calculus T).levelClosed n)
        ((b.calculus T).levelTensorModels n) a)
    (P : CochainComplex (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ)
    (P' : CochainComplex (S l E T) ℤ)
    (hP' : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T))
      (R := systemRing l E T) P')
    (hP'f : WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T)) (systemRing l E T) P')
    (g : ((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex (.up ℤ)).obj P ≅
      ((ev l E T n).mapHomologicalComplex (.up ℤ)).obj P') :
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
        (λ_ (_root_.DerivedCategory.Q.obj P)).hom =
      a.hom.app (𝟙_ _, _root_.DerivedCategory.Q.obj P) ≫
        ((b.calculus T).levelClosed n).tensor.map
          (Prod.mkHom (realizationUnitIso l E T n).hom (𝟙 _)) ≫
        (levelTensorUnitIso l E b T n adj).hom.app
          ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.obj
            (_root_.DerivedCategory.Q.obj P)) := by
  rw [realizationUnitIso_hom]
  have hrep := realizationRepresentatives_of_iso l E b T n P P' hP' hP'f g
  have hU := ((b.calculus T).tensorEvaluationModel n).kflat _ (unitComplex_isKFlat l E b T)
    (unitComplex_flatTerms l E T)
  refine map_leftUnitor_hom_Q_of_models T (R l E n) _ _ a ha (levelTensorUnitIso l E b T n adj).hom
    (levelUnitComplex l E T n) hU (realizationTensorUnitChainIso l E T n) (levelUnitIso l E T n).inv
    P (realizationRepresentatives_tensorUnit l E b T n) hrep ?_
  have hsc : IsUnitScalar l E T n (realizationUnitorChainOf T (R l E n) (levelUnitComplex l E T n)
      (realizationTensorUnitChainIso l E T n) P) := isUnitScalar_realizationUnitorChain l E T n P
  rw [← levelTensorUnitIso_hom_app_Q_of_isUnitScalar l E b T n adj P' hP' hP'f hrep.1 g hsc]
  exact ((b.calculus T).levelTensorModels n).comparison.inv_hom_id_app_assoc _ _

end AlgebraicGeometry.ProEtale.SpTowerProjection
