/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationDerivedTensor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitChain
public import WeilConjectures.CategoryTheory.Monoidal.UnitorTransport
public import WeilConjectures.Tactic.TransportExact
public import WeilConjectures.Algebra.Homology.Ringed.RingedDerivedTensorNativeSupplement
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTensorUnitLevelIso

/-!
# The derived realization carries the pro-étale left unitor to the level unit constraint
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- An identification `a` of the realization of the pro-étale derived tensor product with a
closed tensor structure `CS` is *normalized* by K-flat total tensor models `TB` of `CS` if, on
pairs of realization representatives, it is the localization of the total tensor comparison of
the ordinary realization (as in `AlgebraicGeometry.ProEtale.exists_realizationDerivedTensorIso`). -/
def RealizationTensorNormalized
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (a : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ⋙
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory) ⋙ CS.tensor) : Prop :=
  ∀ (X Y : CochainComplex
      (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hX : realizationRepresentatives T A X) (hY : realizationRepresentatives T A Y),
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso T A).hom.app (⟨X, hX⟩, ⟨Y, hY⟩)) ≫
      a.hom.app (_root_.DerivedCategory.Q.obj X, _root_.DerivedCategory.Q.obj Y) ≫
      CS.tensor.map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app X)
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app Y)) ≫
      TB.comparison.inv.app (⟨_, hX.1⟩, ⟨_, hY.1⟩) ≫
      _root_.DerivedCategory.Q.map ((realizationTotalTensorIso T A).hom.app (X, Y)) =
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app
      ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
        (Sheaf (ProEt.topology T)
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
          (.up ℤ) (.up ℤ) (.up ℤ))).obj (X, Y))

/-- The identifications of `AlgebraicGeometry.ProEtale.exists_realizationDerivedTensorIso` are
normalized. -/
theorem exists_realizationTensorNormalized
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS) :
    ∃ a, RealizationTensorNormalized T A CS TB a :=
  exists_realizationDerivedTensorIso T A CS TB

namespace SpTowerProjection

open SpTowerShriek SpTowerClasses
open SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

/-- A complex whose realization is isomorphic to the level `n` evaluation of a K-flat complex of
strict systems with flat terms is a realization representative. -/
theorem realizationRepresentatives_of_iso (b : Base l E) (T : Scheme.{u}) (n : ℕ)
    [Finite (R l E n)]
    (P : CochainComplex (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ)
    (P' : CochainComplex (S l E T) ℤ)
    (hP' : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T)) (R := systemRing l E T) P')
    (hP'f : WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T)) (systemRing l E T) P')
    (g : ((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex (.up ℤ)).obj P ≅
      ((ev l E T n).mapHomologicalComplex (.up ℤ)).obj P') :
    realizationRepresentatives T (R l E n) P :=
  ⟨isKFlatIndependentCoefficients_of_iso g.symm
      (((b.calculus T).tensorEvaluationModel n).kflat P' hP' hP'f),
    flatTerms_of_iso g.symm fun p ↦
      WeilConjectures.SemilinearSections.evaluation_preserves_flat.{u + 1, u, u + 1} _ _ _ n _ (hP'f p)⟩

/-- The unit complex of pro-étale sheaves is a realization representative. -/
theorem realizationRepresentatives_tensorUnit (b : Base l E) (T : Scheme.{u}) (n : ℕ)
    [Finite (R l E n)] :
    realizationRepresentatives T (R l E n) (𝟙_ _) :=
  ⟨isKFlatIndependentCoefficients_of_iso (realizationTensorUnitChainIso l E T n).symm
      (((b.calculus T).tensorEvaluationModel n).kflat _ (unitComplex_isKFlat l E b T)
        (unitComplex_flatTerms l E T)),
    flatTerms_of_iso (realizationTensorUnitChainIso l E T n).symm fun p ↦
      WeilConjectures.SemilinearSections.evaluation_preserves_flat.{u + 1, u, u + 1} _ _ _ n _
        (unitComplex_flatTerms l E T p)⟩

/-- The realization of the pro-étale unit is the level `n` evaluation of the coefficient unit:
the unit comparison of the localization, the comparison of the realization with the
localization, `realizationTensorUnitChainIso` and `levelUnitIso`. -/
def realizationUnitIso (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)] :
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.obj (𝟙_ _) ≅
      (Ev l E T n).obj (unit T (Arings l E T)) :=
  haveI := RingedDerivedNative.localization_isIso_ε
    (A := Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))))
  (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.mapIso
      (asIso (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q)) ≪≫
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.app (𝟙_ _) ≪≫
    _root_.DerivedCategory.Q.mapIso (realizationTensorUnitChainIso l E T n) ≪≫
    (levelUnitIso l E T n).symm



theorem realizationUnitIso_hom (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)] :
    (realizationUnitIso l E T n).hom =
      (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q) ≫
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.hom.app
          (𝟙_ _) ≫
        _root_.DerivedCategory.Q.map (realizationTensorUnitChainIso l E T n).hom ≫
        (levelUnitIso l E T n).inv :=
  rfl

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
  have h1 := realizationRepresentatives_tensorUnit l E b T n
  have hU := ((b.calculus T).tensorEvaluationModel n).kflat _ (unitComplex_isKFlat l E b T)
    (unitComplex_flatTerms l E T)
  refine Functor.eq_comp_map_unitor_of_models ((b.calculus T).levelClosed n).tensor
    (levelTensorUnitIso l E b T n adj).hom _
    ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
      (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q ▷ _root_.DerivedCategory.Q.obj P))
    ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
        (Functor.LaxMonoidal.μ _root_.DerivedCategory.Q (𝟙_ _) P) ≫
      (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.hom.app
        ((𝟙_ _) ⊗ P) ≫
      _root_.DerivedCategory.Q.map
        (((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex (.up ℤ)).map
          (λ_ P).hom))
    ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.app P) _
    (a.hom.app (_root_.DerivedCategory.Q.obj (𝟙_ _), _root_.DerivedCategory.Q.obj P))
    ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
      (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q))
    ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.hom.app (𝟙_ _))
    (((b.calculus T).levelTensorModels n).comparison.inv.app (⟨_, h1.1⟩, ⟨_, hrep.1⟩))
    (_root_.DerivedCategory.Q.map ((realizationTotalTensorIso T (R l E n)).hom.app (𝟙_ _, P) ≫
      ((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex (.up ℤ)).map
        (λ_ P).hom))
    (_root_.DerivedCategory.Q.map
      ((WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
        (B l E T n)).map (Prod.mkHom (realizationTensorUnitChainIso l E T n).hom (𝟙 _))))
    (_root_.DerivedCategory.Q.map (realizationUnitorChain l E T n P))
    (_root_.DerivedCategory.Q.map (realizationTensorUnitChainIso l E T n).hom)
    (((b.calculus T).levelTensorModels n).comparison.inv.app (⟨_, hU⟩, ⟨_, hrep.1⟩))
    (levelUnitIso l E T n).inv ?_ ?_ ?_ ?_ ?_ ?_
  · have hn := (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.hom.naturality
      (λ_ P).hom
    dsimp only [Functor.comp_map] at hn
    rw [Functor.LaxMonoidal.left_unitality _root_.DerivedCategory.Q P, Functor.map_comp,
      Functor.map_comp, Iso.app_inv]
    simp only [Category.assoc]
    erw [← reassoc_of% hn]
    rw [Iso.hom_inv_id_app]
    exact (congrArg _ (congrArg _ (Category.comp_id _))).symm
  · have hn := a.hom.naturality (X := (𝟙_ _, _root_.DerivedCategory.Q.obj P))
      (Prod.mkHom (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q) (𝟙 _))
    dsimp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map] at hn
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at hn
    have hmor : ((ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))) T).map
        (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q)).app (_root_.DerivedCategory.Q.obj P) =
      Functor.LaxMonoidal.ε _root_.DerivedCategory.Q ▷ _root_.DerivedCategory.Q.obj P := rfl
    rw [hmor] at hn
    transport_exact hn
  · have hm := ha (𝟙_ _) P h1 hrep
    have hμ : (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.μ _root_.DerivedCategory.Q (𝟙_ _) P) ≫
        (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
          ((realizationRepresentativesTensorIso T (R l E n)).hom.app (⟨𝟙_ _, h1⟩, ⟨P, hrep⟩)) =
          𝟙 _ := by
      rw [← Functor.map_comp]
      transport_exact (congrArg (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso T (R l E n)).inv_hom_id_app
          (⟨𝟙_ _, h1⟩, ⟨P, hrep⟩))).trans
        ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map_id _)
    have key := congrArg (fun f ↦ (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
      (Functor.LaxMonoidal.μ _root_.DerivedCategory.Q (𝟙_ _) P) ≫ f) hm
    dsimp only at key
    rw [reassoc_of% hμ] at key
    have key2 := key =≫ _root_.DerivedCategory.Q.map
      (((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex (.up ℤ)).map
        (λ_ P).hom)
    simp only [Category.assoc] at key2
    rw [Functor.map_comp]
    transport_exact key2.symm
  · exact ((congrArg _root_.DerivedCategory.Q.map
      (totalTensor_map_comp_realizationUnitorChain l E T n P)).symm.trans
      (_root_.DerivedCategory.Q.map_comp _ _))
  · have hn := NatTrans.naturality_prod_id_right ((b.calculus T).levelTensorModels n).comparison.inv
      (X := ⟨_, h1.1⟩) (X' := ⟨_, hU⟩)
      (ObjectProperty.homMk (realizationTensorUnitChainIso l E T n).hom) ⟨_, hrep.1⟩
    transport_exact hn.symm
  · rw [← levelTensorUnitIso_hom_app_Q_of_isUnitScalar l E b T n adj P' hP' hP'f hrep.1 g
      (isUnitScalar_realizationUnitorChain l E T n P)]
    exact ((b.calculus T).levelTensorModels n).comparison.inv_hom_id_app_assoc _ _

end SpTowerProjection

end AlgebraicGeometry.ProEtale
