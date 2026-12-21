/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitorLevel

/-!
# The derived realization carries the pro-étale left unitor to the level unit constraint

Every pro-étale complex is isomorphic to the localization of a realization representative
(`exists_iso_realizationModel`), so `map_leftUnitor_hom_realization_Q` extends to all complexes
(`AlgebraicGeometry.ProEtale.SpTowerProjection.map_leftUnitor_hom_realization`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme SpTowerShriek SpTowerClasses SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

/-- Every complex of the derived category of pro-étale sheaves is isomorphic to the localization
of a complex whose realization is the level `n` evaluation of a K-flat complex of strict systems
with flat terms. -/
theorem exists_iso_realizationModel (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)]
    {L : proEtaleDerivedCategory T (R l E n) ⥤ D l E T} (adj : L ⊣ Ev l E T n) [IsIso adj.unit]
    (K : DerivedCategory (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))))) :
    ∃ (P : CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ)
      (P' : CochainComplex (S l E T) ℤ)
      (_ : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T))
        (R := systemRing l E T) P')
      (_ : WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1}
        (WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T))
        (systemRing l E T) P')
      (_ : ((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex
          (.up ℤ)).obj P ≅ ((ev l E T n).mapHomologicalComplex (.up ℤ)).obj P'),
      Nonempty (_root_.DerivedCategory.Q.obj P ≅ K) := by
  obtain ⟨P', f, hP', hflat, hf, -⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients
    (_root_.DerivedCategory.Q.objPreimage
      (L.obj ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.obj K)))
  have hP'f : WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology T))
      (systemRing l E T) P' := fun i ↦
    (exactFunctor _ _).prop_of_iso (SheafOfModules.siteSheafTensorRightIso _ (P'.X i)).symm
      (hflat i)
  let Eq := (sfIntrinsicModuleEquivalence T (R l E n)).mapHomologicalComplex (.up ℤ)
  refine ⟨Eq.inverse.obj (((ev l E T n).mapHomologicalComplex (.up ℤ)).obj P'), P', hP', hP'f,
    Eq.counitIso.app _,
    ⟨(sfIntrinsicDerivedEquivalence T (R l E n)).fullyFaithfulFunctor.preimageIso ?_⟩⟩
  exact (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategoryFactors.app _ ≪≫
    _root_.DerivedCategory.Q.mapIso (Eq.counitIso.app _) ≪≫
    ((ev l E T n).mapDerivedCategoryFactors.app P').symm ≪≫
    (Ev l E T n).mapIso (asIso (_root_.DerivedCategory.Q.map f) ≪≫
      _root_.DerivedCategory.Q.objObjPreimageIso _) ≪≫
    (asIso (adj.unit.app _)).symm


/-- **The derived realization carries the pro-étale left unitor to the level unit constraint.**
For a normalized identification `a` of the realized pro-étale derived tensor product with the
level `n` tensor product, the derived realization of the left unitor of a complex `K` is `a`,
followed by `realizationUnitIso ⊗ 1` and the level unit constraint `levelTensorUnitIso`. -/
theorem map_leftUnitor_hom_realization (b : Base l E) (T : Scheme.{u}) (n : ℕ)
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
    (K : DerivedCategory (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))))) :
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map (λ_ K).hom =
      a.hom.app (𝟙_ _, K) ≫
        ((b.calculus T).levelClosed n).tensor.map
          (Prod.mkHom (realizationUnitIso l E T n).hom (𝟙 _)) ≫
        (levelTensorUnitIso l E b T n adj).hom.app
          ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.obj K) := by
  obtain ⟨P, P', hP', hP'f, g, ⟨e⟩⟩ := exists_iso_realizationModel l E T n adj K
  transport_exact Functor.map_leftUnitor_hom_eq_of_iso _ _ a.hom _ _ e
    (map_leftUnitor_hom_realization_Q l E b T n adj a ha P P' hP' hP'f g)

end AlgebraicGeometry.ProEtale.SpTowerProjection
