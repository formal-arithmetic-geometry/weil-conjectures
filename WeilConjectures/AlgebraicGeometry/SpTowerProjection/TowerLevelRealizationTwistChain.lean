/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistChainSummand

/-!
# The chain identity of the twist compatibility

The chain map `CategoryTheory.Functor.singleShiftTensorChainHom` of the realization, followed by
`WeilConjectures.mapHomologicalComplexShiftChainIso`, is the inverse of the total tensor comparison
of the realization followed by `realizationShiftSingleChainHom`
(`AlgebraicGeometry.ProEtale.realizationTwistChain_eq`). It is checked on the summands of the
total tensor complex: only the summand of degree `(-2, k + 2)` is nonzero, where both sides are
the braiding followed by `j` (`AlgebraicGeometry.ProEtale.realizationTwistChain_summand`).

## Main statements

* `AlgebraicGeometry.ProEtale.realizationTwistChain_eq`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [-instance] ConstantScalarRestriction.fixedAbelian
  ConstantScalarRestriction.fixedPreadditive ConstantScalarRestriction.fixedZeroMorphisms
  ConstantScalarRestriction.fixedMonoidal ConstantScalarRestriction.fixedSymmetric
  ConstantScalarRestriction.fixedClosed ConstantScalarRestriction.fixedTensorAdditive
  ConstantScalarRestriction.fixedGrothendieck ConstantScalarRestriction.fixedSmallColimits
  ConstantScalarRestriction.fixedFlatResolutions

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

attribute [local instance] DerivedCategory.braidedCategory'

set_option hygiene false in
local notation "𝐌" => ModuleCat.{u + 1} (ULift.{u + 1, u} A)

set_option hygiene false in
local notation "𝐅" => (sfIntrinsicModuleEquivalence T A).functor

set_option hygiene false in
local notation "𝐒" => (HomologicalComplex.single (Sheaf (ProEt.topology T) 𝐌) (.up ℤ) 0)

set_option hygiene false in
local notation "𝐒𝐌" =>
  ((HomologicalComplex.single (proEtaleRingModules T (proEtaleConstantRing T A))
    (.up ℤ) 0).obj M)⟦(2 : ℤ)⟧

set_option hygiene false in
/-- The total tensor product of complexes of module sheaves. -/
local notation "𝐓𝐨𝐭" => WeilConjectures.coefficientTotalTensor.{u + 1, u + 1, u} (ProEt.topology T)
  (proEtaleConstantRing T A)

set_option hygiene false in
/-- The realization of `P` is K-flat. -/
local notation "𝐊𝐅(" P ")" => CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
  (J := ProEt.topology T) (R := proEtaleConstantRing T A)
  (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)

set_option hygiene false in
/-- The realization of `P` has flat terms. -/
local notation "𝐅𝐓(" P ")" => WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1}
  (ProEt.topology T) (proEtaleConstantRing T A)
  (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)
/-- The realization tensor comparison, the braiding and a map `F S ⟶ M` of the form `F g ≫ j`. -/
theorem realizationTensorIso_inv_app_map_braiding (S B X : Sheaf (ProEt.topology T) 𝐌)
    (g : S ⟶ X) {M : proEtaleRingModules T (proEtaleConstantRing T A)}
    (j : (finiteCoefficientIntrinsicRealization T A).obj X ⟶ M) :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    letI := SheafOfModules.symmetricCategory (proEtaleConstantRing T A)
    (realizationTensorIso T A).inv.app (S, B) ≫
      (finiteCoefficientIntrinsicRealization T A).map (g ▷ B ≫ (β_ X B).hom) ≫
      (realizationTensorIso T A).hom.app (B, X) ≫
      (finiteCoefficientIntrinsicRealization T A).obj B ◁ j =
    ((finiteCoefficientIntrinsicRealization T A).map g ≫ j) ▷
        (finiteCoefficientIntrinsicRealization T A).obj B ≫
      (β_ M ((finiteCoefficientIntrinsicRealization T A).obj B)).hom := by
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  let := SheafOfModules.symmetricCategory (proEtaleConstantRing T A)
  have hn := (realizationTensorIso T A).hom.naturality (Prod.mkHom (𝟙 B) g)
  have hb := map_braiding_hom_comp_realizationTensorIso_hom_app T A S B
  dsimp only [Functor.comp_map, Functor.prod_map, Prod.mkHom, tensor_map] at hn
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom] at hn
  erw [MonoidalCategory.id_tensorHom] at hn
  rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_naturality_left,
    Functor.map_comp, Category.assoc, reassoc_of% hn, reassoc_of% hb, Iso.inv_hom_id_app_assoc,
    MonoidalCategory.whiskerLeft_comp]
  rfl

/-- The summand of degree `(-2, k + 2)` of the chain identity `realizationTwistChain_eq`, in
module sheaves. -/
theorem realizationTwistChain_summand (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A)) (j : 𝐅.obj X ≅ M)
    (B : Sheaf (ProEt.topology T) 𝐌) :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    letI := SheafOfModules.symmetricCategory (proEtaleConstantRing T A)
    (realizationTensorIso T A).inv.app ((CochainComplex.singleShift X 2).X (-2), B) ≫
      𝐅.map ((CochainComplex.singleShiftXIso X 2).hom ▷ B ≫ (β_ X B).hom) ≫
      (realizationTensorRightIso T A X M j).hom.app B =
    (realizationShiftSingleChainHom T A X M j).f (-2) ▷ 𝐅.obj B ≫
      (WeilConjectures.singleShiftXIso.{u + 1, u + 1, u} (ProEt.topology T)
        (proEtaleConstantRing T A) M 2).hom ▷ 𝐅.obj B ≫
      (β_ M (𝐅.obj B)).hom ≫
      (SheafOfModules.siteSheafTensorRightIso (proEtaleConstantRing T A) M).inv.app (𝐅.obj B) := by
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  let := SheafOfModules.symmetricCategory (proEtaleConstantRing T A)
  -- the component of `realizationTensorRightIso`
  have hσ : (realizationTensorRightIso T A X M j).hom.app B =
      (realizationTensorIso T A).hom.app (B, X) ≫ 𝐅.obj B ◁ j.hom ≫
        (SheafOfModules.siteSheafTensorRightIso (proEtaleConstantRing T A) M).inv.app (𝐅.obj B) :=
    rfl
  -- the degree `-2` part of `φ`
  have hφ : (realizationShiftSingleChainHom T A X M j).f (-2) ≫
      (WeilConjectures.singleShiftXIso.{u + 1, u + 1, u} (ProEt.topology T)
        (proEtaleConstantRing T A) M 2).hom =
      𝐅.map (CochainComplex.singleShiftXIso X 2).hom ≫ j.hom := by
    transport_exact 𝐅.singleShiftChainHom_f_singleShiftXIso X 2 j.hom
  have hn := (realizationTensorIso T A).hom.naturality
    (Prod.mkHom (𝟙 B) (CochainComplex.singleShiftXIso X 2).hom)
  have hb := map_braiding_hom_comp_realizationTensorIso_hom_app T A
    ((CochainComplex.singleShift X 2).X (-2)) B
  dsimp only [Functor.comp_map, Functor.prod_map, Prod.mkHom, tensor_map] at hn
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom] at hn
  erw [MonoidalCategory.id_tensorHom] at hn
  have h := realizationTensorIso_inv_app_map_braiding T A ((CochainComplex.singleShift X 2).X (-2))
    B X (CochainComplex.singleShiftXIso X 2).hom j.hom =≫
      (SheafOfModules.siteSheafTensorRightIso (proEtaleConstantRing T A) M).inv.app (𝐅.obj B)
  simp only [Category.assoc] at h
  rw [hσ, ← comp_whiskerRight_assoc, hφ]
  exact h

/-- The right-hand side of `realizationTwistChain_eq` on the summand of degree `(-2, k + 2)`. -/
theorem realizationTwistChain_summand_right (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    (j : 𝐅.obj X ≅ M) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) (k : ℤ)
    (hpq : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (-2, k + 2) = k) :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    letI := SheafOfModules.symmetricCategory (proEtaleConstantRing T A)
    HomologicalComplex.ιMapBifunctor
        ((𝐅.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.singleShift X 2))
        ((𝐅.mapHomologicalComplex (.up ℤ)).obj P) (curriedTensor _) (.up ℤ) (-2) (k + 2) k hpq ≫
      ((𝐓𝐨𝐭).map (Prod.mkHom (realizationShiftSingleChainHom T A X M j) (𝟙 _)) ≫
        (letI := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
          (ProEt.topology T);
        letI := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1}
          (ProEt.topology T);
        (WeilConjectures.mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u} (ProEt.topology T)
          (proEtaleConstantRing T A) M
          (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
            (A := proEtaleConstantRing T A) M)
          (SheafOfModules.siteSheafTensorRightIso _ M) 2).inv.app
            ((𝐅.mapHomologicalComplex (.up ℤ)).obj P))).f k =
    (realizationShiftSingleChainHom T A X M j).f (-2) ▷ 𝐅.obj (P.X (k + 2)) ≫
      (WeilConjectures.singleShiftXIso.{u + 1, u + 1, u} (ProEt.topology T)
        (proEtaleConstantRing T A) M 2).hom ▷ 𝐅.obj (P.X (k + 2)) ≫
      (β_ M (𝐅.obj (P.X (k + 2)))).hom ≫
      (SheafOfModules.siteSheafTensorRightIso (proEtaleConstantRing T A) M).inv.app
        (𝐅.obj (P.X (k + 2))) := by
  let := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (ProEt.topology T)
  let := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1} (ProEt.topology T)
  rw [HomologicalComplex.comp_f, reassoc_of% (ι_coefficientTotalTensor_map_f T A
    (realizationShiftSingleChainHom T A X M j) (-2) (k + 2) k hpq)]
  exact congrArg _ (WeilConjectures.ιMapBifunctor_mapHomologicalComplexShiftChainIso_inv_app_f.{
    u + 1, u + 1, u} (ProEt.topology T) (proEtaleConstantRing T A) M
    (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)
    (SheafOfModules.siteSheafTensorRightIso _ M) 2 k ((𝐅.mapHomologicalComplex (.up ℤ)).obj P))

/-- **The chain identity of the twist compatibility.** The chain map `singleShiftTensorChainHom` of
the realization followed by `mapHomologicalComplexShiftChainIso` is the inverse of the total tensor
comparison of the realization followed by `realizationShiftSingleChainHom`. -/
theorem realizationTwistChain_eq (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    (j : 𝐅.obj X ≅ M) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) :
    (𝐅.singleShiftTensorChainHom
        (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M) X
        (realizationTensorRightIso T A X M j) P 2 ≫
      (letI := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
          (ProEt.topology T);
        letI := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1}
          (ProEt.topology T);
        (WeilConjectures.mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u} (ProEt.topology T)
          (proEtaleConstantRing T A) M
          (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
            (A := proEtaleConstantRing T A) M)
          (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app
            ((𝐅.mapHomologicalComplex (.up ℤ)).obj P))) =
      (realizationTotalTensorIso' T A (CochainComplex.singleShift X 2) P).inv ≫
        (𝐓𝐨𝐭).map (Prod.mkHom (realizationShiftSingleChainHom T A X M j) (𝟙 _)) := by
  rw [← cancel_epi (realizationTotalTensorIso' T A (CochainComplex.singleShift X 2) P).hom,
    Iso.hom_inv_id_assoc]
  let := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (ProEt.topology T)
  let := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1} (ProEt.topology T)
  rw [← cancel_mono ((WeilConjectures.mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
    (ProEt.topology T) (proEtaleConstantRing T A) M
    (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1} (A := proEtaleConstantRing T A) M)
    (SheafOfModules.siteSheafTensorRightIso _ M) 2).inv.app
      ((𝐅.mapHomologicalComplex (.up ℤ)).obj P))]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ (fun k ↦ ?_)
  refine HomologicalComplex.mapBifunctor.hom_ext (fun p q hpq ↦ ?_)
  by_cases hp : p = -2
  · subst hp
    obtain rfl : q = k + 2 := by simp at hpq; omega
    exact (realizationTwistChain_summand_left T A X M j P k hpq).trans
      ((realizationTwistChain_summand T A X M j (P.X (k + 2))).trans
        (realizationTwistChain_summand_right T A X M j P k hpq).symm)
  · have h0 : IsZero ((CochainComplex.singleShift X 2).X p) := by
      unfold CochainComplex.singleShift
      exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X (p + 2) (by omega)
    have h1 : IsZero (𝐅.obj ((CochainComplex.singleShift X 2).X p)) := Functor.map_isZero _ h0
    let := SheafOfModules.preservesZeroMorphisms_curriedTensor_independentCoefficients
      (proEtaleConstantRing T A)
    exact (((curriedTensor _).map_isZero h1).obj _).eq_of_src _ _

end AlgebraicGeometry.ProEtale
