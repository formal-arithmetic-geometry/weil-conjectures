/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.CoefficientRingedTensorHomModel
public import WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle
public import WeilConjectures.FromJoel.Algebra.Homology.BifunctorShift
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import all WeilConjectures.Algebra.Homology.RingedDerivedTensorHomAdjunction

/-!
# Derived tensor product with a shifted single exact twist

Let `L` be a sheaf of modules on a ringed site such that `- ⊗ L` is exact. For a derived tensor
product presented by K-flat representatives (`CoefficientTensorModels`), the derived tensor product
`L[n] ⊗ -` is computed by the termwise tensor product with `L` followed by the shift by `n`.

## Main definitions

* `WeilConjectures.CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor`: if `F ≅ - ⊗ L` is
  exact, then `F` derived and shifted by `n` is the derived tensor product with `L[n]`.

## Main statements

* `WeilConjectures.coefficientKFlatInclusion_comp_Q_isLocalization`: K-flat complexes present the
  derived category.
* `WeilConjectures.isKFlatIndependentCoefficients_shift_single`: `L[n]` is K-flat if `- ⊗ L` is
  exact.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u c v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace WeilConjectures

/-- An exact functor sends acyclic complexes to acyclic complexes. -/
theorem acyclic_mapHomologicalComplex_of_exact {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    [Abelian 𝒜] [Abelian ℬ] (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {K : CochainComplex 𝒜 ℤ} (hK : K.Acyclic) :
    ((G.mapHomologicalComplex (.up ℤ)).obj K).Acyclic :=
  fun i ↦ (hK i).map G

/-- A shift of an acyclic cochain complex is acyclic. -/
theorem acyclic_shift {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {K : CochainComplex 𝒜 ℤ}
    (hK : K.Acyclic) (m : ℤ) : (K⟦m⟧).Acyclic := by
  apply (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mp
  apply (HomotopyCategory.subcategoryAcyclic 𝒜).prop_of_iso
    ((HomotopyCategory.quotient 𝒜 (.up ℤ)).commShiftIso m |>.app K).symm
  exact (HomotopyCategory.subcategoryAcyclic 𝒜).le_shift m _
    ((HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mpr hK)

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Sheaf J CommRingCat.{max c v u})

attribute [local instance] SheafOfModules.isMonoidal_W_independentCoefficients
  SheafOfModules.monoidalCategory SheafOfModules.symmetricCategory
  SheafOfModules.preservesZeroMorphisms_curriedTensor_independentCoefficients
  SheafOfModules.preservesZeroMorphisms_curriedTensor_obj_independentCoefficients

set_option hygiene false in
/-- Module sheaves over `A`. -/
local notation "𝓜" =>
  SheafOfModules.{max c v u} ((sheafCompose J (forget₂ CommRingCat.{max c v u}
    RingCat.{max c v u})).obj A)

variable [HasSheafify J AddCommGrpCat.{max c v u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max c v u}]

/-- The tensor bifunctor of module sheaves is additive in the first variable. -/
theorem curriedTensor_additive_independentCoefficients : (curriedTensor 𝓜).Additive where
  map_add {X Y f g} := by
    refine NatTrans.ext (funext fun M ↦ ?_)
    have := SheafOfModules.tensorLeft_additive_independent A M
    rw [NatTrans.app_add, ← cancel_mono (β_ Y M).hom]
    simp only [curriedTensor_map_app, Preadditive.add_comp,
      BraidedCategory.braiding_naturality_left, ← Preadditive.comp_add]
    congr 1
    exact (tensorLeft M).map_add

/-- K-flat complexes of module sheaves present the derived category. -/
theorem coefficientKFlatInclusion_comp_Q_isLocalization [HasDerivedCategory.{w} 𝓜] :
    (coefficientKFlatInclusion.{u, c, v} J A ⋙ DerivedCategory.Q).IsLocalization
      ((HomologicalComplex.quasiIso _ (.up ℤ)).inverseImage
        (coefficientKFlatInclusion.{u, c, v} J A)) :=
  CategoryTheory.RingedDerivedNative.kFlatLocalization.{c, v, u, w} J A

/-- The total tensor product with a shifted single complex `L[n]` is the termwise tensor product
with `L`, shifted by `n`. -/
def map₂CochainComplexShiftSingleIso (L : 𝓜) (n : ℤ) :
    (curriedTensor 𝓜).map₂CochainComplex.obj
        (((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L)⟦n⟧) ≅
      (tensorLeft L).mapHomologicalComplex (.up ℤ) ⋙ shiftFunctor _ n :=
  letI := curriedTensor_additive_independentCoefficients.{u, c, v} J A
  (curriedTensor 𝓜).map₂CochainComplexObjShiftIso _ n ≪≫
    Functor.isoWhiskerRight
      (CochainComplex.map₂HomologicalComplexObjSingleIso (curriedTensor 𝓜) L) _

/-- If `- ⊗ L` is exact, then the shifted single complex `L[n]` is K-flat. -/
theorem isKFlatIndependentCoefficients_shift_single (L : 𝓜)
    [PreservesFiniteLimits (tensorRight L)] [PreservesFiniteColimits (tensorRight L)] (n : ℤ) :
    CochainComplex.IsKFlatIndependentCoefficients (J := J) (R := A)
      (((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L)⟦n⟧) := by
  intro F hF i
  have (M : 𝓜) := SheafOfModules.tensorLeft_additive_independent A M
  have : (tensorRight L).Additive :=
    Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight L)
  exact (acyclic_shift (acyclic_mapHomologicalComplex_of_exact (tensorRight L) hF) n i).of_iso
    (((shiftFunctor _ n).mapIso (CochainComplex.mapBifunctorSingle₂Iso _ L F)).symm ≪≫
      (CochainComplex.mapBifunctorShift₂Iso F _ (curriedTensor 𝓜) n).symm)

/-- The total tensor product on a morphism which is the identity in the first variable. -/
theorem coefficientTotalTensor_map_id_left (P : CochainComplex 𝓜 ℤ) {Q Q' : CochainComplex 𝓜 ℤ}
    (g : Q ⟶ Q') :
    (coefficientTotalTensor.{u, c, v} J A).map (Prod.mkHom (𝟙 P) g) =
      ((curriedTensor 𝓜).map₂CochainComplex.obj P).map g := by
  dsimp only [coefficientTotalTensor, Functor.uncurry_obj_map]
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact Category.id_comp _

/-- The curried total tensor product agrees with the bifunctor action on cochain complexes. -/
def curryCoefficientTotalTensorIso (P : CochainComplex 𝓜 ℤ) :
    (Functor.curry.obj (coefficientTotalTensor.{u, c, v} J A)).obj P ≅
      (curriedTensor 𝓜).map₂CochainComplex.obj P :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun g ↦ by
    exact (Category.comp_id _).trans
      ((coefficientTotalTensor_map_id_left.{u, c, v} J A P g).trans (Category.id_comp _).symm))

/-- The derived tensor product with a fixed K-flat complex on the left, computed on K-flat
complexes by the total tensor product. -/
def CoefficientTensorModels.leftComparison [HasDerivedCategory.{w} 𝓜]
    {S : CoefficientClosedStructure (derivedInternalHomOfUniverses.{c, v, u, w} J A)}
    (T : CoefficientTensorModels.{u, c, v, w} J A S) (X : ObjectProperty.FullSubcategory
      (CochainComplex.IsKFlatIndependentCoefficients.{c, v, max c v u} (J := J) (R := A))) :
    coefficientKFlatInclusion.{u, c, v} J A ⋙
        (Functor.curry.obj (coefficientTotalTensor.{u, c, v} J A)).obj X.1 ⋙
        DerivedCategory.Q ≅
      (coefficientKFlatInclusion.{u, c, v} J A ⋙ DerivedCategory.Q) ⋙
        (Functor.curry.obj S.tensor).obj (DerivedCategory.Q.obj X.1) :=
  NatIso.ofComponents (fun P ↦ T.comparison.app (X, P)) (fun {P P'} f ↦ by
    have h := T.comparison.hom.naturality (X := (X, P)) (Y := (X, P')) (𝟙 X, f)
    simp only [Functor.comp_map, Functor.prod_map, CategoryTheory.Functor.map_id,
      Functor.curry_obj_obj_map, Functor.comp_obj, Iso.app_hom] at h ⊢
    exact h)

/-- The derived functor of an exact functor `F`, followed by the shift by `n`, computed on
cochain complexes. -/
def mapDerivedCategoryShiftFactors [HasDerivedCategory.{w} 𝓜] (F : 𝓜 ⥤ 𝓜) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) :
    DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ shiftFunctor (DerivedCategory 𝓜) n ≅
      F.mapHomologicalComplex (.up ℤ) ⋙ shiftFunctor (CochainComplex 𝓜 ℤ) n ⋙
        DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.mapDerivedCategoryFactors (shiftFunctor (DerivedCategory 𝓜) n) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.Q.commShiftIso n).symm

/-- If `F ≅ - ⊗ L`, the termwise application of `F` followed by the shift by `n` is the total
tensor product with `L[n]` on the left. -/
def mapHomologicalComplexShiftIsoTotalTensor [HasDerivedCategory.{w} 𝓜] (L : 𝓜) (F : 𝓜 ⥤ 𝓜)
    [F.Additive] (e : F ≅ tensorRight L) (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ shiftFunctor (CochainComplex 𝓜 ℤ) n ⋙ DerivedCategory.Q ≅
      (Functor.curry.obj (coefficientTotalTensor.{u, c, v} J A)).obj
        (((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L)⟦n⟧) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    ((Functor.isoWhiskerRight
        (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight L ≪≫ e.symm) _)
        _).symm ≪≫ (map₂CochainComplexShiftSingleIso.{u, c, v} J A L n).symm ≪≫
      (curryCoefficientTotalTensorIso.{u, c, v} J A _).symm) DerivedCategory.Q

/-- Let `F ≅ - ⊗ L` be an exact functor of module sheaves. For a derived tensor product presented
on K-flat representatives, the derived functor of `F` followed by the shift by `n` is the derived
tensor product `L[n] ⊗ -`. -/
def CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor [HasDerivedCategory.{w} 𝓜]
    {S : CoefficientClosedStructure (derivedInternalHomOfUniverses.{c, v, u, w} J A)}
    (T : CoefficientTensorModels.{u, c, v, w} J A S) (L : 𝓜) (F : 𝓜 ⥤ 𝓜) [hF : F.Additive]
    [hFl : PreservesFiniteLimits F] [hFc : PreservesFiniteColimits F] (e : F ≅ tensorRight L)
    (n : ℤ) :
    F.mapDerivedCategory ⋙ shiftFunctor _ n ≅
      (Functor.curry.obj S.tensor).obj (((DerivedCategory.singleFunctor 𝓜 0).obj L)⟦n⟧) :=
  letI := coefficientKFlatInclusion_comp_Q_isLocalization.{u, c, v, w} J A
  letI : PreservesFiniteLimits (tensorRight L) := preservesFiniteLimits_of_natIso e
  letI : PreservesFiniteColimits (tensorRight L) := preservesFiniteColimits_of_natIso e
  (Localization.whiskeringLeftFunctor' (coefficientKFlatInclusion.{u, c, v} J A ⋙
      DerivedCategory.Q) ((HomologicalComplex.quasiIso _ (.up ℤ)).inverseImage
        (coefficientKFlatInclusion.{u, c, v} J A)) _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (coefficientKFlatInclusion.{u, c, v} J A)
        (mapDerivedCategoryShiftFactors.{u, c, v, w} J A F n ≪≫
          mapHomologicalComplexShiftIsoTotalTensor.{u, c, v, w} J A L F e n) ≪≫
      T.leftComparison J A ⟨_, isKFlatIndependentCoefficients_shift_single.{u, c, v} J A L n⟩ ≪≫
      Functor.isoWhiskerLeft (coefficientKFlatInclusion.{u, c, v} J A ⋙ DerivedCategory.Q)
        ((Functor.curry.obj S.tensor).mapIso ((DerivedCategory.Q.commShiftIso n).app _ ≪≫
          (shiftFunctor _ n).mapIso ((DerivedCategory.singleFunctorIsoCompQ 𝓜 0).app L).symm)))

end WeilConjectures
