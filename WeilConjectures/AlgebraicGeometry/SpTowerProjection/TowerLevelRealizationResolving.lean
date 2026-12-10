/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPureModel
public import WeilConjectures.AlgebraicGeometry.ResolvingRepresentativeWhiskering
public import WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
public import WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients

/-!
# Resolving representatives through the intrinsic realization

A complex of pro-étale sheaves of `A`-modules is a *realization representative* if its intrinsic
realization (a complex of modules over the constant ring sheaf) is K-flat with flat terms. Every
complex admits a quasi-isomorphism from a realization representative, so restriction of functors
out of the derived category to pairs of realization representatives is fully faithful.

## Main statements

* `AlgebraicGeometry.ProEtale.exists_realizationRepresentative_quasiIso`
* `AlgebraicGeometry.ProEtale.realizationRepresentatives_fullyFaithful`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- Complexes of pro-étale sheaves of `A`-modules whose intrinsic realization is K-flat with flat
terms. -/
def realizationRepresentatives : ObjectProperty (CochainComplex
    (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) := fun P ↦
  CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A)
      (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P) ∧
    WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A)
      (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)

section Iso

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{u + 1}}

/-- K-flatness (with independent coefficient universes) is invariant under isomorphism. -/
theorem isKFlatIndependentCoefficients_of_iso
    {K K' : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} J R) ℤ}
    (e : K ≅ K')
    (h : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1} (J := J) (R := R) K) :
    CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1} (J := J) (R := R) K' := by
  let := SheafOfModules.isMonoidal_W_independentCoefficients R
  let := SheafOfModules.monoidalCategory R
  let := SheafOfModules.preservesZeroMorphisms_curriedTensor_independentCoefficients R
  let := SheafOfModules.preservesZeroMorphisms_curriedTensor_obj_independentCoefficients R
  intro V hV i
  exact (h V hV i).of_iso (((MonoidalCategory.curriedTensor _).map₂CochainComplex.obj V).mapIso e)

/-- Flatness of all terms is invariant under isomorphism of complexes. -/
theorem flatTerms_of_iso
    {K K' : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} J R) ℤ}
    (e : K ≅ K') (h : WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1} J R K) :
    WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1} J R K' := by
  intro p
  let := SheafOfModules.isMonoidal_W_independentCoefficients R
  let := SheafOfModules.monoidalCategory R
  let ep := (HomologicalComplex.eval _ _ p).mapIso e
  let t : MonoidalCategory.tensorRight (K.X p) ≅ MonoidalCategory.tensorRight (K'.X p) :=
    (MonoidalCategory.curriedTensor _).flip.mapIso ep
  exact ((exactFunctor _ _).prop_of_iso (SheafOfModules.siteSheafTensorRightIso R (K'.X p)).symm
    ((exactFunctor _ _).prop_of_iso t
      ((exactFunctor _ _).prop_of_iso (SheafOfModules.siteSheafTensorRightIso R (K.X p)) (h p))))

end Iso

omit [Finite A] in
/-- Every complex of pro-étale sheaves of `A`-modules admits a quasi-isomorphism from a
realization representative. -/
theorem exists_realizationRepresentative_quasiIso
    (G : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    ∃ (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
      (s : P ⟶ G), QuasiIso s ∧ realizationRepresentatives T A P := by
  let F := finiteCoefficientIntrinsicRealization T A
  let : F.IsEquivalence := (finiteCoefficientIntrinsicRealization_exact T A).1
  let : F.Additive := (finiteCoefficientIntrinsicRealization_exact T A).2.1
  let : PreservesFiniteLimits F := (finiteCoefficientIntrinsicRealization_exact T A).2.2.1
  let : PreservesFiniteColimits F := (finiteCoefficientIntrinsicRealization_exact T A).2.2.2
  let E := F.asEquivalence.mapHomologicalComplex (.up ℤ)
  obtain ⟨K, f, hK, hflat, hf, -⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients (E.functor.obj G)
  have hs : ∀ n, SheafOfModules.IsFlatOnSite (J := ProEt.topology T)
      (R := proEtaleConstantRing T A) (K.X n) := fun n ↦
    (exactFunctor _ _).prop_of_iso (SheafOfModules.siteSheafTensorRightIso _ (K.X n)).symm
      (hflat n)
  refine ⟨E.inverse.obj K, E.inverse.map f ≫ E.unitInv.app G, ?_,
    isKFlatIndependentCoefficients_of_iso (E.counitIso.app K).symm hK,
    flatTerms_of_iso (E.counitIso.app K).symm hs⟩
  have h : E.functor.map (E.inverse.map f ≫ E.unitInv.app G) = E.counit.app K ≫ f := by
    rw [Functor.map_comp, ← E.counit_app_functor]
    exact E.counit.naturality f
  have hq : QuasiIso (E.functor.map (E.inverse.map f ≫ E.unitInv.app G)) := by
    rw [h]
    infer_instance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F).1 hq

omit [Finite A] in
/-- Restriction of functors out of (pairs of objects of) the derived category of pro-étale sheaves
of `A`-modules to pairs of realization representatives is fully faithful. -/
theorem realizationRepresentatives_fullyFaithful
    [HasDerivedCategory (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))]
    (D : Type*) [Category D] :
    Nonempty (((Functor.whiskeringLeft
      ((realizationRepresentatives T A).FullSubcategory ×
        (realizationRepresentatives T A).FullSubcategory)
      (DerivedCategory (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ×
        DerivedCategory (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))))
      D).obj
      (((realizationRepresentatives T A).ι ⋙ DerivedCategory.Q).prod
        ((realizationRepresentatives T A).ι ⋙ DerivedCategory.Q))).FullyFaithful) := by
  let C := Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
  let P := realizationRepresentatives T A
  let H : ObjectProperty (HomotopyCategory C (.up ℤ)) := fun X ↦ P X.as
  have hres (X : HomotopyCategory C (.up ℤ)) :
      ∃ (Y : H.FullSubcategory) (f : Y.obj ⟶ X), HomotopyCategory.quasiIso C (.up ℤ) f := by
    obtain ⟨P, f, hq, hP⟩ := exists_realizationRepresentative_quasiIso T A X.as
    exact ⟨⟨(HomotopyCategory.quotient C (.up ℤ)).obj P, hP⟩,
      (HomotopyCategory.quotient C (.up ℤ)).map f,
      (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 hq⟩
  obtain ⟨ff⟩ := resolvingRepresentativesFullyFaithfulWhiskering D
    (HomotopyCategory.quotient C (.up ℤ)) HomotopyCategory.quotient_obj_surjective
    (HomotopyCategory.quasiIso C (.up ℤ)) DerivedCategory.Qh P H (fun _ ↦ Iff.rfl) hres
  exact ⟨ff.ofIso ((Functor.whiskeringLeft _ _ D).mapIso
    (NatIso.prod (Functor.isoWhiskerLeft P.ι (DerivedCategory.quotientCompQhIso C))
      (Functor.isoWhiskerLeft P.ι (DerivedCategory.quotientCompQhIso C))))⟩

omit [Finite A] in
/-- Every object of the derived category is isomorphic to the localization of a realization
representative. -/
instance essSurj_realizationRepresentatives
    [HasDerivedCategory (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))] :
    ((realizationRepresentatives T A).ι ⋙ DerivedCategory.Q).EssSurj where
  mem_essImage d := by
    obtain ⟨P, s, hs, hP⟩ := exists_realizationRepresentative_quasiIso T A
      (DerivedCategory.Q.objPreimage d)
    exact ⟨⟨P, hP⟩, ⟨asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso d⟩⟩

end AlgebraicGeometry.ProEtale
