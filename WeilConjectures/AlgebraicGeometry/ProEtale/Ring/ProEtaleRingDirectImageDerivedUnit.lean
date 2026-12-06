/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtale.Ring.ProEtaleRingSheafChangeAdjunctionSupplement
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitShift

/-!
# The derived unit of the pro-étale ring direct image

For the pro-étale direct image `G` of modules along a morphism of schemes with identified
coefficient rings, `proEtaleRingDirectImageDerivedUnit` is the right-derived unit
`Q (G K) ⟶ RG (Q K)` on cochain complexes. We show that it is natural in `K`
(`proEtaleRingDirectImageDerivedUnit_naturality`), invertible on K-injective complexes
(`isIso_proEtaleRingDirectImageDerivedUnit`) and compatible with the shifts
(`proEtaleRingDirectImageDerivedUnit_commShift`). We also record the normalization of the
derived restriction/direct-image comparison
(`proEtaleRingRestrictionDerivedDirectImage_hom_app_Q`).

These are deduced from the general natural transformation
`Functor.rightDerivedFunctorUnitComplexes`, the right-derived unit on cochain complexes
of an additive functor, which commutes with the shifts.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

/-- The inverse of `F.mapHomotopyCategoryFactors` has identity components. -/
lemma mapHomotopyCategoryFactors_inv_app {V W : Type*} [Category V] [Category W]
    [Preadditive V] [Preadditive W] (F : V ⥤ W) [F.Additive] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex V c) :
    (F.mapHomotopyCategoryFactors c).inv.app K = 𝟙 _ := rfl

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [Abelian.HasKInjectiveResolutions A]
  (F : A ⥤ B) [F.Additive]

/-- The right-derived unit of an additive functor on cochain complexes, obtained from
`F.rightDerivedFunctorUnit` and the canonical quotient identifications. -/
noncomputable def rightDerivedFunctorUnitComplexes :
    F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ F.rightDerivedFunctor :=
  whiskerLeft _ (DerivedCategory.quotientCompQhIso B).inv ≫
    (associator (F.mapHomologicalComplex (.up ℤ)) (HomotopyCategory.quotient B (.up ℤ))
      DerivedCategory.Qh).inv ≫
    whiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).inv DerivedCategory.Qh ≫
    (associator (HomotopyCategory.quotient A (.up ℤ)) (F.mapHomotopyCategory (.up ℤ))
      DerivedCategory.Qh).hom ≫
    whiskerLeft (HomotopyCategory.quotient A (.up ℤ)) F.rightDerivedFunctorUnit ≫
    (associator (HomotopyCategory.quotient A (.up ℤ)) DerivedCategory.Qh
      F.rightDerivedFunctor).inv ≫
    whiskerRight (DerivedCategory.quotientCompQhIso A).hom F.rightDerivedFunctor

/-- The components of `rightDerivedFunctorUnitComplexes`. -/
lemma rightDerivedFunctorUnitComplexes_app (K : CochainComplex A ℤ) :
    F.rightDerivedFunctorUnitComplexes.app K =
      (DerivedCategory.quotientCompQhIso B).inv.app _ ≫
        F.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient _ _).obj K) ≫
        F.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso A).hom.app K) := by
  simp only [rightDerivedFunctorUnitComplexes, NatTrans.comp_app, whiskerLeft_app,
    whiskerRight_app, associator_hom_app, associator_inv_app, mapHomotopyCategoryFactors_inv_app,
    Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The right-derived unit on cochain complexes commutes with the shifts. -/
instance commShift_rightDerivedFunctorUnitComplexes :
    NatTrans.CommShift F.rightDerivedFunctorUnitComplexes ℤ := by
  dsimp only [rightDerivedFunctorUnitComplexes]
  infer_instance

end CategoryTheory.Functor

namespace AlgebraicGeometry.Scheme

attribute [local instance] proEtaleRingRestrictScalars_preservesFiniteLimits
  proEtaleRingRestrictScalars_preservesFiniteColimits

variable {U V : Scheme.{u}} (f : U ⟶ V)
  (RV SV : Sheaf (ProEt.topology V) CommRingCat.{u + 1})
  (RU SU : Sheaf (ProEt.topology U) CommRingCat.{u + 1})
  (aV : RV ⟶ SV) (aU : RU ⟶ SU)
  (cR : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj RV ≅ RU)
  (cS : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj SV ≅ SU)
  (comm : cR.hom ≫ aU = (proEtaleSheafInverseImage f CommRingCat.{u + 1}).map aV ≫ cS.hom)

/-- The derived unit of the direct image is a component of `rightDerivedFunctorUnitComplexes`. -/
lemma proEtaleRingDirectImageDerivedUnit_eq (K : CochainComplex (proEtaleRingModules U RU) ℤ) :
    proEtaleRingDirectImageDerivedUnit f RV RU cR K =
      (proEtaleRingModuleDirectImage f RV RU cR).rightDerivedFunctorUnitComplexes.app K := by
  rw [Functor.rightDerivedFunctorUnitComplexes_app]
  rfl

/-- The derived unit of the direct image is natural in the cochain complex. -/
theorem proEtaleRingDirectImageDerivedUnit_naturality
    {K K' : CochainComplex (proEtaleRingModules U RU) ℤ} (h : K ⟶ K') :
    DerivedCategory.Q.map
        (((proEtaleRingModuleDirectImage f RV RU cR).mapHomologicalComplex (.up ℤ)).map h) ≫
      proEtaleRingDirectImageDerivedUnit f RV RU cR K' =
    proEtaleRingDirectImageDerivedUnit f RV RU cR K ≫
      (proEtaleRingDerivedDirectImage f RV RU cR).map (DerivedCategory.Q.map h) := by
  rw [proEtaleRingDirectImageDerivedUnit_eq, proEtaleRingDirectImageDerivedUnit_eq]
  exact (proEtaleRingModuleDirectImage f RV RU cR).rightDerivedFunctorUnitComplexes.naturality h

/-- The derived unit of the direct image is invertible on K-injective complexes. -/
theorem isIso_proEtaleRingDirectImageDerivedUnit
    (K : CochainComplex (proEtaleRingModules U RU) ℤ) [K.IsKInjective] :
    IsIso (proEtaleRingDirectImageDerivedUnit f RV RU cR K) := by
  dsimp only [proEtaleRingDirectImageDerivedUnit]
  infer_instance

/-- The derived unit of the direct image commutes with the shifts. -/
theorem proEtaleRingDirectImageDerivedUnit_commShift
    (K : CochainComplex (proEtaleRingModules U RU) ℤ) (n : ℤ) :
    proEtaleRingDirectImageDerivedUnit f RV RU cR (K⟦n⟧) ≫
        (proEtaleRingDerivedDirectImage f RV RU cR).map
          ((DerivedCategory.Q.commShiftIso n).hom.app K) ≫
        ((proEtaleRingDerivedDirectImage f RV RU cR).commShiftIso n).hom.app
          (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
          ((((proEtaleRingModuleDirectImage f RV RU cR).mapHomologicalComplex
            (.up ℤ)).commShiftIso n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          (((proEtaleRingModuleDirectImage f RV RU cR).mapHomologicalComplex (.up ℤ)).obj K) ≫
        (proEtaleRingDirectImageDerivedUnit f RV RU cR K)⟦n⟧' := by
  have h := NatTrans.shift_app_comm
    (proEtaleRingModuleDirectImage f RV RU cR).rightDerivedFunctorUnitComplexes n K
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  rw [proEtaleRingDirectImageDerivedUnit_eq, proEtaleRingDirectImageDerivedUnit_eq]
  exact h.symm

/-- The normalization of the derived restriction/direct-image comparison against the
derived units and the identity-on-sections underived comparison. -/
theorem proEtaleRingRestrictionDerivedDirectImage_hom_app_Q
    (K : CochainComplex (proEtaleRingModules U SU) ℤ) :
    (proEtaleRingRestrictScalars aV).mapDerivedCategory.map
        (proEtaleRingDirectImageDerivedUnit f SV SU cS K) ≫
      (proEtaleRingRestrictionDerivedDirectImage f RV SV RU SU aV aU cR cS comm).hom.app
        (DerivedCategory.Q.obj K) ≫
      (proEtaleRingDerivedDirectImage f RV RU cR).map
        ((proEtaleRingRestrictScalars aU).mapDerivedCategoryFactors.hom.app K) =
    (proEtaleRingRestrictScalars aV).mapDerivedCategoryFactors.hom.app
        (((proEtaleRingModuleDirectImage f SV SU cS).mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex
          (proEtaleRingRestrictionDirectImage f RV SV RU SU aV aU cR cS comm)
            (.up ℤ)).hom.app K) ≫
      proEtaleRingDirectImageDerivedUnit f RV RU cR
        (((proEtaleRingRestrictScalars aU).mapHomologicalComplex (.up ℤ)).obj K) :=
  (Classical.choose_spec
    (proEtaleRingRestrictionDerivedDirectImage_existsUnique
      f RV SV RU SU aV aU cR cS comm)).1 K

end AlgebraicGeometry.Scheme
