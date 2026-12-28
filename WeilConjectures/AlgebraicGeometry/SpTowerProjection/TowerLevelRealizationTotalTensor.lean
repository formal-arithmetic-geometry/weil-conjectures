/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensorComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.TowerP1TensorCoordinates

/-!
# The total tensor comparison of the realization on summands

The total tensor comparison `AlgebraicGeometry.ProEtale.realizationTotalTensorIso` of the
realization of finite coefficients is, on each summand `P^p ⊗ Q^q` of the total tensor complex,
the inverse of the ordinary comparison `AlgebraicGeometry.ProEtale.realizationTensorIso`
followed by the realization of the summand inclusion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- The total tensor comparison of the realization on a summand `P^p ⊗ Q^q`: it is the inverse
of the ordinary comparison `realizationTensorIso` followed by the realization of the summand
inclusion. -/
theorem ι_realizationTotalTensorIso_hom_app_f
    (P Q : CochainComplex (Sheaf (Scheme.ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (p q k : ℤ) (h : p + q = k) :
    letI := SheafOfModules.monoidalCategory (Scheme.proEtaleConstantRing T A)
    HomologicalComplex.ιMapBifunctor
        (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)
        (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj Q)
        (MonoidalCategory.curriedTensor _) (.up ℤ) p q k h ≫
      ((realizationTotalTensorIso T A).hom.app (P, Q)).f k =
    (realizationTensorIso T A).inv.app (P.X p, Q.X q) ≫
      (finiteCoefficientIntrinsicRealization T A).map
        (HomologicalComplex.ιMapBifunctor P Q (MonoidalCategory.curriedTensor _) (.up ℤ)
          p q k h) := by
  rw [realizationTotalTensorIso_hom_app]
  simp only [tensorPullbackTotal, tensorPullbackTotalComponent,
    HomologicalComplex.ι_mapBifunctorDesc]
  rfl

/-- The total tensor comparison of the realization, `TotM(F P, F Q) ≅ F (P ⊗ Q)`, with the total
tensor of modules written as `WeilConjectures.SemilinearSections.totalTensor`. -/
def realizationTotalIso
    (P Q : CochainComplex (Sheaf (Scheme.ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1}
        (Scheme.ProEt.topology T) (Scheme.proEtaleConstantRing T A)).obj
      (((Scheme.sfIntrinsicModuleEquivalence T A).functor.mapHomologicalComplex (.up ℤ)).obj P,
        ((Scheme.sfIntrinsicModuleEquivalence T A).functor.mapHomologicalComplex (.up ℤ)).obj Q) ≅
      ((Scheme.sfIntrinsicModuleEquivalence T A).functor.mapHomologicalComplex (.up ℤ)).obj
        (P ⊗ Q) :=
  (realizationTotalTensorIso T A).app (P, Q)

/-- `realizationTotalIso` on a summand `P^p ⊗ Q^q`. -/
theorem tensorSummand_realizationTotalIso_hom_f
    (P Q : CochainComplex (Sheaf (Scheme.ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (p q k : ℤ) (h : p + q = k) :
    WeilConjectures.SemilinearSections.tensorSummand.{u + 1, u, u + 1}
        (Scheme.ProEt.topology T) (Scheme.proEtaleConstantRing T A)
        (((Scheme.sfIntrinsicModuleEquivalence T A).functor.mapHomologicalComplex (.up ℤ)).obj P)
        (((Scheme.sfIntrinsicModuleEquivalence T A).functor.mapHomologicalComplex (.up ℤ)).obj Q)
        p q k h ≫
      (realizationTotalIso T A P Q).hom.f k =
    (realizationTensorIso T A).inv.app (P.X p, Q.X q) ≫
      (Scheme.sfIntrinsicModuleEquivalence T A).functor.map
        (HomologicalComplex.ιMapBifunctor P Q (MonoidalCategory.curriedTensor _) (.up ℤ)
          p q k h) :=
  ι_realizationTotalTensorIso_hom_app_f T A P Q p q k h

end AlgebraicGeometry.ProEtale
