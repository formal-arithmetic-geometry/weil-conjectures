/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationRepresentativesTensor
import all WeilConjectures.Algebra.Homology.OpenTensorNormalization.OpenOperationModels

/-!
# The level equivalence carries the pro-étale derived tensor to the level tensor

The derived realization `D(T_proét, O_E/ℓ^{n+1}) ≌ proEtaleDerivedCategory T (R l E n)` carries
the pro-étale derived tensor product to the level `n` tensor product of the tower calculus. The
identification is the localization of the total tensor comparison of the ordinary realization on
realization representatives (complexes whose realization is K-flat with flat terms).
-/

public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- **The derived realization carries the pro-étale derived tensor to a level tensor.** For a
closed tensor structure `CS` with K-flat total tensor models `TB` on modules over the constant
ring sheaf, the derived realization carries the pro-étale derived tensor product to `CS`. The
identification is normalized on pairs of realization representatives: it is the localization of
the total tensor comparison of the ordinary realization. -/
theorem exists_realizationDerivedTensorIso
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS) :
    ∃ a : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ⋙
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory) ⋙ CS.tensor,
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
              (.up ℤ) (.up ℤ) (.up ℤ))).obj (X, Y)) := by
  obtain ⟨a, ha⟩ := _root_.SheafOfModules.OpenTensorNormalization.tensorDescentNormalized
    _root_.DerivedCategory.Q _root_.DerivedCategory.Q
    ((sfIntrinsicModuleEquivalence T A).functor.mapHomologicalComplex (.up ℤ))
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom
    (realizationRepresentatives T A)
    (CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1} (J := ProEt.topology T)
      (R := proEtaleConstantRing T A))
    (fun _ h ↦ h.1) (realizationRepresentatives_fullyFaithful T A _).some
    _ _ _ CS.tensor (realizationRepresentativesTensorIso T A) TB.comparison
    (realizationTotalTensorIso T A) (fun _ _ ↦ inferInstance) (fun _ _ _ _ ↦ inferInstance)
  exact ⟨a, ha⟩

end AlgebraicGeometry.ProEtale
