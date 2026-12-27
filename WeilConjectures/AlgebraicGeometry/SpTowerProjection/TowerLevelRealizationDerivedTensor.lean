/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationResolving
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.TowerP1TensorCoordinates
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensor
import all WeilConjectures.AlgebraicGeometry.Finite.FiniteIntrinsicDirectTensorComparison
import all WeilConjectures.Algebra.Homology.OpenTensorNormalization.OpenOperationModels
import all WeilConjectures.AlgebraicGeometry.ModuleCupCanonicalHZeroIdentification
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.Logic.Small.Defs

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

local instance wMonoidalRealization :
    (ProEt.topology T).W (A := ModuleCat.{u + 1} (ULift.{u + 1, u} A)) |>.IsMonoidal :=
  inferInstance


/-- A realization representative is K-flat as a complex of pro-étale sheaves of `A`-modules. -/
theorem realizationRepresentatives_kFlat
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives T A P) :
    (HomologicalComplex.quasiIso _ (.up ℤ)).kFlat P :=
  realization_kFlat A T ⟨_, hP.1, hP.2⟩ P (Iso.refl _)

/-- On pairs of realization representatives, the comparison `μ` of the localization from the
derived tensor product of pro-étale sheaves to the localization of the total tensor complex. -/
@[expose] def realizationRepresentativesTensorHom :
    (((realizationRepresentatives T A).ι ⋙ _root_.DerivedCategory.Q).prod
        ((realizationRepresentatives T A).ι ⋙ _root_.DerivedCategory.Q)) ⋙
        Functor.uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ⟶
      ((realizationRepresentatives T A).ι.prod (realizationRepresentatives T A).ι) ⋙
        Functor.uncurry.obj ((MonoidalCategory.curriedTensor
          (Sheaf (ProEt.topology T)
            (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
            (.up ℤ) (.up ℤ) (.up ℤ)) ⋙ _root_.DerivedCategory.Q where
  app XY := Functor.LaxMonoidal.μ _root_.DerivedCategory.Q XY.1.obj XY.2.obj
  naturality XY XY' g := by
    have h := Functor.LaxMonoidal.μ_natural _root_.DerivedCategory.Q g.1.hom g.2.hom
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def] at h
    exact h

instance isIso_realizationRepresentativesTensorHom :
    IsIso (realizationRepresentativesTensorHom T A) := by
  have (XY : _) : IsIso ((realizationRepresentativesTensorHom T A).app XY) := by
    have e : (realizationRepresentativesTensorHom T A).app XY =
        (_root_.DerivedCategory.QObjTensorQObjIsoOfKFlatLeft XY.1.obj XY.2.obj
          (realizationRepresentatives_kFlat T A _ XY.1.property)).hom :=
      (_root_.DerivedCategory.flat_comparison _ _ _).symm
    rw [e]
    exact Iso.isIso_hom _
  exact NatIso.isIso_of_isIso_app _

/-- On pairs of realization representatives, the derived tensor product of pro-étale sheaves is
the localization of the total tensor complex. -/
@[expose] def realizationRepresentativesTensorIso :
    ((realizationRepresentatives T A).ι.prod (realizationRepresentatives T A).ι) ⋙
        Functor.uncurry.obj ((MonoidalCategory.curriedTensor
          (Sheaf (ProEt.topology T)
            (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
            (.up ℤ) (.up ℤ) (.up ℤ)) ⋙ _root_.DerivedCategory.Q ≅
      (((realizationRepresentatives T A).ι ⋙ _root_.DerivedCategory.Q).prod
        ((realizationRepresentatives T A).ι ⋙ _root_.DerivedCategory.Q)) ⋙
        Functor.uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) :=
  (asIso (realizationRepresentativesTensorHom T A)).symm

/-- The ordinary realization tensor comparison `F(M ⊗ N) ≅ F M ⊗ F N`, normalized on pure
tensors (`AlgebraicGeometry.ProEtale.realizationTensorIso_pure`). -/
@[expose] def realizationTensorIso :
    MonoidalCategory.tensor _ ⋙ finiteCoefficientIntrinsicRealization T A ≅
      (finiteCoefficientIntrinsicRealization T A).prod
        (finiteCoefficientIntrinsicRealization T A) ⋙
        @MonoidalCategory.tensor _ _ (SheafOfModules.monoidalCategory (proEtaleConstantRing T A)) :=
  Classical.choose (exists_finiteCoefficientIntrinsicRealization_tensorIso_pure T A)

/-- The realization tensor comparison sends the realization of a pure tensor `x ⊗ y` to the pure
tensor of the realizations of `x` and `y`. -/
theorem realizationTensorIso_pure
    (M N : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (U : T.ProEtᵒᵖ) (x : M.obj.obj U) (y : N.obj.obj U) :
    ((realizationTensorIso T A).hom.app (M, N)).val.app U
        (sfIntrinsicRealizationUnit T A (MonoidalCategory.tensorObj M N) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y))) =
      WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1}
        (ProEt.topology T) (proEtaleConstantRing T A)
        ((finiteCoefficientIntrinsicRealization T A).obj M)
        ((finiteCoefficientIntrinsicRealization T A).obj N) U
        (sfIntrinsicRealizationUnit T A M U x) (sfIntrinsicRealizationUnit T A N U y) :=
  Classical.choose_spec (exists_finiteCoefficientIntrinsicRealization_tensorIso_pure T A)
    M N U x y

/-- The ordinary realization tensor comparison `F(M ⊗ N) ≅ F M ⊗ F N`, as a family. -/
@[expose] def realizationTensorComponent :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    ∀ M N : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)),
      (finiteCoefficientIntrinsicRealization T A).obj (MonoidalCategory.tensorObj M N) ≅
        MonoidalCategory.tensorObj ((finiteCoefficientIntrinsicRealization T A).obj M)
          ((finiteCoefficientIntrinsicRealization T A).obj N) :=
  fun M N ↦ (realizationTensorIso T A).app (M, N)

/-- The total tensor comparison of the realization on complexes. -/
def realizationTotalTensorIso :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).prod
        ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ))) ⋙
        Functor.uncurry.obj ((MonoidalCategory.curriedTensor
          (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology T)
            (proEtaleConstantRing T A))).map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ)) ≅
      Functor.uncurry.obj ((MonoidalCategory.curriedTensor
          (Sheaf (ProEt.topology T)
            (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
            (.up ℤ) (.up ℤ) (.up ℤ)) ⋙
        (finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ) := by
  letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  let F := finiteCoefficientIntrinsicRealization T A
  let : F.IsEquivalence := (finiteCoefficientIntrinsicRealization_exact T A).1
  let : F.Additive := (finiteCoefficientIntrinsicRealization_exact T A).2.1
  let e := realizationTensorIso T A
  exact _root_.SheafOfModules.OpenTensorNormalization.exactTensorTotalIso F
    (realizationTensorComponent T A)
    (fun f g ↦ e.hom.naturality (Prod.mkHom f g)) F.inv F.asEquivalence.toAdjunction

/-- The total tensor comparison of the realization is the signed total of the inverse ordinary
comparisons `realizationTensorComponent`. -/
theorem realizationTotalTensorIso_hom_app
    (P Q : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    (realizationTotalTensorIso T A).hom.app (P, Q) =
      tensorPullbackTotal (finiteCoefficientIntrinsicRealization T A)
        (realizationTensorComponent T A)
        (fun f g ↦ (realizationTensorIso T A).hom.naturality (Prod.mkHom f g)) P Q := by
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  let F := finiteCoefficientIntrinsicRealization T A
  let : F.IsEquivalence := (finiteCoefficientIntrinsicRealization_exact T A).1
  let : F.Additive := (finiteCoefficientIntrinsicRealization_exact T A).2.1
  exact _root_.SheafOfModules.OpenTensorNormalization.exactTensorTotalIso_hom_app F
    (realizationTensorComponent T A)
    (fun f g ↦ (realizationTensorIso T A).hom.naturality (Prod.mkHom f g)) F.inv
    F.asEquivalence.toAdjunction P Q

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
