/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationResolving
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.TowerP1TensorCoordinates
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensorComparison
import all WeilConjectures.AlgebraicGeometry.Finite.FiniteIntrinsicDirectTensorComparison
import all WeilConjectures.AlgebraicGeometry.ModuleCupCanonicalHZeroIdentification

/-!
# The derived tensor product on realization representatives

On pairs of realization representatives (complexes whose realization is K-flat with flat terms),
the derived tensor product of pro-étale sheaves is the localization of the total tensor complex
(`AlgebraicGeometry.ProEtale.realizationRepresentativesTensorIso`).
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

end AlgebraicGeometry.ProEtale
