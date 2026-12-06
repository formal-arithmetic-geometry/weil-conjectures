/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.RationalP1StrengthProjectionAction
public import WeilConjectures.AlgebraicGeometry.ProEtale.Tate.ProEtaleTateTwists
import WeilConjectures.AlgebraicGeometry.EtaleEvenShiftCanonicalSelfSymmetry
import WeilConjectures.CategoryTheory.InternalSectionModuleFlat
import WeilConjectures.CategoryTheory.InternalSectionTensorComparison
import WeilConjectures.CategoryTheory.InternalAbelianSheafModuleEquivalence
import WeilConjectures.SmoothPurity.Coefficient.CoefficientTwistsDetailed
import WeilConjectures.CategoryTheory.ModuleObjects.Symmetric
import WeilConjectures.CategoryTheory.ModuleObjects.GrothendieckAbelian
import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Mod
import all WeilConjectures.AlgebraicGeometry.RationalP1.RationalP1ShiftedTateSelfBraiding

/-! # The self-symmetry of the even shifted integral Tate line

The Koszul braiding of the shifted integral Tate line `𝒪_E(1)[2]` with itself is the identity.

## Implementation details

The argument is that of `shifted_tate_self_braiding` for the rational coefficients: the integral
root line is locally free of rank one, hence flat with trivial self-braiding.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing.IntegralRestriction
open DiagonalCoefficients RationalP1

attribute [local irreducible] twist projectionMap tensorShiftIso
attribute [local irreducible] moduleObjectDerivedPullback moduleObjectDerivedPushforward

open Opposite

attribute [local implicit_reducible]
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.symmetricCategory_sheaf_of_essentiallySmall
  ProEtale.sheafMonoidalCategory ProEtale.sheafBraidedCategory ProEtale.sheafSymmetricCategory
  CategoryTheory.Mod.monoidalCategory CategoryTheory.Monoidal.induced
  Sheaf.monoidalCategory Sheaf.symmetricCategory Sheaf.braidedCategory

attribute [local instance 20000] Sheaf.monoidalCategory
  Sheaf.symmetricCategory Sheaf.braidedCategory
attribute [local instance 2000] SheafOfModules.cochainModulesMonoidal

private local instance internal_comm
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : Scheme.{u}) :
    @IsCommMonObj _ _ _ (inferInstance : SymmetricCategory
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})).toBraidedCategory
      (condensedRingObj Λ X) _ := by
  exact isCommMonObj_condensedRingObj Λ X

private local instance internal_braided
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : Scheme.{u}) :
    BraidedCategory (Modules Λ X) := by
  exact (Mod.braidedCategory
    (C := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (R := condensedRingObj Λ X))

private local instance internal_closed
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : Scheme.{u}) :
    MonoidalClosed (Modules Λ X) := by
  exact (Mod.monoidalClosed
    (C := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (R := condensedRingObj Λ X))

private local instance internal_resolution
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (X : Scheme.{u}) :
    Abelian.HasFunctorialFlatResolution (Modules Λ X) := by
  exact (Mod.hasFunctorialFlatResolution
    (C := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (R := condensedRingObj Λ X))

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)

private theorem integral_line_flat_and_braiding
    (X : Scheme.{u}) [∀ x : X, Invertible (ℓ : X.residueField x)] :
    ObjectProperty.flat (spIntegralTwist X ℓ E) ∧
      (β_ (spIntegralTwist X ℓ E) (spIntegralTwist X ℓ E)).hom = 𝟙 _ := by
  classical
  let R := condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X
  let : MonObj R :=
    inferInstanceAs (MonObj (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X))
  let : IsCommMonObj R :=
    isCommMonObj_condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X
  let E' := InternalAbelianSheafModule.sectionModuleEquivalence (Scheme.ProEt.topology X) R
  let M := E'.functor.obj (spIntegralTwist X ℓ E)
  have hM : M.IsFiniteLocallyFreeOfRank 1 := by
    dsimp only [M, E', R]
    convert! (transparency := .all) (spTwists_locallyFree X ℓ E).1 using 1
  let := hM
  constructor
  · apply (InternalAbelianSheafModule.flat_iff_sectionModule
      (Scheme.ProEt.topology X) R (spIntegralTwist X ℓ E)).2
    change SheafOfModules.IsFlatOnSite M
    simpa only [SheafOfModules.IsFlatOnSite, exactFunctor_iff,
      WeilConjectures.coefficientTwistLine,
      WeilConjectures.coefficientTwistPower,
      SheafOfModules.scalarTensorPower] using
      (WeilConjectures.coefficientTwistLine_exact X M 1).2
  · obtain ⟨_, e, _, _, _, _, _, _, _, hb, _⟩ :=
      InternalAbelianSheafModule.internal_section_tensor_comparison
        (Scheme.ProEt.topology X) R
    apply E'.functor.map_injective
    apply (cancel_mono (e (spIntegralTwist X ℓ E) (spIntegralTwist X ℓ E)).hom).1
    have hb' : E'.functor.map (β_ (spIntegralTwist X ℓ E) (spIntegralTwist X ℓ E)).hom ≫
        (e (spIntegralTwist X ℓ E) (spIntegralTwist X ℓ E)).hom =
        (e (spIntegralTwist X ℓ E) (spIntegralTwist X ℓ E)).hom ≫ (β_ M M).hom := by
      convert! (transparency := .all)
        (hb (spIntegralTwist X ℓ E) (spIntegralTwist X ℓ E)).symm using 1
    refine hb'.trans ?_
    rw [section_line_self_braiding X _ M]
    exact (Category.comp_id _).trans
      ((congrArg (fun k ↦ k ≫ (e (spIntegralTwist X ℓ E) (spIntegralTwist X ℓ E)).hom)
        (E'.functor.map_id (spIntegralTwist X ℓ E ⊗ spIntegralTwist X ℓ E))).trans
          (Category.id_comp _)).symm

/-- The native Koszul braiding of the integral Tate line `𝒪_E(1)` shifted by two with itself is
the identity wherever `ℓ` is invertible. -/
theorem integral_shifted_tate_self_braiding
    (X : Scheme.{u}) [∀ x : X, Invertible (ℓ : X.residueField x)] :
    (tensorBraiding (Profinite.padicIntegersRingObj ℓ E.val) X
      (((DerivedCategory.singleFunctor (Modules (Profinite.padicIntegersRingObj ℓ E.val) X)
        0).obj (spIntegralTwist X ℓ E)) ⟦(2 : ℤ)⟧)
      (((DerivedCategory.singleFunctor (Modules (Profinite.padicIntegersRingObj ℓ E.val) X)
        0).obj (spIntegralTwist X ℓ E)) ⟦(2 : ℤ)⟧)).hom = 𝟙 _ := by
  obtain ⟨hf, hb⟩ := integral_line_flat_and_braiding ℓ E X
  unfold tensorBraiding internalMonoidal internalTensorBundle nativeTensorBundle
  exact Etale.CoordinateTrace.evenShiftCanonicalSelfSymmetry (spIntegralTwist X ℓ E) hf hb 1

end AlgebraicGeometry.ProEtale.CondensedRing.IntegralRestriction
