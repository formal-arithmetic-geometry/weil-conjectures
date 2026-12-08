/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso
import WeilConjectures.Tactic.RflByKernel
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.CategoryTheory.NatIso.HomApp

/-!
# The kernel map of a correspondence as a transpose

Let `f : Y ⟶ T` be a proper morphism, `Λ` a finite ring, `A, B ∈ D(T_ét, Λ)` and
`v : Lf^* A ⟶ Rf^! B`. The integral `Λ_T ⟶ RHom(A, B)` of the transpose
`Λ_Y ⟶ RHom(Lf^* A, Rf^! B) ≅ Rf^! RHom(A, B)` of `v` is, after uncurrying, the *trace* of `v`,
`A ⟶ Rf_* Lf^* A ≅ Rf_! Lf^* A ⟶ Rf_! Rf^! B ⟶ B`
(`AlgebraicGeometry.Etale.whiskerLeft_sectionIntegral_comp_counit`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

-- As in `WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso`.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

/-- The counit of a composite adjunction transported along an isomorphism of left adjoints. -/
private lemma rightAdjointUniq_comp_counit_aux' {C D : Type*} [Category C] [Category D]
    {S : D ⥤ C} {R : C ⥤ D} (adjS : S ⊣ R) {TM TM' : C ⥤ C} {HM : C ⥤ C} (adjM : TM ⊣ HM)
    {TLM TLM' HLM : D ⥤ D} (adjLM : TLM ⊣ HLM) (b1 : TM ≅ TM') (P : S ⋙ TM' ≅ TLM' ⋙ S)
    (b2 : TLM ≅ TLM') (N : C) :
    TM.map (S.map ((Adjunction.rightAdjointUniq ((adjLM.comp adjS).ofNatIsoLeft
        (Functor.isoWhiskerLeft S b1 ≪≫ P ≪≫ Functor.isoWhiskerRight b2.symm S).symm)
        (adjS.comp adjM)).hom.app N)) ≫ TM.map (adjS.counit.app _) ≫ adjM.counit.app N =
      b1.hom.app _ ≫ P.hom.app _ ≫ S.map (b2.inv.app _) ≫ S.map (adjLM.counit.app _) ≫
        adjS.counit.app N := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit ((adjLM.comp adjS).ofNatIsoLeft
    (Functor.isoWhiskerLeft S b1 ≪≫ P ≪≫ Functor.isoWhiskerRight b2.symm S).symm)
    (adjS.comp adjM) N
  simpa [Adjunction.comp_counit_app, Adjunction.ofNatIsoLeft] using h

section

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Y T : Scheme.{u}} (f : Y ⟶ T)

set_option hygiene false in
/-- `Rf_!`. -/
local notation "𝔖" => R(f)_![ModuleCat.{u + 1} Λ]
set_option hygiene false in
/-- `Rf^!`. -/
local notation "𝔑" => R(f)^![Λ]
set_option hygiene false in
/-- `Rf_! ⊣ Rf^!`. -/
local notation "𝔞" => rightDerivedUpperShriekAdjunction Λ f
set_option hygiene false in
/-- `Rf_! ≅ Rf_*`. -/
local notation "𝔠" => rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f
set_option hygiene false in
/-- `Lf^* ⊣ Rf_*`. -/
local notation "𝔭" => derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f
set_option hygiene false in
/-- `Rf_*`. -/
local notation "𝔔" => R((f)_*[ModuleCat.{u + 1} Λ])
set_option hygiene false in
/-- `Lf^*`. -/
local notation "𝔏" => L((f)^*[ModuleCat.{u + 1} Λ])
set_option hygiene false in
/-- The symmetry of `⊗ᴸ` on `T`. -/
local notation "βT" => derivedTensorBraiding (ModuleCat.{u + 1} Λ) T
set_option hygiene false in
/-- The symmetry of `⊗ᴸ` on `Y`. -/
local notation "βY" => derivedTensorBraiding (ModuleCat.{u + 1} Λ) Y

/-- The transpose of the inverse of `Rf^! RHom(M, N) ≅ RHom(Lf^* M, Rf^! N)`, through the
projection formula of `Rf_!`. -/
lemma derivedTensor_map_map_derivedHomIso_inv_comp_counit [HasCompactification f]
    (M N : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).obj M).map ((𝔖).map
        (rightDerivedUpperShriekDerivedHomIso Λ f M N).inv ≫
        (𝔞).counit.app ((RHom(T)[ModuleCat.{u + 1} Λ].obj (op M)).obj N)) ≫
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) M).counit.app N =
    ((βT).hom.app M).app ((𝔖).obj
          ((RHom(Y)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))) ≫
        ((projectionMap (ModuleCat.{u + 1} Λ) f).app
          ((RHom(Y)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))).app M ≫
        (𝔖).map (((βY).inv.app ((𝔏).obj M)).app
          ((RHom(Y)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))) ≫
      (𝔖).map ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏).obj M)).counit.app
          ((𝔑).obj N)) ≫
      (𝔞).counit.app N := by
  rw [rightDerivedUpperShriekDerivedHomIso, Iso.app_inv, Adjunction.rightAdjointUniq_inv_app,
    Functor.map_comp, Category.assoc]
  refine (rightAdjointUniq_comp_counit_aux' (𝔞) (derivedTensorHomAdjunction _ M)
    (derivedTensorHomAdjunction _ ((𝔏).obj M)) _ _ _ N).trans ?_
  rfl_by_kernel

omit [Finite Λ] in
/-- The projection map of `Rf_!`, read through `Rf_! ≅ Rf_*`, is the projection map of
`Rf_*` (`AlgebraicGeometry.Etale.projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar`
for a given compactifiability instance). -/
lemma projectionMap_comp_lowerShriekIso_hom_app [HasCompactification f] [IsProper f]
    (X : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((projectionMap (ModuleCat.{u + 1} Λ) f).app X).app M ≫
        (𝔠).hom.app (((-⊗ᴸ-(Y)[ModuleCat.{u + 1} Λ]).obj X).obj ((𝔏).obj M)) =
      ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map ((𝔠).hom.app X)).app M ≫
        ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) f).app X).app M := by
  have h := projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
    (ModuleCat.{u + 1} Λ) f X M
  simp only [Iso.hom_app_eq_homApp] at h ⊢
  exact_mod_proofs h

end

end AlgebraicGeometry.Etale
