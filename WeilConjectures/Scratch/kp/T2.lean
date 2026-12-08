/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.BoundaryDuality
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.TraceCounitLowerShriek
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIsoOfIsoUnit
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Braided
import WeilConjectures.CategoryTheory.NatIso.HomApp
import WeilConjectures.Tactic.ExactModProofs

/-!
# The exchange of `Re^!` with internal homs along an isomorphism

For an isomorphism of schemes `e : S ≅ P`, the isomorphism
`Re^! RHom(M, N) ≅ RHom(Le^* M, Re^! N)`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso`) is, through `Re^! ≅ Le^*`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekIsoOfIso`), the closed structure of the monoidal
functor `Le^*`: its inverse, followed by `Re^! ≅ Le^*`, is transposed by the monoidal structure of
`Le^*` and the evaluation to the evaluation
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso_inv_comp_counit_of_isProper`,
stated for any `Re^! ≅ Le^*` compatible with the units and counits).

## Implementation details

The computation is done in two abstract lemmas over plain morphisms of monoidal categories, fed
with the concrete facts: the transpose of the inverse of the exchange isomorphism, the
compatibility of `Re^! ≅ Le^*` with the units and counits, the braiding of `Le^*`, and the
projection formula of `Re_!` read through `Re_! ≅ Re_*`
(`AlgebraicGeometry.Etale.projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar_eq_`
`monoidalProjection`).

That lemma finds the braiding of `ModuleCat Λ` through its symmetric structure and writes `⊗ᴸ` as
a bifunctor. The kernel compares the components of `Rg_! ≅ Rg_*` at the two spellings of the
tensor product by unfolding the isomorphism, which times out; written with
`CategoryTheory.Iso.homApp`, the components are compared argument by argument.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

-- As in `WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassTransportExchange`.
namespace KernelPairingKernelPoint
/-- The counit of a composite adjunction transported along an isomorphism of left adjoints. -/
lemma rightAdjointUniq_comp_counit_aux {C D : Type*} [Category C] [Category D]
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
end KernelPairingKernelPoint
open KernelPairingKernelPoint
section Exchange

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {S P : Scheme.{u}} (g : S ⟶ P)
  [HasCompactification g]

set_option hygiene false in
/-- `Rg_!`. -/
local notation "𝔖" => R(g)_![ModuleCat.{u + 1} Λ]
set_option hygiene false in
/-- `Rg^!`. -/
local notation "𝔑" => R(g)^![Λ]
set_option hygiene false in
/-- `Rg_! ⊣ Rg^!`. -/
local notation "𝔞" => rightDerivedUpperShriekAdjunction Λ g
set_option hygiene false in
/-- `Rg_! ≅ Rg_*`. -/
local notation "𝔠" => rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g
set_option hygiene false in
/-- `Lg^* ⊣ Rg_*`. -/
local notation "𝔭" => derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g
set_option hygiene false in
/-- `Rg_*`. -/
local notation "𝔔" => R((g)_*[ModuleCat.{u + 1} Λ])
set_option hygiene false in
/-- `Lg^*`. -/
local notation "𝔏" => L((g)^*[ModuleCat.{u + 1} Λ])
set_option hygiene false in
/-- The symmetry of `⊗ᴸ` on `P`. -/
local notation "βP" => derivedTensorBraiding (ModuleCat.{u + 1} Λ) P
set_option hygiene false in
/-- The symmetry of `⊗ᴸ` on `S`. -/
local notation "βS" => derivedTensorBraiding (ModuleCat.{u + 1} Λ) S

omit [Finite Λ] in
/-- The derived tensor product acts on morphisms of its second variable by whiskering. -/
private lemma whiskerLeft_eq_derivedTensor_map
    (X : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {Y Y' : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : Y ⟶ Y') :
    ((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).obj X).map f = X ◁ f := rfl

/-- The transpose of the inverse of `Rg^! RHom(M, N) ≅ RHom(Lg^* M, Rg^! N)` (a copy of the
private `iso_derivedHomIso_inv_transpose` of
`WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso`). -/
private lemma whiskerLeft_rightDerivedUpperShriekDerivedHomIso_inv_transpose
    (M N : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    M ◁ ((𝔖).map (rightDerivedUpperShriekDerivedHomIso Λ g M N).inv ≫
        (𝔞).counit.app ((RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N)) ≫
      ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) M).counit.app N :
        M ⊗ (RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N ⟶ N) =
    (((βP).hom.app M).app ((𝔖).obj
          ((RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))) ≫
        ((projectionMap (ModuleCat.{u + 1} Λ) g).app
          ((RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))).app M ≫
        (𝔖).map (((βS).inv.app ((𝔏).obj M)).app
          ((RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N)))) ≫
      (𝔖).map ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏).obj M)).counit.app
          ((𝔑).obj N)) ≫
      (𝔞).counit.app N := by
  rw [rightDerivedUpperShriekDerivedHomIso, Iso.app_inv, Adjunction.rightAdjointUniq_inv_app,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whiskerLeft_eq_derivedTensor_map,
    ← whiskerLeft_eq_derivedTensor_map]
  refine (rightAdjointUniq_comp_counit_aux (𝔞) (derivedTensorHomAdjunction _ M)
    (derivedTensorHomAdjunction _ ((𝔏).obj M)) _ _ _ N).trans ?_
  simp only [Iso.app_hom, Iso.app_inv, NatIso.ofComponents_hom_app, asIso_hom, Category.assoc]

end Exchange
end AlgebraicGeometry.Etale
