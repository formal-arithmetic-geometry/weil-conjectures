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
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

section Abstract

/-- The abstract form of the main theorem: a morphism `Dinv ≫ θHm` transposed through `μ L` and
`L.map ev`, computed by factoring it through `uH` and chaining the given squares. -/
private lemma assembly_aux {C E : Type*} [Category C] [MonoidalCategory C] [Category E]
    [MonoidalCategory E] (L : C ⥤ E) [L.LaxMonoidal] {M N Hm SH SY SRN : C} {H RHm RN : E}
    (Dinv : H ⟶ RHm) (θHm : RHm ⟶ L.obj Hm) (uH : H ⟶ L.obj SH) (SDε : SH ⟶ Hm)
    (ev : M ⊗ Hm ⟶ N) (eH : M ⊗ SH ⟶ SY) (Sev : SY ⟶ SRN) (εN : SRN ⟶ N)
    (ev' : L.obj M ⊗ H ⟶ RN) (θN : RN ⟶ L.obj N) (uY : L.obj M ⊗ H ⟶ L.obj SY)
    (uRN : RN ⟶ L.obj SRN)
    (h1 : Dinv ≫ θHm = uH ≫ L.map SDε) (h2 : M ◁ SDε ≫ ev = eH ≫ Sev ≫ εN)
    (h5 : L.obj M ◁ uH ≫ μ L M SH ≫ L.map eH = uY) (h6 : uY ≫ L.map Sev = ev' ≫ uRN)
    (h7 : uRN ≫ L.map εN = θN) :
    L.obj M ◁ (Dinv ≫ θHm) ≫ μ L M Hm ≫ L.map ev = ev' ≫ θN := by
  rw [h1, MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
    ← L.map_comp, h2, L.map_comp, L.map_comp, reassoc_of% h5, reassoc_of% h6, h7]

/-- The abstract form of the exchange step: `uX` whiskered and followed by `μ L` and the image of
`β1 ≫ π ≫ Sβ2` is `uY`, checked after composing with the isomorphism `L.map cY ≫ εY`. -/
private lemma exchange_aux {C E : Type*} [Category C] [MonoidalCategory C] [Category E]
    [MonoidalCategory E] [BraidedCategory E] (L : C ⥤ E) [L.LaxMonoidal]
    {M SX RX SY RY SXM RXM : C} {X : E}
    (uX : X ⟶ L.obj SX) (uY : L.obj M ⊗ X ⟶ L.obj SY) (cX : SX ⟶ RX) (cY : SY ⟶ RY)
    (εX : L.obj RX ⟶ X) (εY : L.obj RY ⟶ L.obj M ⊗ X) (εXM : L.obj RXM ⟶ X ⊗ L.obj M)
    [IsIso cY] [IsIso εY]
    (hvX : uX ≫ L.map cX ≫ εX = 𝟙 _) (hvY : uY ≫ L.map cY ≫ εY = 𝟙 _)
    (β1 : M ⊗ SX ⟶ SX ⊗ M) (π : SX ⊗ M ⟶ SXM) (Sβ2 : SXM ⟶ SY) (cXM : SXM ⟶ RXM)
    (mp : RX ⊗ M ⟶ RXM) (hπ : π ≫ cXM = cX ▷ M ≫ mp) (Rβ2 : RXM ⟶ RY)
    (hc : Sβ2 ≫ cY = cXM ≫ Rβ2) (β1' : M ⊗ RX ⟶ RX ⊗ M) (hβ1 : β1 ≫ cX ▷ M = M ◁ cX ≫ β1')
    (hmp : μ L RX M ≫ L.map mp ≫ εXM = εX ▷ L.obj M)
    (hε : L.map Rβ2 ≫ εY = εXM ≫ (β_ X (L.obj M)).hom)
    (hbr : μ L M RX ≫ L.map β1' = (β_ (L.obj RX) (L.obj M)).inv ≫ μ L RX M) :
    L.obj M ◁ uX ≫ μ L M SX ≫ L.map (β1 ≫ π ≫ Sβ2) = uY := by
  rw [← cancel_mono (L.map cY ≫ εY), hvY]
  have e1 : L.map (β1 ≫ π ≫ Sβ2) ≫ L.map cY = L.map (M ◁ cX) ≫ L.map β1' ≫ L.map mp ≫
      L.map Rβ2 := by
    simp only [← L.map_comp, Category.assoc, hc, reassoc_of% hπ, reassoc_of% hβ1]
  simp only [Category.assoc]
  rw [reassoc_of% e1, hε, ← μ_natural_right_assoc, reassoc_of% hbr, reassoc_of% hmp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_inv_naturality_right_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, hvX]
  simp

end Abstract

/-- The counit of a composite adjunction transported along an isomorphism of left adjoints. -/
private lemma rightAdjointUniq_comp_counit_aux {C D : Type*} [Category C] [Category D]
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

section AdjIso

variable {C D E : Type*} [Category C] [Category D] [Category E] {S : D ⥤ C} {R : C ⥤ D}
  (adj : S ⊣ R) {L : C ⥤ D} (θ : R ⟶ L)

private lemma unit_comp_app_comp_map_counit_aux (N : C) :
    (adj.unit.app (R.obj N) ≫ θ.app (S.obj (R.obj N))) ≫ L.map (adj.counit.app N) = θ.app N := by
  rw [Category.assoc, ← θ.naturality, Adjunction.right_triangle_components_assoc]
  rfl

private lemma comp_app_eq_unit_comp_aux {H : D} {N : C} (f : H ⟶ R.obj N) :
    f ≫ θ.app N = (adj.unit.app H ≫ θ.app (S.obj H)) ≫ L.map (S.map f ≫ adj.counit.app N) := by
  rw [Category.assoc, ← θ.naturality, ← Category.assoc]
  congr 1
  simp

private lemma unit_comp_app_naturality_aux {Y Y' : D} (g : Y ⟶ Y') :
    (adj.unit.app Y ≫ θ.app (S.obj Y)) ≫ L.map (S.map g) =
      g ≫ adj.unit.app Y' ≫ θ.app (S.obj Y') := by
  rw [Category.assoc, ← θ.naturality, ← Category.assoc]
  erw [adj.unit_naturality]
  rw [Category.assoc]

end AdjIso

section Iso

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {S P : Scheme.{u}} (g : S ⟶ P)
  [HasCompactification g] [IsProper g] (θ : R(g)^![Λ] ≅ L((g)^*[ModuleCat.{u + 1} Λ]))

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

omit [Finite Λ] [HasCompactification g] [IsProper g] in
/-- The projection map of `Lg^* ⊣ Rg_*` followed by the counit. -/
private lemma iso_μ_monoidalProjection_counit
    (X : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    μ (𝔏) ((𝔔).obj X) M ≫ (𝔏).map ((𝔭).monoidalProjection X M) ≫
      (𝔭).counit.app (X ⊗ (𝔏).obj M) = (𝔭).counit.app X ▷ (𝔏).obj M := by
  rw [Adjunction.map_monoidalProjection_counit, Functor.Monoidal.μ_δ_assoc]

omit [Finite Λ] [HasCompactification g] [IsProper g] in
/-- `Lg^*` carries the symmetry of `⊗ᴸ` to the inverse braiding. -/
private lemma iso_μ_map_braiding_hom
    (M Z : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    μ (𝔏) M Z ≫ (𝔏).map (((βP).hom.app M).app Z) =
      (β_ ((𝔏).obj Z) ((𝔏).obj M)).inv ≫ μ (𝔏) Z M := by
  have e' : ((βP).hom.app M).app Z = (β_ Z M).inv := by
    have h1 := Iso.hom_inv_id_app ((βP).app M) Z
    rw [Iso.app_hom, Iso.app_inv, derivedTensorBraiding_inv_app_app] at h1
    exact (Iso.comp_hom_eq_id _).1 h1
  rw [e', Iso.eq_inv_comp, ← reassoc_of% (leftDerivedUpperStar_μ_map_braiding_hom _ _ Z M),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

omit [Finite Λ] [HasCompactification g] [IsProper g] in
/-- The counit of `Lg^* ⊣ Rg_*` and the symmetry of `⊗ᴸ`. -/
private lemma iso_map_braiding_counit
    (A B : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔏).map ((𝔔).map (((βS).inv.app A).app B)) ≫ (𝔭).counit.app (A ⊗ B) =
      (𝔭).counit.app (B ⊗ A) ≫ (β_ B A).hom := by
  rw [derivedTensorBraiding_inv_app_app]
  exact (𝔭).counit.naturality _

omit [Finite Λ] in
/-- Naturality of the symmetry of `⊗ᴸ` in the second variable. -/
private lemma iso_braiding_naturality
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {Z Z' : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : Z ⟶ Z') :
    ((βP).hom.app M).app Z ≫ f ▷ M = M ◁ f ≫ ((βP).hom.app M).app Z' :=
  (((βP).hom.app M).naturality f).symm

omit [Finite Λ] in
/-- The derived tensor product acts on morphisms of its second variable by whiskering. -/
private lemma iso_whiskerLeft_eq
    (X : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {Y Y' : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : Y ⟶ Y') :
    ((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).obj X).map f = X ◁ f := rfl

omit [Finite Λ] in
/-- The projection map of `Rg_!`, read through `Rg_! ≅ Rg_*`, is the projection map of
`Lg^* ⊣ Rg_*`: this is
`AlgebraicGeometry.Etale.projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar_eq_`
`monoidalProjection`, spelled with the instances of this file. -/
private lemma projectionMap_comp_lowerShriekIso_of_isProper
    (X : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((projectionMap (ModuleCat.{u + 1} Λ) g).app X).app M ≫ (𝔠).hom.app (X ⊗ (𝔏).obj M) =
      (𝔠).hom.app X ▷ M ≫ (𝔭).monoidalProjection X M := by
  have h :=
    projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar_eq_monoidalProjection Λ g X M
  simp only [Iso.hom_app_eq_homApp] at h ⊢
  exact_mod_proofs h

omit [IsProper g] in
/-- The transpose of the inverse of `Rg^! RHom(M, N) ≅ RHom(Lg^* M, Rg^! N)`. -/
private lemma iso_derivedHomIso_inv_transpose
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
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← iso_whiskerLeft_eq,
    ← iso_whiskerLeft_eq]
  refine (rightAdjointUniq_comp_counit_aux (𝔞) (derivedTensorHomAdjunction _ M)
    (derivedTensorHomAdjunction _ ((𝔏).obj M)) _ _ _ N).trans ?_
  simp only [Iso.app_hom, Iso.app_inv, NatIso.ofComponents_hom_app, asIso_hom, Category.assoc]

/-- The exchange of the transported unit of `Rg_! ⊣ Lg^*` with the projection map. -/
private lemma iso_exchange [IsIso g]
    (hθ : ∀ X : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)),
      (𝔞).unit.app X ≫ (𝔑).map ((𝔠).hom.app X) ≫ θ.hom.app ((𝔔).obj X) ≫
        (𝔭).counit.app X = 𝟙 X)
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (X : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔏).obj M ◁ ((𝔞).unit.app X ≫ θ.hom.app ((𝔖).obj X)) ≫ μ (𝔏) M ((𝔖).obj X) ≫
      (𝔏).map (((βP).hom.app M).app ((𝔖).obj X) ≫
        ((projectionMap (ModuleCat.{u + 1} Λ) g).app X).app M ≫
        (𝔖).map (((βS).inv.app ((𝔏).obj M)).app X)) =
    (𝔞).unit.app ((𝔏).obj M ⊗ X) ≫ θ.hom.app ((𝔖).obj ((𝔏).obj M ⊗ X)) := by
  have hu (Y : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
      ((𝔞).unit.app Y ≫ θ.hom.app ((𝔖).obj Y)) ≫ (𝔏).map ((𝔠).hom.app Y) ≫
        (𝔭).counit.app Y = 𝟙 Y := by
    have h := hθ Y
    rw [θ.hom.naturality_assoc] at h
    rw [Category.assoc]
    exact h
  refine exchange_aux (𝔏) _ _ ((𝔠).hom.app X) ((𝔠).hom.app ((𝔏).obj M ⊗ X))
    ((𝔭).counit.app X) ((𝔭).counit.app _) ((𝔭).counit.app (X ⊗ (𝔏).obj M))
    ?_ ?_ _ _ _ ((𝔠).hom.app (X ⊗ (𝔏).obj M)) ((𝔭).monoidalProjection X M)
    ?_ ((𝔔).map (((βS).inv.app ((𝔏).obj M)).app X))
    ?_ (((βP).hom.app M).app ((𝔔).obj X)) ?_ ?_ ?_ ?_
  · exact hu X
  · exact hu _
  · exact projectionMap_comp_lowerShriekIso_of_isProper g X M
  · exact (𝔠).hom.naturality (X := X ⊗ (𝔏).obj M) (Y := (𝔏).obj M ⊗ X)
      (((βS).inv.app ((𝔏).obj M)).app X)
  · exact iso_braiding_naturality (Λ := Λ) M _
  · exact iso_μ_monoidalProjection_counit g X M
  · exact iso_map_braiding_counit g _ _
  · exact iso_μ_map_braiding_hom g M _

/-- For a proper `g` and an isomorphism `θ : Rg^! ≅ Lg^*` compatible with the units and counits
of `Rg_! ⊣ Rg^!` and `Lg^* ⊣ Rg_*` through `Rg_! ≅ Rg_*` (as for an isomorphism of schemes,
`AlgebraicGeometry.Etale.unit_app_comp_rightDerivedUpperShriekIsoOfIso_hom_app_comp_counit_app`),
the inverse of `Rg^! RHom(M, N) ≅ RHom(Lg^* M, Rg^! N)` followed by `θ` is transposed, through
the monoidal structure of `Lg^*`, to the evaluation. -/
theorem rightDerivedUpperShriekDerivedHomIso_inv_comp_counit_of_isProper [IsIso g]
    (hθ : ∀ X : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)),
      (𝔞).unit.app X ≫ (𝔑).map ((𝔠).hom.app X) ≫ θ.hom.app ((𝔔).obj X) ≫
        (𝔭).counit.app X = 𝟙 X)
    (M N : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔏).obj M ◁ ((rightDerivedUpperShriekDerivedHomIso Λ g M N).inv ≫
        θ.hom.app ((RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N)) ≫
      μ (𝔏) M ((RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N) ≫
      (𝔏).map ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) M).counit.app N :
        M ⊗ (RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N ⟶ N) =
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏).obj M)).counit.app ((𝔑).obj N) :
      (𝔏).obj M ⊗ (RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N) ⟶ _) ≫
      θ.hom.app N := by
  refine assembly_aux (𝔏) _ _
    ((𝔞).unit.app ((RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N)) ≫
      θ.hom.app ((𝔖).obj
        ((RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))))
    ((𝔖).map (rightDerivedUpperShriekDerivedHomIso Λ g M N).inv ≫
        (𝔞).counit.app ((RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N)) _
    (((βP).hom.app M).app ((𝔖).obj
          ((RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))) ≫
        ((projectionMap (ModuleCat.{u + 1} Λ) g).app
          ((RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))).app M ≫
        (𝔖).map (((βS).inv.app ((𝔏).obj M)).app
          ((RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))))
    ((𝔖).map ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏).obj M)).counit.app
          ((𝔑).obj N)))
    ((𝔞).counit.app N) _ _
    ((𝔞).unit.app ((𝔏).obj M ⊗
        (RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N)) ≫
      θ.hom.app ((𝔖).obj ((𝔏).obj M ⊗
        (RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))))
    ((𝔞).unit.app ((𝔑).obj N) ≫ θ.hom.app ((𝔖).obj ((𝔑).obj N))) ?_ ?_ ?_ ?_ ?_
  · exact comp_app_eq_unit_comp_aux (S := 𝔖) (R := 𝔑) (L := 𝔏) (𝔞) θ.hom
      (H := (RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))
      (N := (RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N)
      (rightDerivedUpperShriekDerivedHomIso Λ g M N).inv
  · exact iso_derivedHomIso_inv_transpose g M N
  · exact iso_exchange g θ hθ M _
  · exact unit_comp_app_naturality_aux (S := 𝔖) (R := 𝔑) (L := 𝔏) (𝔞) θ.hom
      (Y := (𝔏).obj M ⊗ (RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))
      (Y' := (𝔑).obj N)
      ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏).obj M)).counit.app ((𝔑).obj N))
  · exact unit_comp_app_comp_map_counit_aux (𝔞) θ.hom _

end Iso

end AlgebraicGeometry.Etale
