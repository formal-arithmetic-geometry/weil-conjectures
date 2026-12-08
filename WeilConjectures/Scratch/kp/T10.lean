/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairing
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPoint
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeProperMate
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoAssoc
public import WeilConjectures.CategoryTheory.Monoidal.KernelAdjunctionUnit
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.CategoryTheory.NatIso.HomApp
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.Tactic.ExactByKernel

/-!
# The kernel point read through the Künneth–Verdier pairing

TODO
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

-- As in `WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso`: some imported
-- files declare private instances which shadow the standard ones.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf


/-! ### Abstract lemmas -/

namespace KernelPairingKernelPoint

/-- The unit of a monoidal adjunction `F ⊣ G` at `M` is
`𝟙 ⊗ M ⟶ G F 𝟙 ⊗ M ⟶ G 𝟙 ⊗ M ⟶ G (𝟙 ⊗ F M) ≅ G F M`, through the projection map. -/
lemma unit_unit_whiskerRight_monoidalProjection {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C}
    (adj : F ⊣ G) (M : C) :
    (adj.unit.app (𝟙_ C) ≫ G.map (η F)) ▷ M ≫ adj.monoidalProjection (𝟙_ D) M ≫
        G.map (λ_ (F.obj M)).hom = (λ_ M).hom ≫ adj.unit.app M := by
  apply (adj.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality, Functor.id_obj, Adjunction.map_monoidalProjection_counit_assoc,
    Functor.Monoidal.map_leftUnitor, Adjunction.left_triangle_components, Category.comp_id]
  rw [← δ_natural_left_assoc, ← comp_whiskerRight_assoc]
  simp

/-- The integral of a section followed by a morphism of the dualizing objects. -/
lemma sectionIntegral_comp_map {C₁ C₂ : Type*} [Category C₁] [Category C₂] {U : C₂ ⥤ C₁}
    {L : C₁ ⥤ C₂} (a : U ⊣ L) {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (b : S ⊣ R) (I : S ≅ L) {e₂ : C₂}
    {e₁ : C₁} (ε : U.obj e₂ ≅ e₁) {ω ω' : C₂} (α : e₁ ⟶ R.obj ω) (t : ω ⟶ ω') :
    Adjunction.sectionIntegral a b I ε (α ≫ R.map t) =
      Adjunction.sectionIntegral a b I ε α ≫ t := by
  simp only [Adjunction.sectionIntegral, Adjunction.homEquiv_counit, Functor.map_comp,
    Category.assoc, Adjunction.counit_naturality]

/-- **The unit through the projection formula**, abstractly: for a monoidal adjunction
`F ⊣ G`, an identification `I : S ≅ G` and maps `proj` read through `I` as the projection maps
of `F ⊣ G`, and maps `b₁`, `b₂` compatible with the unitors (the symmetries), the composite
`M ⊗ 𝟙 ⟶ 𝟙 ⊗ M ⟶ G F 𝟙 ⊗ M ≅ S 𝟙 ⊗ M ⟶ S (𝟙 ⊗ F M) ⟶ S (F M ⊗ 𝟙)` is
`M ⊗ 𝟙 ≅ M ⟶ G F M ≅ S F M ≅ S (F M ⊗ 𝟙)`. -/
lemma unit_whiskerRight_proj_comp_map {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G S : D ⥤ C}
    (adj : F ⊣ G) (I : S ≅ G) (proj : ∀ (X : D) (M : C), S.obj X ⊗ M ⟶ S.obj (X ⊗ F.obj M))
    (hproj : ∀ X M, proj X M ≫ I.hom.app _ = I.hom.app X ▷ M ≫ adj.monoidalProjection X M)
    (e : F.obj (𝟙_ C) ⟶ 𝟙_ D) (he : e = η F) (M : C) (b₁ : M ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ M)
    (hb₁ : b₁ ≫ (λ_ M).hom = (ρ_ M).hom) (b₂ : 𝟙_ D ⊗ F.obj M ⟶ F.obj M ⊗ 𝟙_ D)
    (hb₂ : b₂ ≫ (ρ_ (F.obj M)).hom = (λ_ (F.obj M)).hom) :
    b₁ ≫ (adj.unit.app (𝟙_ C) ≫ G.map e ≫ I.inv.app (𝟙_ D)) ▷ M ≫ proj (𝟙_ D) M ≫ S.map b₂ =
      (ρ_ M).hom ≫ adj.unit.app M ≫ I.inv.app (F.obj M) ≫ S.map (ρ_ (F.obj M)).inv := by
  subst he
  rw [← cancel_mono (S.map (ρ_ (F.obj M)).hom ≫ I.hom.app (F.obj M)), Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← S.map_comp_assoc, ← S.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app, Category.comp_id, ← S.map_comp_assoc, hb₂,
    ← I.hom.naturality, reassoc_of% (hproj (𝟙_ D) M), ← comp_whiskerRight_assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    unit_unit_whiskerRight_monoidalProjection, reassoc_of% hb₁]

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
lemma whiskerLeft_rightDerivedUpperShriekDerivedHomIso_inv_transpose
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

omit [Finite Λ] in
/-- The symmetry of `⊗ᴸ` on `P` at `(M, Z)` is the inverse braiding at `(Z, M)`. -/
lemma derivedTensorBraiding_hom_app_app_eq
    (M Z : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((βP).hom.app M).app Z = (β_ Z M).inv := by
  have h1 := Iso.hom_inv_id_app ((βP).app M) Z
  rw [Iso.app_hom, Iso.app_inv, derivedTensorBraiding_inv_app_app] at h1
  exact (Iso.comp_hom_eq_id _).1 h1

omit [Finite Λ] in
/-- The symmetry of `⊗ᴸ` on `P` at `(M, Λ)`, followed by the left unitor, is the right unitor. -/
lemma derivedTensorBraiding_hom_app_app_unit_comp_leftUnitor
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((βP).hom.app M).app (𝟙_ _) ≫ (λ_ M).hom = (ρ_ M).hom := by
  rw [derivedTensorBraiding_hom_app_app_eq, braiding_inv_tensorUnit_left, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

omit [Finite Λ] in
/-- The inverse symmetry of `⊗ᴸ` on `S` at `(X, Λ)`, followed by the right unitor, is the left
unitor. -/
lemma derivedTensorBraiding_inv_app_app_unit_comp_rightUnitor
    (X : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((βS).inv.app X).app (𝟙_ _) ≫ (ρ_ X).hom = (λ_ X).hom := by
  rw [derivedTensorBraiding_inv_app_app, braiding_rightUnitor]

omit [Finite Λ] [HasCompactification g] in
/-- `Lg^* Λ_P ≅ Λ_S` is the counit `η` of the monoidal functor `Lg^*`. -/
lemma leftDerivedUpperStarUnitIso_hom_eq_η' :
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom = η (𝔏) := by
  rw [← cancel_mono (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).inv, Iso.hom_inv_id,
    leftDerivedUpperStarUnitIso_inv_eq_ε,
    Functor.Monoidal.η_ε]

omit [Finite Λ] in
/-- The projection map of `Rg_!`, read through `Rg_! ≅ Rg_*`, is the projection map of
`Lg^* ⊣ Rg_*` (`projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar_eq_`
`monoidalProjection`, spelled with the instances of this file). -/
lemma projectionMap_comp_isoRightDerivedLowerStar [IsProper g]
    (X : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((projectionMap (ModuleCat.{u + 1} Λ) g).app X).app M ≫ (𝔠).hom.app (X ⊗ (𝔏).obj M) =
      (𝔠).hom.app X ▷ M ≫ (𝔭).monoidalProjection X M := by
  have h :=
    projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar_eq_monoidalProjection Λ g X M
  simp only [Iso.hom_app_eq_homApp] at h ⊢
  exact_mod_proofs h

lemma P1 {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G S : D ⥤ C} (adj : F ⊣ G) (I : S ≅ G) (e : F.obj (𝟙_ C) ⟶ 𝟙_ D) :
    adj.unit.app (𝟙_ C) ≫ G.map e ≫ I.inv.app (𝟙_ D) =
      adj.unit.app (𝟙_ C) ≫ G.map e ≫ I.inv.app (𝟙_ D) := rfl
lemma P2 {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G S : D ⥤ C} (adj : F ⊣ G) (I : S ≅ G) (M : C) :
    (ρ_ M).hom ≫ adj.unit.app M ≫ I.inv.app (F.obj M) ≫ S.map (ρ_ (F.obj M)).inv =
      (ρ_ M).hom ≫ adj.unit.app M ≫ I.inv.app (F.obj M) ≫ S.map (ρ_ (F.obj M)).inv := rfl
lemma P3 {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G S : D ⥤ C} (adj : F ⊣ G) (I : S ≅ G) (M : C) (X : 𝟙_ C ⟶ S.obj (𝟙_ D)) :
    X ▷ M = X ▷ M := rfl
lemma P4 {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G S : D ⥤ C} (adj : F ⊣ G) (I : S ≅ G)
    (proj : ∀ (X : D) (M : C), S.obj X ⊗ M ⟶ S.obj (X ⊗ F.obj M)) (M : C)
    (b₂ : 𝟙_ D ⊗ F.obj M ⟶ F.obj M ⊗ 𝟙_ D) :
    proj (𝟙_ D) M ≫ S.map b₂ = proj (𝟙_ D) M ≫ S.map b₂ := rfl

omit [Finite Λ] in
lemma Q1 [IsProper g] : (𝔭).unit.app (𝟙_ _) ≫ (𝔔).map (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫
          (𝔠).inv.app (𝟙_ _) = (𝔭).unit.app (𝟙_ _) ≫ (𝔔).map (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫
          (𝔠).inv.app (𝟙_ _) := P1 (𝔭) (𝔠) _
omit [Finite Λ] in
lemma Q2 [IsProper g]
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (ρ_ M).hom ≫ (𝔭).unit.app M ≫ (𝔠).inv.app ((𝔏).obj M) ≫ (𝔖).map (ρ_ ((𝔏).obj M)).inv =
    (ρ_ M).hom ≫ (𝔭).unit.app M ≫ (𝔠).inv.app ((𝔏).obj M) ≫ (𝔖).map (ρ_ ((𝔏).obj M)).inv :=
  P2 (𝔭) (𝔠) M
omit [Finite Λ] in
lemma Q3 [IsProper g]
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((𝔭).unit.app (𝟙_ _) ≫ (𝔔).map (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫
          (𝔠).inv.app (𝟙_ _)) ▷ M = ((𝔭).unit.app (𝟙_ _) ≫ (𝔔).map (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫
          (𝔠).inv.app (𝟙_ _)) ▷ M := P3 (𝔭) (𝔠) M _
omit [Finite Λ] in
lemma Q4 [IsProper g]
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
        ((projectionMap (ModuleCat.{u + 1} Λ) g).app (𝟙_ _)).app M ≫
        (𝔖).map (((βS).inv.app ((𝔏).obj M)).app (𝟙_ _)) = 
        ((projectionMap (ModuleCat.{u + 1} Λ) g).app (𝟙_ _)).app M ≫
        (𝔖).map (((βS).inv.app ((𝔏).obj M)).app (𝟙_ _)) :=
  P4 (𝔭) (𝔠) (fun X M ↦ ((projectionMap (ModuleCat.{u + 1} Λ) g).app X).app M) M _

lemma P2a {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G S : D ⥤ C} (adj : F ⊣ G) (I : S ≅ G) (M : C) :
    adj.unit.app M ≫ I.inv.app (F.obj M) = adj.unit.app M ≫ I.inv.app (F.obj M) := rfl
lemma P2b {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G S : D ⥤ C} (adj : F ⊣ G) (I : S ≅ G) (M : C) :
    S.map (ρ_ (F.obj M)).inv = S.map (ρ_ (F.obj M)).inv := rfl
lemma P2c {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {G S : D ⥤ C} (adj : F ⊣ G) (I : S ≅ G) (M : C) :
    (ρ_ M).hom ≫ adj.unit.app M = (ρ_ M).hom ≫ adj.unit.app M := rfl
omit [Finite Λ] in
lemma Q2a [IsProper g]
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔭).unit.app M ≫ (𝔠).inv.app ((𝔏).obj M) = (𝔭).unit.app M ≫ (𝔠).inv.app ((𝔏).obj M) :=
  P2a (𝔭) (𝔠) M
omit [Finite Λ] in
lemma Q2b [IsProper g]
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔖).map (ρ_ ((𝔏).obj M)).inv = (𝔖).map (ρ_ ((𝔏).obj M)).inv :=
  P2b (𝔭) (𝔠) M
omit [Finite Λ] in
lemma Q2c [IsProper g]
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (ρ_ M).hom ≫ (𝔭).unit.app M = (ρ_ M).hom ≫ (𝔭).unit.app M :=
  P2c (𝔭) (𝔠) M
end Exchange

end AlgebraicGeometry.Etale
