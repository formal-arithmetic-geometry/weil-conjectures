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
  rw [← cancel_mono (S.map (ρ_ (F.obj M)).hom ≫ I.hom.app (F.obj M))]
  simp only [Category.assoc, ← S.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app, hb₂]
  rw [I.hom.naturality, reassoc_of% (hproj (𝟙_ D) M), ← comp_whiskerRight_assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    unit_unit_whiskerRight_monoidalProjection, reassoc_of% hb₁]
  simp

/-- **An integral, whiskered and evaluated**, abstractly: let `F ⊣ G`, `S ⊣ R` be adjunctions
with `I : S ≅ G`, let `evC : M ⊗ H ⟶ N` and `evD : F M ⊗ W ⟶ R N` be evaluations and
`χinv : W ⟶ R H` a map whose transpose is computed by natural maps `bP`, `proj`, `bS` (the
symmetry, the projection formula and the symmetry). If the unit is computed through these maps
(`hUP`), then the integral of `m ≫ χinv`, whiskered by `M` and evaluated, is
`M ⊗ 𝟙 ≅ M ⟶ G F M ≅ S F M ⟶ S (R N) ⟶ N`, the image of the evaluation of `m`. -/
lemma whiskerLeft_sectionIntegral_comp_eval {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} {G S : D ⥤ C} {R : C ⥤ D}
    (adj : F ⊣ G) (b : S ⊣ R) (I : S ≅ G) (ε : F.obj (𝟙_ C) ≅ 𝟙_ D) {M N H : C} {W : D}
    (evC : M ⊗ H ⟶ N) (evD : F.obj M ⊗ W ⟶ R.obj N) (χinv : W ⟶ R.obj H)
    (bP : ∀ Z : C, M ⊗ Z ⟶ Z ⊗ M) (hbP : ∀ {Z Z' : C} (f : Z ⟶ Z'), M ◁ f ≫ bP Z' = bP Z ≫ f ▷ M)
    (proj : ∀ X : D, S.obj X ⊗ M ⟶ S.obj (X ⊗ F.obj M))
    (hproj : ∀ {X X' : D} (f : X ⟶ X'), S.map f ▷ M ≫ proj X' = proj X ≫ S.map (f ▷ F.obj M))
    (bS : ∀ X : D, X ⊗ F.obj M ⟶ F.obj M ⊗ X)
    (hbS : ∀ {X X' : D} (f : X ⟶ X'), f ▷ F.obj M ≫ bS X' = bS X ≫ F.obj M ◁ f)
    (htr : M ◁ (S.map χinv ≫ b.counit.app H) ≫ evC =
      (bP (S.obj W) ≫ proj W ≫ S.map (bS W)) ≫ S.map evD ≫ b.counit.app N)
    (hUP : bP (𝟙_ C) ≫ (adj.unit.app (𝟙_ C) ≫ G.map ε.hom ≫ I.inv.app (𝟙_ D)) ▷ M ≫
        proj (𝟙_ D) ≫ S.map (bS (𝟙_ D)) =
      (ρ_ M).hom ≫ adj.unit.app M ≫ I.inv.app (F.obj M) ≫ S.map (ρ_ (F.obj M)).inv)
    (m : 𝟙_ D ⟶ W) :
    M ◁ Adjunction.sectionIntegral adj b I ε (m ≫ χinv) ≫ evC =
      (ρ_ M).hom ≫ adj.unit.app M ≫ I.inv.app (F.obj M) ≫
        S.map ((ρ_ (F.obj M)).inv ≫ F.obj M ◁ m ≫ evD) ≫ b.counit.app N := by
  have e : Adjunction.sectionIntegral adj b I ε (m ≫ χinv) =
      (adj.unit.app (𝟙_ C) ≫ G.map ε.hom ≫ I.inv.app (𝟙_ D) : 𝟙_ C ⟶ S.obj (𝟙_ D)) ≫
        S.map m ≫ S.map χinv ≫ b.counit.app H := by
    simp [Adjunction.sectionIntegral, Adjunction.homEquiv_counit]
  rw [e]
  generalize (adj.unit.app (𝟙_ C) ≫ G.map ε.hom ≫ I.inv.app (𝟙_ D) :
    𝟙_ C ⟶ S.obj (𝟙_ D)) = j at hUP ⊢
  have h₁ := hbP (j ≫ S.map m)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h₁
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at htr ⊢
  rw [htr, reassoc_of% h₁, comp_whiskerRight, Category.assoc, reassoc_of% (hproj m),
    ← S.map_comp_assoc, hbS m, S.map_comp_assoc, reassoc_of% hUP]
  simp only [S.map_comp, Category.assoc]

/-- The integral of a section `f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ R t` is the integral of
`(f₁ ≫ f₂ ≫ f₃) ≫ f₄` followed by `t`. -/
lemma sectionIntegral_comp_comp_map {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L) {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (b : S ⊣ R)
    (I : S ≅ L) {e₂ : C₂} {e₁ A₁ A₂ A₃ : C₁} (ε : U.obj e₂ ≅ e₁) {ω ω' : C₂} (f₁ : e₁ ⟶ A₁)
    (f₂ : A₁ ⟶ A₂) (f₃ : A₂ ⟶ A₃) (f₄ : A₃ ⟶ R.obj ω) (t : ω ⟶ ω') :
    Adjunction.sectionIntegral a b I ε (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ R.map t) =
      Adjunction.sectionIntegral a b I ε ((f₁ ≫ f₂ ≫ f₃) ≫ f₄) ≫ t := by
  rw [← sectionIntegral_comp_map]
  simp only [Category.assoc]

/-- The assembly of `pairingTranspose_kernelPoint`, abstractly: the transpose along two
adjunctions of `(ι ≫ k) ≫ κ`, for `k ≫ κ = s` with `s` transposed to `f₂ ≫ y₁ ≫ y₂ ≫ S v ≫ y₄`,
`T ι ≫ f₂ = W`, `v = v'`, and the image of `y₁ ≫ y₂ ≫ S v' ≫ y₄` followed by the counit computed
by `h₃`. -/
lemma homEquiv_symm_homEquiv_symm_comp_eq {𝒞₁ 𝒞₂ 𝒞₃ : Type*} [Category 𝒞₁] [Category 𝒞₂]
    [Category 𝒞₃] {T G : 𝒞₁ ⥤ 𝒞₁} (adjT : T ⊣ G) {S₁ : 𝒞₁ ⥤ 𝒞₂} {R₁ : 𝒞₂ ⥤ 𝒞₁}
    (adjP : S₁ ⊣ R₁) {S' : 𝒞₃ ⥤ 𝒞₁} {Z P₀ E A' A₂ : 𝒞₁} {B₁ B₂ : 𝒞₃}
    {K' Q₁ Q₂ Q₃ : 𝒞₂} (ι : Z ⟶ P₀) (k : P₀ ⟶ E)
    (κ : E ≅ G.obj (R₁.obj K')) (s : P₀ ⟶ G.obj (R₁.obj K')) (hk : k ≫ κ.hom = s)
    (W : T.obj Z ≅ A') (f₂ : T.obj P₀ ⟶ A') (hW : W.hom = T.map ι ≫ f₂)
    (y₁ : A' ⟶ A₂) (y₂ : A₂ ⟶ S'.obj B₁) (v v' : B₁ ⟶ B₂) (y₄ : S'.obj B₂ ⟶ R₁.obj K')
    (hS : (adjT.homEquiv _ _).symm s = f₂ ≫ y₁ ≫ y₂ ≫ S'.map v ≫ y₄) (hv : v = v')
    (bc : S₁.obj A' ≅ Q₁) (r₁ : Q₁ ⟶ Q₂) (r₂ : Q₂ ⟶ Q₃) (r₃ : Q₃ ⟶ K')
    (h₃ : S₁.map (y₁ ≫ y₂ ≫ S'.map v' ≫ y₄) ≫ adjP.counit.app K' = bc.hom ≫ r₁ ≫ r₂ ≫ r₃) :
    (adjP.homEquiv _ _).symm ((adjT.homEquiv _ _).symm ((ι ≫ k) ≫ κ.hom)) =
      (S₁.mapIso W ≪≫ bc).hom ≫ r₁ ≫ r₂ ≫ r₃ := by
  subst hv
  rw [Adjunction.homEquiv_counit, Category.assoc, hk, Adjunction.homEquiv_naturality_left_symm,
    hS, ← Category.assoc (T.map ι), ← hW, Functor.map_comp, Category.assoc, h₃]
  simp

/-- The integral of `m₁ ≫ m₂ ≫ m₃ ≫ χ ≫ R f ≫ R g` with `f ≫ g = 𝟙` is the integral of
`(m₁ ≫ m₂ ≫ m₃) ≫ χ`. -/
lemma sectionIntegral_comp_map_hom_inv {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L) {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (b : S ⊣ R)
    (I : S ≅ L) {e₂ : C₂} {e₁ A₁ A₂ A₃ : C₁} (ε : U.obj e₂ ≅ e₁) {H E : C₂} (m₁ : e₁ ⟶ A₁)
    (m₂ : A₁ ⟶ A₂) (m₃ : A₂ ⟶ A₃) (χ : A₃ ⟶ R.obj H) (f : H ⟶ E) (g : E ⟶ H)
    (hfg : f ≫ g = 𝟙 H) :
    Adjunction.sectionIntegral a b I ε (m₁ ≫ m₂ ≫ m₃ ≫ χ ≫ R.map f ≫ R.map g) =
      Adjunction.sectionIntegral a b I ε ((m₁ ≫ m₂ ≫ m₃) ≫ χ) := by
  rw [← R.map_comp, hfg, CategoryTheory.Functor.map_id]
  simp only [Category.comp_id, Category.assoc]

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

-- As in `WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso`: some imported
-- files declare private instances which shadow the standard ones.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

-- The braiding of `ModuleCat Λ` found through its symmetric structure, as in the definitions of
-- the derived functors (see `WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.TraceCounitLowerShriek`).
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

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

omit [Finite Λ] in
/-- **The unit through the projection formula**: for proper `g`, the composite
`M ≅ M ⊗ Λ ⟶ Λ ⊗ M ⟶ Rg_* Lg^* Λ ⊗ M ≅ Rg_! Λ ⊗ M ⟶ Rg_!(Λ ⊗ Lg^* M) ⟶ Rg_!(Lg^* M ⊗ Λ)`
of the symmetry, the unit, the projection formula and the symmetry is the unit of
`Lg^* ⊣ Rg_*` at `M`, read through `Rg_! ≅ Rg_*`. -/
lemma derivedTensorBraiding_comp_unit_whiskerRight_projectionMap [IsProper g]
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((βP).hom.app M).app (𝟙_ _) ≫
        ((𝔭).unit.app (𝟙_ _) ≫ (𝔔).map (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫
          (𝔠).inv.app (𝟙_ _)) ▷ M ≫
        ((projectionMap (ModuleCat.{u + 1} Λ) g).app (𝟙_ _)).app M ≫
        (𝔖).map (((βS).inv.app ((𝔏).obj M)).app (𝟙_ _)) =
      (ρ_ M).hom ≫ (𝔭).unit.app M ≫ (𝔠).inv.app ((𝔏).obj M) ≫ (𝔖).map (ρ_ ((𝔏).obj M)).inv := by
  exact unit_whiskerRight_proj_comp_map (𝔭) (𝔠)
    (fun X M ↦ ((projectionMap (ModuleCat.{u + 1} Λ) g).app X).app M)
    (projectionMap_comp_isoRightDerivedLowerStar g) _
    (leftDerivedUpperStarUnitIso_hom_eq_η' g) M _
    (derivedTensorBraiding_hom_app_app_unit_comp_leftUnitor M) _
    (derivedTensorBraiding_inv_app_app_unit_comp_rightUnitor _)

omit [Finite Λ] in
/-- Naturality of the projection map of `Rg_!` in its first variable. -/
lemma map_whiskerRight_projectionMap_app_app
    (M : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {X X' : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : X ⟶ X') :
    (𝔖).map f ▷ M ≫ ((projectionMap (ModuleCat.{u + 1} Λ) g).app X').app M =
      ((projectionMap (ModuleCat.{u + 1} Λ) g).app X).app M ≫ (𝔖).map (f ▷ (𝔏).obj M) :=
  NatTrans.congr_app ((projectionMap (ModuleCat.{u + 1} Λ) g).naturality f) M

/-- **An integral, transposed along the tensor–hom adjunction**: for proper `g`, the transpose
along `M ⊗ - ⊣ RHom(M, -)` of the integral (along `Lg^* ⊣ Rg_*`, `Rg_! ⊣ Rg^!`) of
`m ≫ (Rg^! RHom(M, N) ≅ RHom(Lg^* M, Rg^! N))⁻¹` is
`M ⊗ Λ ≅ M ⟶ Rg_* Lg^* M ≅ Rg_! Lg^* M ⟶ Rg_! Rg^! N ⟶ N`, through the transpose of `m`. -/
lemma homEquiv_symm_sectionIntegral_rightDerivedUpperShriekDerivedHomIso_inv [IsProper g]
    (M N : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (m : 𝟙_ _ ⟶ (RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N)) :
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) M).homEquiv _ _).symm
        (Adjunction.sectionIntegral (𝔭) (𝔞) (𝔠)
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g)
          (m ≫ (rightDerivedUpperShriekDerivedHomIso Λ g M N).inv)) =
      (ρ_ M).hom ≫ (𝔭).unit.app M ≫ (𝔠).inv.app ((𝔏).obj M) ≫
        (𝔖).map ((ρ_ ((𝔏).obj M)).inv ≫
          ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏).obj M)).homEquiv _ _).symm m) ≫
        (𝔞).counit.app N := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact whiskerLeft_sectionIntegral_comp_eval (𝔭) (𝔞) (𝔠) _
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) M).counit.app N)
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏).obj M)).counit.app ((𝔑).obj N))
    (rightDerivedUpperShriekDerivedHomIso Λ g M N).inv
    (fun Z ↦ ((βP).hom.app M).app Z) (fun f ↦ ((βP).hom.app M).naturality f)
    (fun X ↦ ((projectionMap (ModuleCat.{u + 1} Λ) g).app X).app M)
    (fun f ↦ map_whiskerRight_projectionMap_app_app g M f)
    (fun X ↦ ((βS).inv.app ((𝔏).obj M)).app X) (fun f ↦ ((βS).inv.app ((𝔏).obj M)).naturality f)
    (whiskerLeft_rightDerivedUpperShriekDerivedHomIso_inv_transpose g M N)
    (derivedTensorBraiding_comp_unit_whiskerRight_projectionMap g M) m

/-- `homEquiv_symm_sectionIntegral_rightDerivedUpperShriekDerivedHomIso_inv` for a section of
the form `m₁ ≫ m₂ ≫ m₃ ≫ χ⁻¹ ≫ Rg^! f ≫ Rg^! g` with `f ≫ g = 𝟙`. -/
lemma homEquiv_symm_sectionIntegral_rightDerivedUpperShriekDerivedHomIso_inv_map [IsProper g]
    (M N : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {A₁ A₂ : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {E : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (m₁ : 𝟙_ _ ⟶ A₁) (m₂ : A₁ ⟶ A₂)
    (m₃ : A₂ ⟶ (RHom(S)[ModuleCat.{u + 1} Λ].obj (op ((𝔏).obj M))).obj ((𝔑).obj N))
    (f : (RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N ⟶ E)
    (f' : E ⟶ (RHom(P)[ModuleCat.{u + 1} Λ].obj (op M)).obj N) (hf : f ≫ f' = 𝟙 _) :
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) M).homEquiv _ _).symm
        (Adjunction.sectionIntegral (𝔭) (𝔞) (𝔠)
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g)
          (m₁ ≫ m₂ ≫ m₃ ≫ (rightDerivedUpperShriekDerivedHomIso Λ g M N).inv ≫
            (𝔑).map f ≫ (𝔑).map f')) =
      (ρ_ M).hom ≫ (𝔭).unit.app M ≫ (𝔠).inv.app ((𝔏).obj M) ≫
        (𝔖).map ((ρ_ ((𝔏).obj M)).inv ≫
          ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏).obj M)).homEquiv _ _).symm
            (m₁ ≫ m₂ ≫ m₃)) ≫
        (𝔞).counit.app N := by
  rw [sectionIntegral_comp_map_hom_inv _ _ _ _ _ _ _ _ _ _ hf]
  exact homEquiv_symm_sectionIntegral_rightDerivedUpperShriekDerivedHomIso_inv g M N _

end Exchange

namespace KernelPairingKernelPoint

/-- The transpose of `curry' u` followed by precomposition with `γ` and postcomposition with
`σ`, read through the right unitor, is `γ ≫ u ≫ σ`. -/
lemma rightUnitor_inv_comp_uncurry_curry'_pre_map {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] {L' L B B' : C} (γ : L' ⟶ L) (u : L ⟶ B) (σ : B ⟶ B') :
    (ρ_ L').inv ≫ MonoidalClosed.uncurry
        (MonoidalClosed.curry' u ≫ (MonoidalClosed.pre γ).app B ≫ (ihom L').map σ) =
      γ ≫ u ≫ σ := by
  rw [← Category.assoc, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, MonoidalClosed.curry',
    whisker_exchange_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  simp

end KernelPairingKernelPoint

namespace CohomologicalCorrespondence

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- **The pushforward step**: for a correspondence `cs : C ⟶ X ×_s X` with legs
`c₁ = cs ≫ p₁`, `c₂ = cs ≫ p₂` and coefficient `u : Lc₂^* K ⟶ Rc₁^! K`, the composite
`Rp₁_! Lp₂^* K ⟶ Rp₁_! Rcs_* Lcs^* Lp₂^* K ≅ Rp₁_! Rcs_! Lcs^* Lp₂^* K ⟶ Rp₁_! Rcs_! Rcs^! Rp₁^! K
⟶ Rp₁_! Rp₁^! K ⟶ K` is, through proper base change, the global operator followed by the counit
of `La^* ⊣ Ra_*`. -/
theorem map_unit_comp_counit_eq_lowerShriekOperatorMk {C : Scheme.{u}}
    (cs : C ⟶ pullback a a) [IsProper cs] [IsProper (cs ≫ pullback.snd a a)]
    (w : (cs ≫ pullback.fst a a) ≫ a = (cs ≫ pullback.snd a a) ≫ a)
    (u : (L((cs ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ⟶
      (R(cs ≫ pullback.fst a a)^![Λ]).obj K) :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) cs).unit.app _ ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) cs).inv.app _ ≫
          (R(cs)_![ModuleCat.{u + 1} Λ]).map
            ((leftDerivedUpperStarComp _ cs (pullback.snd a a)).inv.app K ≫ u ≫
              (rightDerivedUpperShriekCompIso Λ cs (pullback.fst a a)).hom.app K) ≫
          (rightDerivedUpperShriekAdjunction Λ cs).counit.app _) ≫
      (rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).counit.app K =
    (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip K).inv ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        (lowerShriekOperatorMk (cs ≫ pullback.fst a a) (cs ≫ pullback.snd a a) w u) ≫
      (L((a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app K := by
  sorry

/-- `pairingTranspose_kernelPoint` for a correspondence `cs : C ⟶ X ×_s X` with legs
`cs ≫ p₁` and `cs ≫ p₂` and coefficient `u`. -/
theorem pairingTranspose_sectionIntegral
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) {C : Scheme.{u}}
    (cs : C ⟶ pullback a a) [IsProper cs] [IsProper (cs ≫ pullback.snd a a)]
    (w : (cs ≫ pullback.fst a a) ≫ a = (cs ≫ pullback.snd a a) ≫ a)
    (u : (L((cs ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ⟶
      (R(cs ≫ pullback.fst a a)^![Λ]).obj K) :
    pairingTranspose hK ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ)
        (prodMapStructure a)).hom ≫
      Adjunction.sectionIntegral (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) cs)
        (rightDerivedUpperShriekAdjunction Λ cs)
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) cs)
        (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) cs)
        (MonoidalClosed.curry' u ≫
          (derivedHomRightDerivedUpperShriekExternalProductIso Λ a cs hK).hom)) =
      (pairingIdent a K).hom ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          (lowerShriekOperatorMk (cs ≫ pullback.fst a a) (cs ≫ pullback.snd a a) w u) ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app K := by
  have hS := homEquiv_symm_sectionIntegral_rightDerivedUpperShriekDerivedHomIso_inv cs
    ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
    ((R(pullback.fst a a)^![Λ]).obj K)
    (MonoidalClosed.curry' u ≫
      (((RHom(C)[ModuleCat.{u + 1} Λ]).mapIso
        ((leftDerivedUpperStarComp _ cs (pullback.snd a a)).app K).symm.op).app _).hom ≫
      (((RHom(C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
        ((rightDerivedUpperShriekCompIso Λ cs (pullback.fst a a)).app K)).hom)
  have hU : (ρ_ _).inv ≫ ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) _).homEquiv _ _).symm
      (MonoidalClosed.curry' u ≫
        (((RHom(C)[ModuleCat.{u + 1} Λ]).mapIso
          ((leftDerivedUpperStarComp _ cs (pullback.snd a a)).app K).symm.op).app _).hom ≫
        (((RHom(C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
          ((rightDerivedUpperShriekCompIso Λ cs (pullback.fst a a)).app K)).hom) =
      (leftDerivedUpperStarComp _ cs (pullback.snd a a)).inv.app K ≫ u ≫
        (rightDerivedUpperShriekCompIso Λ cs (pullback.fst a a)).hom.app K :=
    rightUnitor_inv_comp_uncurry_curry'_pre_map _ _ _
  have hk' : Adjunction.sectionIntegral
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) cs)
      (rightDerivedUpperShriekAdjunction Λ cs)
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) cs)
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) cs)
      (MonoidalClosed.curry' u ≫
        (derivedHomRightDerivedUpperShriekExternalProductIso Λ a cs hK).hom) ≫
      (kunnethVerdierIso Λ a a hK hK).hom =
    Adjunction.sectionIntegral (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) cs)
      (rightDerivedUpperShriekAdjunction Λ cs)
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) cs)
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) cs)
      (MonoidalClosed.curry' u ≫
        (((RHom(C)[ModuleCat.{u + 1} Λ]).mapIso
          ((leftDerivedUpperStarComp _ cs (pullback.snd a a)).app K).symm.op).app _).hom ≫
        (((RHom(C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
          ((rightDerivedUpperShriekCompIso Λ cs (pullback.fst a a)).app K)).hom ≫
        (rightDerivedUpperShriekDerivedHomIso Λ cs
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((R(pullback.fst a a)^![Λ]).obj K)).inv ≫
        (R(cs)^![Λ]).map (kunnethVerdierIso Λ a a hK hK).inv ≫
        (R(cs)^![Λ]).map (kunnethVerdierIso Λ a a hK hK).hom) := by
    rw [derivedHomRightDerivedUpperShriekExternalProductIso, Iso.trans_hom, Iso.trans_hom,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom (R(cs)^![Λ]), Iso.symm_hom,
      ← sectionIntegral_comp_map]
    simp only [Category.assoc]
  sorry

/-- `pairingTranspose_sectionIntegral` for legs `c₁ = cs ≫ p₁`, `c₂ = cs ≫ p₂` given up to
equality, in the form of `kernelPoint`. -/
theorem pairingTranspose_sectionIntegral_of_eq
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) {C : Scheme.{u}}
    (cs : C ⟶ pullback a a) [IsProper cs] (c₁ c₂ : C ⟶ X) (h₁ : cs ≫ pullback.fst a a = c₁)
    (h₂ : cs ≫ pullback.snd a a = c₂) (w : c₁ ≫ a = c₂ ≫ a) [HasCompactification c₁]
    [IsProper c₂] [HasCompactification (c₁ ≫ a)] [QuasiCompact (c₁ ≫ a)]
    (u : (L((c₂)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ (R(c₁)^![Λ]).obj K) :
    pairingTranspose hK ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ)
        (prodMapStructure a)).hom ≫
      Adjunction.sectionIntegral (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) cs)
        (rightDerivedUpperShriekAdjunction Λ cs)
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) cs)
        (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) cs)
        (MonoidalClosed.curry' u ≫
          (((RHom(C)[ModuleCat.{u + 1} Λ]).mapIso
              (eqToIso (by rw [h₂]) :
                (L((cs ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
                  (L((c₂)^*[ModuleCat.{u + 1} Λ])).obj K).op).app _ ≪≫
            ((RHom(C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
              ((rightDerivedUpperShriekIsoOfEq h₁.symm).app K) ≪≫
            derivedHomRightDerivedUpperShriekExternalProductIso Λ a cs hK).hom)) =
      (pairingIdent a K).hom ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map (lowerShriekOperatorMk c₁ c₂ w u) ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app K := by
  subst h₁ h₂
  have e : (((RHom(C)[ModuleCat.{u + 1} Λ]).mapIso
        (eqToIso rfl : (L((cs ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
          (L((cs ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K).op).app _ ≪≫
      ((RHom(C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
        ((rightDerivedUpperShriekIsoOfEq (rfl : cs ≫ pullback.fst a a = _)).app K) ≪≫
      derivedHomRightDerivedUpperShriekExternalProductIso Λ a cs hK).hom =
      (derivedHomRightDerivedUpperShriekExternalProductIso Λ a cs hK).hom := by
    simp [rightDerivedUpperShriekIsoOfEq]
  rw [e]
  exact pairingTranspose_sectionIntegral hK cs w u

theorem pairingTranspose_kernelPoint (c : CohomologicalCorrespondence Λ a K) [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    pairingTranspose hK ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ)
        (prodMapStructure a)).hom ≫ c.kernelPoint hK) =
      (pairingIdent a K).hom ≫ (L((a)^*[ModuleCat.{u + 1} Λ])).map c.lowerShriekOperator ≫
        (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app K := by
  have : QuasiCompact (c.c₁ ≫ a) := c.quasiCompact
  exact pairingTranspose_sectionIntegral_of_eq hK c.support c.c₁ c.c₂ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) c.w c.coeff

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
