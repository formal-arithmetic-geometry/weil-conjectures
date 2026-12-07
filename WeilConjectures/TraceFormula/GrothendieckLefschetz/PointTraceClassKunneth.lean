/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag
public import WeilConjectures.AlgebraicGeometry.PurityTensorExchange.CanonicalTensorExchange
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIdTensorMap
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIsoOfIsoBaseChange
import WeilConjectures.Tactic.ExactByKernel
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.Tactic.RflByKernel

/-!
# The exceptional Künneth isomorphism on the point

Let `s = Spec Ω`, `Λ` a finite ring of exponent invertible in `Ω` and `δ : s ⟶ s ×_s s` the
diagonal. This file computes the inverse of the exceptional Künneth isomorphism
`Rp₁^! K ≅ K ⊠ ω_s` transported along `Lδ^*`: it is `K ⊗ ω_s ≅ K ⊗ Λ_s ≅ K`
(`AlgebraicGeometry.Etale.pointDiagonal_μ_rightDerivedUpperShriekPullbackFstIso_inv`).

## Implementation details

The exceptional Künneth isomorphism is built from the inverses of the tensor map of `Rp₁^!` (the
mate of the projection formula) and of the base change map of `p₂ ≫ 𝟙 = p₁ ≫ 𝟙`. The
identification `Lδ^* Rp₁^! ≅ 𝟭` is the exceptional base change map of the square
`δ ≫ p₁ = 𝟙 ≫ 𝟙` followed by `R(𝟙)^! ≅ 𝟭`. Through it:

- the tensor map of `Rp₁^!` becomes, by the compatibility of base change with tensor maps
  (`AlgebraicGeometry.Etale.PurityTensorExchange.tensorMap_restriction`), the tensor map of
  `R(𝟙)^!`, which is `(R(𝟙)^! ≅ 𝟭) ⊗ (L(𝟙)^* ≅ 𝟭)`;
- the base change map becomes, by horizontal pasting of base change squares, the base change map
  of the identity square, which is the identity.

The final assembly is a computation in a braided monoidal category, done in an abstract lemma
over arbitrary morphisms, to which the concrete side conditions are fed one by one.

The objects of the derived categories have several spellings (for instance two instance paths
to the braiding of `ModuleCat Λ`), and the kernel compares components `θ.hom.app X` of
isomorphisms of derived functors by unfolding `θ`. The proofs therefore go through regular
definitions with canonical types (`isoHomApp`, `idξ`, `idζ`), and match library statements with
`exact_by_kernel` and `exact_mod_proofs` at the level of statements only.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

-- Some imported files declare private instances (for instance on the additivity of `g_*`) which
-- shadow the standard ones; the statements of this file use the standard instances, as do the
-- definitions of the trace class.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

set_option hygiene false in
/-- The point `s = Spec Ω`. -/
local notation "𝔰" => Spec (CommRingCat.of Ω)

set_option hygiene false in
/-- The diagonal `δ : s ⟶ s ×_s s` of the point. -/
local notation "δ𝔰" => pullback.diagonal (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The derived pullback `Lδ^*` along the diagonal of the point, with source `D(s ×_s s)`. -/
local notation "𝔏δ" => L(upperStar (Y := pullback (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω)))) (ModuleCat.{u + 1} Λ)
    (pullback.diagonal (𝟙 (Spec (CommRingCat.of Ω)))))

set_option hygiene false in
/-- The first projection `p₁ : s ×_s s ⟶ s`. -/
local notation "p₁𝔰" => pullback.fst (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The second projection `p₂ : s ×_s s ⟶ s`. -/
local notation "p₂𝔰" => pullback.snd (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The Verdier dual `𝔻K` of `K` on the point. -/
local notation "𝔇" K => (verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K)

set_option hygiene false in
/-- The external product `K ⊠ 𝔻K` on `s ×_s s`. -/
local notation "𝔈" K => externalProduct (ModuleCat.{u + 1} Λ) (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))) K ((verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K))

section Abstract

/-- An identity in a monoidal category: whiskered morphisms followed by a morphism `tm` natural
in the sense of `hnat`, and the identification `hid` of `tm'`. -/
private lemma whiskerRight_whiskerLeft_tensorMap_comp_eq {E : Type*} [Category E]
    [MonoidalCategory E] {X Y RLM LLN RM LN M N RLL RMN : E} (b : X ⟶ RLM) (d : Y ⟶ LLN)
    (rζ : RLM ⟶ RM) (ℓ : LLN ⟶ LN) (tm : RLM ⊗ LLN ⟶ RLL) (tm' : RM ⊗ LN ⟶ RMN)
    (rζ₂ : RLL ⟶ RMN) (ξMN : RMN ⟶ M ⊗ N) (ξM : RM ⟶ M) (ζN : LN ⟶ N)
    (hnat : (rζ ⊗ₘ ℓ) ≫ tm' = tm ≫ rζ₂) (hid : tm' ≫ ξMN = ξM ▷ LN ≫ M ◁ ζN) :
    b ▷ Y ≫ RLM ◁ d ≫ tm ≫ rζ₂ ≫ ξMN = (b ≫ rζ ≫ ξM) ⊗ₘ (d ≫ ℓ ≫ ζN) := by
  rw [← reassoc_of% hnat, hid]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.whisker_exchange_assoc]

/-- The assembly of the computation of the exceptional Künneth isomorphism on the point, in a
braided monoidal category: the image under a lax monoidal functor `F` of the composite of a
braiding `β`, whiskerings of `e`, `c`, `bc`, a tensor map `tm` and `rφ`, followed by `θK`. -/
private lemma μ_comp_map_comp_eq_of_tensorMap {C E : Type*} [Category C]
    [MonoidalCategory C] [Category E] [MonoidalCategory E] [BraidedCategory E] (F : C ⥤ E)
    [F.LaxMonoidal] {A₁ Yω A₁' W RA TT RK : C} {K Lu LK Rω : E}
    (β : A₁ ⊗ Yω ⟶ Yω ⊗ A₁) (e : A₁ ⟶ A₁') (c : A₁' ⟶ W) (bc : Yω ⟶ RA)
    (tm : RA ⊗ W ⟶ TT) (rφ : TT ⟶ RK) (θK : F.obj RK ⟶ K) (θT : F.obj TT ⟶ Lu ⊗ LK)
    (θA : F.obj RA ⟶ Lu) (πW : F.obj W ⟶ LK) (φ : Lu ⊗ LK ⟶ K) (ζu : Lu ⟶ 𝟙_ E)
    (ζK : LK ⟶ K) (π₁ : F.obj A₁ ⟶ K) (π₂ : F.obj Yω ⟶ Rω) (ι : Rω ⟶ 𝟙_ E)
    (hβ : μ F A₁ Yω ≫ F.map β = (β_ (F.obj A₁) (F.obj Yω)).hom ≫ μ F Yω A₁)
    (hT : μ F RA W ≫ F.map tm ≫ θT = θA ⊗ₘ πW)
    (hθ : F.map rφ ≫ θK = θT ≫ φ)
    (hB : F.map bc ≫ θA ≫ ζu = π₂ ≫ ι)
    (hC : F.map e ≫ F.map c ≫ πW ≫ ζK = π₁)
    (hφ : φ = ζu ▷ LK ≫ (λ_ LK).hom ≫ ζK) :
    μ F A₁ Yω ≫ F.map β ≫ F.map (Yω ◁ e) ≫ F.map (Yω ◁ c) ≫ F.map (bc ▷ W) ≫ F.map tm ≫
        F.map rφ ≫ θK =
      (π₁ ⊗ₘ π₂) ≫ K ◁ ι ≫ (ρ_ K).hom := by
  subst hφ
  have h1 : μ F Yω A₁ ≫ F.map (Yω ◁ e) ≫ F.map (Yω ◁ c) ≫ F.map (bc ▷ W) =
      (F.map bc ⊗ₘ (F.map e ≫ F.map c)) ≫ μ F RA W := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_comp, Functor.LaxMonoidal.μ_natural,
      MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    congr 2
    rw [← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whisker_exchange]
  have h2 : (F.map bc ⊗ₘ (F.map e ≫ F.map c)) ≫ μ F RA W ≫ F.map tm ≫ θT =
      (F.map bc ≫ θA) ⊗ₘ (F.map e ≫ F.map c ≫ πW) := by
    rw [hT, MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  rw [hθ, reassoc_of% hβ, reassoc_of% h1, reassoc_of% h2]
  have e1 : ((F.map bc ≫ θA) ⊗ₘ (F.map e ≫ F.map c ≫ πW)) ≫ ζu ▷ LK ≫ (λ_ LK).hom ≫ ζK =
      ((π₂ ≫ ι) ⊗ₘ π₁) ≫ (λ_ K).hom := by
    rw [← hB, ← hC, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      Category.assoc, MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.leftUnitor_naturality_assoc]
    simp only [Category.assoc, MonoidalCategory.leftUnitor_naturality]
  rw [e1, ← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.whiskerLeft_comp]

end Abstract

section Transport

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  (K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The component `θ.inv.app X` of an isomorphism of functors, as a regular definition. The kernel
compares applications of `isoInvApp` argument by argument. -/
private def isoInvApp {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (θ : F ≅ G)
    (X : C) : G.obj X ⟶ F.obj X :=
  θ.inv.app X

/-- The component `θ.hom.app X` of an isomorphism of functors, as a regular definition. The kernel
compares applications of `isoHomApp` argument by argument. -/
private def isoHomApp {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (θ : F ≅ G)
    (X : C) : F.obj X ⟶ G.obj X :=
  θ.hom.app X

private lemma inv_app_eq_isoInvApp {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (θ : F ≅ G) (X : C) : θ.inv.app X = isoInvApp θ X := rfl

private lemma hom_app_eq_isoHomApp {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (θ : F ≅ G) (X : C) : θ.hom.app X = isoHomApp θ X := rfl

variable (Λ) in
/-- The component of `R(𝟙)^! ≅ 𝟭` at `A`, with target `A`. -/
private noncomputable def idξ (X : Scheme.{u})
    (A : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(𝟙 X)^![Λ]).obj A ⟶ A :=
  (rightDerivedUpperShriekIdIso Λ X).hom.app A

/-- The component of `L(𝟙)^* ≅ 𝟭` at `A`, with target `A`. -/
private noncomputable def idζ {X : Scheme.{u}}
    (A : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj A ⟶ A :=
  (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app A

omit [Finite Λ] in
/-- `L(𝟙)^* ≅ 𝟭` is natural. -/
@[reassoc]
private lemma idζ_naturality {X : Scheme.{u}}
    {A B : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : A ⟶ B) : (L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).map f ≫ idζ B = idζ A ≫ f :=
  (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.naturality f

/-- `R(𝟙)^! ≅ 𝟭` is natural. -/
@[reassoc]
private lemma idξ_naturality {X : Scheme.{u}}
    {A B : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : A ⟶ B) : (R(𝟙 X)^![Λ]).map f ≫ idξ Λ X B = idξ Λ X A ≫ f :=
  (rightDerivedUpperShriekIdIso Λ X).hom.naturality f

/-- `ω_s ≅ Λ_s` is `R(𝟙)^! ≅ 𝟭` at the unit. -/
private lemma dualizingComplexIdIso_hom_eq_idξ (S : Scheme.{u}) :
    (dualizingComplexIdIso Λ S).hom = idξ Λ S (𝟙_ _) := by
  have h : dualizingComplexIdIso Λ S = (rightDerivedUpperShriekIdIso Λ S).app (𝟙_ _) := rfl
  have h' : (((rightDerivedUpperShriekIdIso Λ S).app (𝟙_ _)).hom : _ ⟶ 𝟙_ _) =
      idξ Λ S (𝟙_ _) := rfl
  rw [h]
  exact h'

/-- The tensor map of `R(𝟙)^!` read through `R(𝟙)^! ≅ 𝟭` and `L(𝟙)^* ≅ 𝟭`. -/
@[reassoc]
private lemma tensorMap_id_comp_idξ (X : Scheme.{u})
    (A B : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    rightDerivedUpperShriekTensorMap (Λ := Λ) (𝟙 X) A B ≫ idξ Λ X (A ⊗ B) =
      idξ Λ X A ▷ (L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj B ≫ A ◁ idζ B := by
  have h :=
    rightDerivedUpperShriekAdjunction_id_homEquiv_comp_rightDerivedUpperShriekIdIso Λ X A B
  rw [hom_app_eq_isoHomApp (rightDerivedUpperShriekIdIso Λ X)
    (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj A).obj B)] at h
  rw [idξ, idξ, idζ, hom_app_eq_isoHomApp (rightDerivedUpperShriekIdIso Λ X) (A ⊗ B)]
  exact_by_kernel h

/-- The tensor map of the right adjoint `Rf^!` of `Rf_!` is natural in both variables. -/
@[reassoc]
private lemma rightDerivedUpperShriekTensorMap_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasCompactification f] {A A' B B' : _root_.DerivedCategory
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : A ⟶ A') (ψ : B ⟶ B') :
    ((R(f)^![Λ]).map φ ⊗ₘ (L((f)^*[ModuleCat.{u + 1} Λ])).map ψ) ≫
        rightDerivedUpperShriekTensorMap (Λ := Λ) f A' B' =
      rightDerivedUpperShriekTensorMap (Λ := Λ) f A B ≫ (R(f)^![Λ]).map (φ ⊗ₘ ψ) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
    Adjunction.projectionTensorMap_naturality_right _ _
      (fun M _ _ φ ↦ projectionMap_app_app_naturality_right (f := f) M φ),
    ← Category.assoc, Adjunction.projectionTensorMap_naturality_left _ _
      (fun φ N ↦ projectionMap_app_app_naturality_left (f := f) φ N),
    Category.assoc, ← Functor.map_comp]

/-- `lowerShriekRightAdjointTensorMapOfDerivedTensor` is the tensor map of `Rf^!`. -/
private lemma lowerShriekRightAdjointTensorMapOfDerivedTensor_eq {X Y : Scheme.{u}}
    (f : X ⟶ Y) [HasCompactification f]
    (M N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    lowerShriekRightAdjointTensorMapOfDerivedTensor (rightDerivedUpperShriekAdjunction Λ f) M N =
      rightDerivedUpperShriekTensorMap (Λ := Λ) f M N :=
  rfl

/-- `Lδ^* Rp₁^! ≅ 𝟭` is the exceptional base change map of `δ ≫ p₁ = 𝟙 ≫ 𝟙` followed by
`L(𝟙)^* ≅ 𝟭` and `R(𝟙)^! ≅ 𝟭`. -/
private lemma pointDiagonalUpperShriekFstIso_hom_eq :
    (pointDiagonalUpperShriekFstIso K).hom =
      (rightDerivedUpperShriekBaseChangeMap Λ isPullback_pointDiagonal_fst).app K ≫
        (R(𝟙 𝔰)^![Λ]).map (idζ K) ≫ idξ Λ 𝔰 K := by
  have h := rightDerivedUpperShriekIsoOfIso_comp_eq_baseChangeMap Λ (asIso δ𝔰) p₁𝔰
    (pullback.diagonal_fst _) isPullback_pointDiagonal_fst K
  rw [pointDiagonalUpperShriekFstIso, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_hom, Iso.app_inv, Iso.app_inv, Iso.app_hom, Iso.app_hom, idζ, idξ]
  rw [inv_app_eq_isoInvApp, inv_app_eq_isoInvApp, hom_app_eq_isoHomApp,
    hom_app_eq_isoHomApp] at h
  rw [inv_app_eq_isoInvApp, inv_app_eq_isoInvApp, hom_app_eq_isoHomApp, hom_app_eq_isoHomApp]
  exact_by_kernel h

/-- `Lδ^* Rp₁^! ≅ 𝟭` is natural. -/
private lemma pointDiagonalUpperShriekFstIso_hom_naturality
    {M N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : M ⟶ N) :
    (𝔏δ).map ((R(p₁𝔰)^![Λ]).map f) ≫ (pointDiagonalUpperShriekFstIso N).hom =
      (pointDiagonalUpperShriekFstIso M).hom ≫ f := by
  rw [pointDiagonalUpperShriekFstIso_hom_eq, pointDiagonalUpperShriekFstIso_hom_eq]
  have h := (rightDerivedUpperShriekBaseChangeMap Λ isPullback_pointDiagonal_fst).naturality f
  simp only [Functor.comp_map] at h
  rw [reassoc_of% h, ← Functor.map_comp_assoc, idζ_naturality, Functor.map_comp_assoc,
    idξ_naturality]
  simp only [Category.assoc]

omit [Finite Λ] in
/-- `Lδ^* Lp^* ≅ 𝟭` is `L(δ ≫ p)^* ≅ Lp^* ⋙ Lδ^*` followed by `L(𝟙)^* ≅ 𝟭`. -/
private lemma pointDiagonalUpperStarProjIso_hom_eq (p : pullback (𝟙 𝔰) (𝟙 𝔰) ⟶ 𝔰)
    (hp : δ𝔰 ≫ p = 𝟙 _)
    (M : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (pointDiagonalUpperStarProjIso p hp M).hom =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ𝔰 p (𝟙 𝔰) hp.symm).inv.app M ≫ idζ M :=
  rfl

omit [Finite Λ] in
/-- `Lδ^* Lp^* ≅ 𝟭` is natural. -/
@[reassoc]
private lemma pointDiagonalUpperStarProjIso_hom_naturality (p : pullback (𝟙 𝔰) (𝟙 𝔰) ⟶ 𝔰)
    (hp : δ𝔰 ≫ p = 𝟙 _)
    {M N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : M ⟶ N) :
    (𝔏δ).map ((L((p)^*[ModuleCat.{u + 1} Λ])).map f) ≫
        (pointDiagonalUpperStarProjIso p hp N).hom =
      (pointDiagonalUpperStarProjIso p hp M).hom ≫ f :=
  (leftDerivedUpperStarCompSectionIso _ (X := pullback (𝟙 𝔰) (𝟙 𝔰)) δ𝔰 p hp).hom.naturality f

omit [Finite Λ] in
/-- The square identification `Lδ^* Lp₁^* ≅ L(𝟙)^* L(𝟙)^*` read through `L(𝟙)^* ≅ 𝟭` is
`Lδ^* Lp₁^* ≅ 𝟭`. -/
private lemma derivedSquareUpperStarIsoInvApp_pointDiagonal_fst
    (N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ)
        isPullback_pointDiagonal_fst.flip.flip.toCommSq N ≫
      (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map (idζ N) ≫ idζ N =
    (pointDiagonalUpperStarProjIso p₁𝔰 (pullback.diagonal_fst _) N).hom := by
  have hd : 𝟙 𝔰 = δ𝔰 ≫ p₁𝔰 := (pullback.diagonal_fst _).symm
  have hsq := derivedSquareUpperStarIso_hom_app_eq (ModuleCat.{u + 1} Λ)
    isPullback_pointDiagonal_fst.flip.flip.toCommSq (𝟙 𝔰) hd N
  have hinv : derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ)
        isPullback_pointDiagonal_fst.flip.flip.toCommSq N =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ𝔰 p₁𝔰 (𝟙 𝔰) hd).inv.app N ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) (𝟙 𝔰)
          (Category.comp_id _).symm).hom.app N := by
    rw [derivedSquareUpperStarIsoInvApp, ← cancel_epi
      ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ)
        isPullback_pointDiagonal_fst.flip.flip.toCommSq).hom.app N), Iso.hom_inv_id_app, hsq]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
  rw [hinv, Category.assoc]
  unfold idζ
  rw [reassoc_of% (leftDerivedUpperStarComp_id_right_hom_app
    (ModuleCat.{u + 1} Λ) (𝟙 𝔰) N)]
  rfl

omit [Finite Λ] in
/-- `L(𝟙)^* ≅ 𝟭` is monoidal. -/
@[reassoc]
private lemma leftDerivedUpperStarTensorIso_id_hom_comp
    (M N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰) M N).hom ≫ (idζ M ⊗ₘ idζ N) =
      idζ (M ⊗ N) :=
  leftDerivedUpperStar_δ_comp_leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰 M N

omit [Finite Λ] in
/-- The monoidal structure of `Lδ^*` is the inverse of the tensor comparison. -/
private lemma pointDiagonal_μ_eq
    (M N : _root_.DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology
      (ModuleCat.{u + 1} Λ))) :
    μ (𝔏δ) M N = (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ)
      (Y := pullback (𝟙 𝔰) (𝟙 𝔰)) δ𝔰 M N).inv := by
  rw [← cancel_mono (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ)
      (Y := pullback (𝟙 𝔰) (𝟙 𝔰)) δ𝔰 M N).hom, Iso.inv_hom_id]
  exact Functor.Monoidal.μ_δ _ _ _

/-- The exceptional base change map along `δ` is compatible with the tensor maps, through the
monoidal structure of `Lδ^*`. -/
@[reassoc]
private lemma pointDiagonal_μ_map_tensorMap_baseChange
    (M N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    μ (𝔏δ) ((R(p₁𝔰)^![Λ]).obj M) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj N) ≫
      (𝔏δ).map (rightDerivedUpperShriekTensorMap (Λ := Λ) p₁𝔰 M N) ≫
      (rightDerivedUpperShriekBaseChangeMap Λ isPullback_pointDiagonal_fst).app (M ⊗ N) ≫
      (R(𝟙 𝔰)^![Λ]).map (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰) M N).hom =
    (rightDerivedUpperShriekBaseChangeMap Λ isPullback_pointDiagonal_fst).app M ▷ _ ≫
      _ ◁ derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ)
        isPullback_pointDiagonal_fst.flip.flip.toCommSq N ≫
      rightDerivedUpperShriekTensorMap (Λ := Λ) (𝟙 𝔰) ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj M)
        ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N) := by
  have h : (𝔏δ).map (rightDerivedUpperShriekTensorMap (Λ := Λ) p₁𝔰 M N) ≫
      (rightDerivedUpperShriekBaseChangeMap Λ isPullback_pointDiagonal_fst).app (M ⊗ N) ≫
      (R(𝟙 𝔰)^![Λ]).map (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰) M N).hom =
    (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (Y := pullback (𝟙 𝔰) (𝟙 𝔰)) δ𝔰
          ((R(p₁𝔰)^![Λ]).obj M) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj N)).hom ≫
      (rightDerivedUpperShriekBaseChangeMap Λ isPullback_pointDiagonal_fst).app M ▷ _ ≫
      _ ◁ derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ)
        isPullback_pointDiagonal_fst.flip.flip.toCommSq N ≫
      rightDerivedUpperShriekTensorMap (Λ := Λ) (𝟙 𝔰) ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj M)
        ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N) := by
    exact_by_kernel PurityTensorExchange.tensorMap_restriction Λ p₁𝔰 (𝟙 𝔰) δ𝔰 (𝟙 𝔰)
      isPullback_pointDiagonal_fst.flip M N
  rw [h, pointDiagonal_μ_eq]
  exact Iso.inv_hom_id_assoc _ _

/-- The tensor map of `Rp₁^!`, transported along `Lδ^*` and read through `Lδ^* Rp₁^! ≅ 𝟭` and
`Lδ^* Lp₁^* ≅ 𝟭`, is the identity. -/
private lemma pointDiagonal_μ_map_tensorMap
    (M N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    μ (𝔏δ) ((R(p₁𝔰)^![Λ]).obj M) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj N) ≫
        (𝔏δ).map (rightDerivedUpperShriekTensorMap (Λ := Λ) p₁𝔰 M N) ≫
        (pointDiagonalUpperShriekFstIso (M ⊗ N)).hom =
      (pointDiagonalUpperShriekFstIso M).hom ⊗ₘ
        (pointDiagonalUpperStarProjIso p₁𝔰 (pullback.diagonal_fst _) N).hom := by
  have hζR : (R(𝟙 𝔰)^![Λ]).map (idζ (M ⊗ N)) =
      (R(𝟙 𝔰)^![Λ]).map (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰) M N).hom ≫
        (R(𝟙 𝔰)^![Λ]).map (idζ M ⊗ₘ idζ N) := by
    rw [← leftDerivedUpperStarTensorIso_id_hom_comp, Functor.map_comp]
  rw [pointDiagonalUpperShriekFstIso_hom_eq (M ⊗ N), pointDiagonalUpperShriekFstIso_hom_eq M,
    ← derivedSquareUpperStarIsoInvApp_pointDiagonal_fst N, hζR]
  simp only [Category.assoc]
  simp only [pointDiagonal_μ_map_tensorMap_baseChange_assoc]
  refine whiskerRight_whiskerLeft_tensorMap_comp_eq _ _ _ _ _
    (rightDerivedUpperShriekTensorMap (Λ := Λ) (𝟙 𝔰) M N) _ _ _ _ ?_ ?_
  · exact rightDerivedUpperShriekTensorMap_naturality (𝟙 𝔰) (idζ M) (idζ N)
  · exact_mod_proofs tensorMap_id_comp_idξ 𝔰 M N

/-- The exceptional base change map of the identity square of the point, read through
`R(𝟙)^! ≅ 𝟭`. -/
@[reassoc]
private lemma baseChangeMap_point_id_comp_idξ
    (N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekBaseChangeMap Λ isPullback_point_id).app N ≫
        idξ Λ 𝔰 ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N) =
      (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map (idξ Λ 𝔰 N) :=
  rightDerivedUpperShriekBaseChangeMap_id_app_comp Λ (𝟙 𝔰) isPullback_point_id N

omit [Finite Λ] in
/-- The composition isomorphism `L(𝟙 ≫ 𝟙)^* ≅ L(𝟙)^* ⋙ L(𝟙)^*` followed by `L(𝟙)^* ≅ 𝟭` on the
outer factor is the identity. -/
private lemma leftDerivedUpperStarComp_id_id_hom_app_comp_idζ
    (N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) (𝟙 𝔰)
        (Category.comp_id _).symm).hom.app N ≫ idζ ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N) =
      𝟙 _ := by
  unfold idζ
  exact_by_kernel leftDerivedUpperStarComp_id_left_hom_app (ModuleCat.{u + 1} Λ) (𝟙 𝔰) N

/-- `leftDerivedUpperStarComp_id_id_hom_app_comp_idζ` under `R(𝟙)^!`. -/
@[reassoc]
private lemma map_leftDerivedUpperStarComp_id_id_hom_app_comp_map_idζ
    (N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(𝟙 𝔰)^![Λ]).map ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) (𝟙 𝔰)
        (Category.comp_id _).symm).hom.app N) ≫
      (R(𝟙 𝔰)^![Λ]).map (idζ ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N)) = 𝟙 _ := by
  rw [← Functor.map_comp, leftDerivedUpperStarComp_id_id_hom_app_comp_idζ,
    CategoryTheory.Functor.map_id]

omit [Finite Λ] in
/-- `L(𝟙)^* Λ ≅ Λ` is `L(𝟙)^* ≅ 𝟭` at the unit. -/
private lemma leftDerivedUpperStarUnitIso_id_hom :
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰)).hom = idζ _ := by
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ) (𝟙 𝔰)
  have := isIso_leftDerivedUpperStarOplaxMonoidal_δ (ModuleCat.{u + 1} Λ) (𝟙 𝔰)
  rw [leftDerivedUpperStarUnitIso_hom_eq_η, idζ]
  exact Functor.OplaxMonoidal.η_eq_of_δ_comp_tensorHom _
    (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰)
    (leftDerivedUpperStar_δ_comp_leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰 _ _)

omit [Finite Λ] in
/-- Transport of `leftDerivedUpperStarComp` along an equation of the composite. -/
private lemma leftDerivedUpperStarComp_hom_app_congr {T S R : Scheme.{u}} (g₁ : T ⟶ S)
    (g₂ : S ⟶ R) (g₁₂ g₁₂' : T ⟶ R) (e : g₁₂ = g₁₂') (h : g₁₂ = g₁ ≫ g₂)
    (h' : g₁₂' = g₁ ≫ g₂)
    (K : _root_.DerivedCategory (Sheaf R.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂ h).hom.app K =
      eqToHom (by rw [e]) ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g₁ g₂ g₁₂' h').hom.app K := by
  subst e
  simp

omit [Finite Λ] in
/-- `L(p₁ ≫ 𝟙)^* ≅ L(𝟙)^* ⋙ Lp₁^*`, read through `p₁ ≫ 𝟙 = p₁` and `L(𝟙)^* ≅ 𝟭`, is the
identity. -/
private lemma eqToIso_inv_comp_leftDerivedUpperStarComp_fst_id
    (K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (hK : (L((p₁𝔰 ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj K =
      (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) :
    (eqToIso hK).inv ≫ (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p₁𝔰 (𝟙 𝔰)
        (p₁𝔰 ≫ 𝟙 𝔰) rfl).hom.app K ≫ (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).map (idζ K) = 𝟙 _ := by
  rw [leftDerivedUpperStarComp_hom_app_congr p₁𝔰 (𝟙 𝔰) _ p₁𝔰 (Category.comp_id _) rfl
    (Category.comp_id _).symm, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, idζ]
  exact leftDerivedUpperStarComp_id_right_hom_app (ModuleCat.{u + 1} Λ) p₁𝔰 K

omit [Finite Λ] in
/-- `Lδ^*` is braided. -/
private lemma pointDiagonal_μ_braiding'
    (X Y : _root_.DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology
      (ModuleCat.{u + 1} Λ))) :
    μ (𝔏δ) X Y ≫ (𝔏δ).map (β_ X Y).hom = (β_ ((𝔏δ).obj X) ((𝔏δ).obj Y)).hom ≫ μ (𝔏δ) Y X := by
  exact leftDerivedUpperStar_μ_map_braiding_hom _ _ _ _

omit [Finite Λ] in
/-- `Lδ^*` carries the symmetry of the derived tensor product to the braiding. -/
private lemma pointDiagonal_μ_map_derivedTensorBraiding
    (X Y : _root_.DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology
      (ModuleCat.{u + 1} Λ))) :
    μ (𝔏δ) X Y ≫
        (𝔏δ).map (((derivedTensorBraiding (ModuleCat.{u + 1} Λ)
          (pullback (𝟙 𝔰) (𝟙 𝔰))).inv.app Y).app X) =
      (β_ ((𝔏δ).obj X) ((𝔏δ).obj Y)).hom ≫ μ (𝔏δ) Y X := by
  rw [derivedTensorBraiding_inv_app_app]
  exact pointDiagonal_μ_braiding' X Y

variable [HasInvertibleExponent Λ 𝔰]

/-- **The exceptional Künneth isomorphism on the point**: the inverse of the exceptional Künneth
isomorphism `Rp₁^! K ≅ K ⊠ ω_s` (`AlgebraicGeometry.Etale.rightDerivedUpperShriekPullbackFstIso`),
transported along `Lδ^*` and read through `Lδ^* Rp₁^! ≅ 𝟭` and `Lδ^* Lp_i^* ≅ 𝟭`, is
`K ⊗ ω_s ≅ K ⊗ Λ_s ≅ K`. -/
lemma pointDiagonal_μ_rightDerivedUpperShriekPullbackFstIso_inv :
    μ (𝔏δ) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) ≫
      (𝔏δ).map
        (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).inv ≫
      (pointDiagonalUpperShriekFstIso K).hom =
      ((pointDiagonalUpperStarProjIso p₁𝔰 (pullback.diagonal_fst _) K).hom ⊗ₘ
        (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _)
          (dualizingComplex Λ (𝟙 𝔰))).hom) ≫
        K ◁ (dualizingComplexIdIso Λ 𝔰).hom ≫ (ρ_ K).hom := by
  rw [rightDerivedUpperShriekPullbackFstIso, rightDerivedUpperShriekDerivedTensorIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv,
    Iso.app_hom, asIso_hom, Category.assoc, Functor.map_comp]
  refine μ_comp_map_comp_eq_of_tensorMap (𝔏δ) _ _ _ _ _ _ _
    (pointDiagonalUpperShriekFstIso ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _) ⊗
      (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)).hom
    (pointDiagonalUpperShriekFstIso ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _))).hom
    (pointDiagonalUpperStarProjIso p₁𝔰 (pullback.diagonal_fst _)
      ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)).hom
    ((((derivedTensor (ModuleCat.{u + 1} Λ) 𝔰).mapIso
        (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰))).app
          ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ≪≫
      derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) 𝔰
        ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ≪≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).app K).hom)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰)).hom (idζ K) _ _ _
    ?hβ ?hT ?hθ ?hB ?hC ?hφ
  case hβ =>
    exact_mod_proofs pointDiagonal_μ_map_derivedTensorBraiding (Λ := Λ) (Ω := Ω) _ _
  case hT =>
    rw [lowerShriekRightAdjointTensorMapOfDerivedTensor_eq]
    exact_mod_proofs (pointDiagonal_μ_map_tensorMap (Λ := Λ) (Ω := Ω)
      ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _)) ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj K))
  case hθ => exact pointDiagonalUpperShriekFstIso_hom_naturality _
  case hB =>
    rw [leftDerivedUpperStarUnitIso_id_hom, pointDiagonalUpperShriekFstIso_hom_eq,
      pointDiagonalUpperStarProjIso_hom_eq]
    simp only [Category.assoc]
    simp only [pointDiagonal_map_baseChangeMap_comp_baseChangeMap_assoc,
      map_leftDerivedUpperStarComp_id_id_hom_app_comp_map_idζ_assoc,
      baseChangeMap_point_id_comp_idξ_assoc, idζ_naturality]
    simp only [inv_app_eq_isoInvApp]
    rw [dualizingComplexIdIso_hom_eq_idξ]
    rfl_by_kernel
  case hC =>
    simp only [← pointDiagonalUpperStarProjIso_hom_naturality]
    simp only [← Functor.map_comp_assoc]
    simp only [eqToIso_inv_comp_leftDerivedUpperStarComp_fst_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rfl
  case hφ => rfl

end Transport

end AlgebraicGeometry.Etale
