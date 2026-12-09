/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ProperFactor.KunnethMapAgrees
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.EvaluationPushforward
import WeilConjectures.Tactic.HEqCongr
import WeilConjectures.Tactic.TransportExact

/-!
# The Künneth map of `a × a` pushed forward to the point

Let `s = Spec Ω`, `a : X ⟶ s`, `p₁, p₂` the projections of `X ×_s X`, `π₁, π₂` those of `s ×_s s`
and `q = a × a`. This file proves that the Künneth map of squares
`Lπ₁^* Ra_* K ⊗ᴸ Lπ₂^* Ra_* L ⟶ Rq_*(Lp₁^* K ⊗ᴸ Lp₂^* L)`, pushed forward along `π₁` and read
through the base change map of the square `π₂ ≫ 𝟙 = π₁ ≫ 𝟙` and the projection map of `π₁`, is
the counit of `L𝟙^* ⊣ R𝟙_*` followed by the Künneth map
`Ra_* L ⊗ᴸ Ra_* K ⟶ R(q ≫ π₁)_*(Lp₂^* L ⊗ᴸ Lp₁^* K)` of `X ×_s X` over the point. It
is the version for direct images of the Künneth step
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_kunnethMapOfSquares_comp_`
`rightDerivedLowerShriekCompIso_eq`.

## Main statements

- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_kunnethMapOfSquares_comp_`
  `rightDerivedLowerStarCompIsoOfComp_eq`: the compatibility above.

## Implementation details

Both sides are transposed along `Lh^* ⊣ Rh_*` for `h = q ≫ π₁` and brought to the form
`τ_h ≫ (u ▷ _) ≫ (_ ◁ v)`, with `τ_h` the tensor comparison of `Lh^*`, in abstract lemmas over
braided monoidal categories. The two factors `u` and `v` agree by the coherence of the composition
isomorphisms of derived pullbacks.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

attribute [local instance] _root_.DerivedCategory.braidedCategory'

-- The same instances as in
-- `WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethTracePushforward`,
-- where the main statement of this file is used.
attribute [local instance 10000] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω))
  (K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- Transposing `f ≫ Rπ(g) ≫ (Rπ Rq ≅ Rh) ≫ Rh(σ)` along `Lh ⊣ Rh`, for `Lh ≅ Lπ ⋙ Lq`. -/
private lemma map_comp_map_comp_compIso_comp_counit {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] {Lπ : 𝒜 ⥤ ℬ} {Rπ : ℬ ⥤ 𝒜} (adjπ : Lπ ⊣ Rπ) {Lq : ℬ ⥤ 𝒞} {Rq : 𝒞 ⥤ ℬ}
    (adjq : Lq ⊣ Rq) {Lh : 𝒜 ⥤ 𝒞} {Rh : 𝒞 ⥤ 𝒜} (adjh : Lh ⊣ Rh) (Cp : Lh ≅ Lπ ⋙ Lq)
    (Rc : Rq ⋙ Rπ ≅ Rh)
    (hc : ∀ M, Lh.map (Rc.hom.app M) ≫ adjh.counit.app M =
      Cp.hom.app _ ≫ Lq.map (adjπ.counit.app _) ≫ adjq.counit.app M)
    {A₀ A : 𝒜} {B : ℬ} {C D : 𝒞} (f₁ : A₀ ⟶ A) (f₂ : A ⟶ Rπ.obj B) (g : B ⟶ Rq.obj C)
    (σ : C ⟶ D) :
    Lh.map (f₁ ≫ f₂ ≫ Rπ.map g ≫ Rc.hom.app C ≫ Rh.map σ) ≫ adjh.counit.app D =
      Cp.hom.app A₀ ≫ Lq.map (Lπ.map (f₁ ≫ f₂) ≫ adjπ.counit.app B) ≫ Lq.map g ≫
        adjq.counit.app C ≫ σ := by
  have hσ : Lh.map (Rh.map σ) ≫ adjh.counit.app D = adjh.counit.app C ≫ σ :=
    adjh.counit.naturality σ
  have hg : Lπ.map (Rπ.map g) ≫ adjπ.counit.app (Rq.obj C) = adjπ.counit.app B ≫ g :=
    adjπ.counit.naturality g
  have hn : Lh.map (f₁ ≫ f₂ ≫ Rπ.map g) ≫ Cp.hom.app _ =
      Cp.hom.app A₀ ≫ Lq.map (Lπ.map (f₁ ≫ f₂ ≫ Rπ.map g)) := Cp.hom.naturality _
  have e : Lh.map (f₁ ≫ f₂ ≫ Rπ.map g ≫ Rc.hom.app C ≫ Rh.map σ) ≫ adjh.counit.app D =
      Lh.map (f₁ ≫ f₂ ≫ Rπ.map g) ≫ (Lh.map (Rc.hom.app C) ≫ adjh.counit.app C) ≫ σ := by
    simp only [Functor.map_comp, Category.assoc, hσ]
  rw [e, hc, Category.assoc, Category.assoc, reassoc_of% hn]
  congr 1
  simp only [Functor.map_comp, Category.assoc]
  rw [← Lq.map_comp_assoc (Lπ.map (Rπ.map g)), hg, Lq.map_comp_assoc]

set_option hygiene false in
local notation "𝔰" => Spec (CommRingCat.of Ω)

set_option hygiene false in
local notation "π₁" => pullback.fst (𝟙 𝔰) (𝟙 𝔰)

set_option hygiene false in
local notation "π₂" => pullback.snd (𝟙 𝔰) (𝟙 𝔰)

set_option hygiene false in
local notation "𝔸" => ModuleCat.{u + 1} Λ

/-- The base change map of the point square and the projection map of `π₁`, transposed along
`Lπ₁^* ⊣ Rπ₁_*`. -/
private lemma map_baseChange_projectionMap_comp_counit :
    (L((π₁)^*[𝔸])).map
        (((derivedTensor 𝔸 𝔰).map ((derivedBaseChangeMap 𝔸
          (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq).app
            ((R((a)_*[𝔸])).obj L))).app ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K)) ≫
        ((rightDerivedLowerStarProjectionMap 𝔸 π₁).app
          ((L((π₂)^*[𝔸])).obj ((R((a)_*[𝔸])).obj L))).app
            ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K))) ≫
      (derivedUpperStarLowerStarAdjunction 𝔸 π₁).counit.app
        (((derivedTensor 𝔸 (pullback (𝟙 𝔰) (𝟙 𝔰))).obj
          ((L((π₂)^*[𝔸])).obj ((R((a)_*[𝔸])).obj L))).obj
          ((L((π₁)^*[𝔸])).obj ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K)))) =
    ((leftDerivedUpperStarTensorComparison 𝔸 π₁).app _).app _ ≫
      ((derivedTensor 𝔸 (pullback (𝟙 𝔰) (𝟙 𝔰))).map
        ((derivedSquareUpperStarIso 𝔸
            (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq).hom.app
              ((R((𝟙 𝔰)_*[𝔸])).obj ((R((a)_*[𝔸])).obj L)) ≫
          (L((π₂)^*[𝔸])).map ((derivedUpperStarLowerStarAdjunction 𝔸 (𝟙 𝔰)).counit.app
            ((R((a)_*[𝔸])).obj L)))).app _ := by
  rw [Functor.map_comp, Category.assoc, map_rightDerivedLowerStarProjectionMap_comp_counit']
  erw [leftDerivedUpperStarTensorComparison_naturality_left_assoc]
  rw [← NatTrans.comp_app,
    ← Functor.map_comp, derivedUpperStar_map_derivedBaseChangeMap_app_counit]
  rfl

/-- The Künneth map of the squares of `a × a`, transposed along `Lq^* ⊣ Rq_*`. -/
private lemma map_kunnethMapOfSquares_comp_counit :
    (L((prodMapStructure a)^*[𝔸])).map
        (kunnethMapOfSquares 𝔸 (prodMapStructure a) (pullback.fst a a)
          (pullback.snd a a) π₁ π₂ a a (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) K L) ≫
      (derivedUpperStarLowerStarAdjunction 𝔸 (prodMapStructure a)).counit.app _ =
    ((leftDerivedUpperStarTensorComparison 𝔸 (prodMapStructure a)).app _).app _ ≫
      ((derivedTensor 𝔸 (pullback a a)).map (tensorBaseChangeCounitApp 𝔸 (prodMapStructure a)
        (pullback.fst a a) π₁ a (pullback.lift_fst _ _ _) K)).app _ ≫
      ((derivedTensor 𝔸 (pullback a a)).obj _).map (tensorBaseChangeCounitApp 𝔸
        (prodMapStructure a) (pullback.snd a a) π₂ a (pullback.lift_snd _ _ _) L) := by
  rw [← homEquiv_symm_kunnethMapOfSquares, Adjunction.homEquiv_counit]

/-- The normal form of the transposed left hand side: the tensor comparisons of `Lπ` and `Lq`,
the braidings and the morphisms in each factor are collected into the tensor comparison of `Lh`
followed by one morphism in each factor. -/
private lemma comp_map_comp_braiding_eq {𝒮 𝒯 𝒰 : Type*} [Category* 𝒮] [Category* 𝒯]
    [Category* 𝒰] [MonoidalCategory 𝒮] [MonoidalCategory 𝒯] [MonoidalCategory 𝒰]
    [BraidedCategory 𝒯] [BraidedCategory 𝒰] {Lπ : 𝒮 ⥤ 𝒯} {Lq : 𝒯 ⥤ 𝒰} {Lh : 𝒮 ⥤ 𝒰}
    (τπ : ∀ X Y : 𝒮, Lπ.obj (X ⊗ Y) ⟶ Lπ.obj X ⊗ Lπ.obj Y)
    (τq : ∀ X Y : 𝒯, Lq.obj (X ⊗ Y) ⟶ Lq.obj X ⊗ Lq.obj Y)
    (τh : ∀ X Y : 𝒮, Lh.obj (X ⊗ Y) ⟶ Lh.obj X ⊗ Lh.obj Y)
    (c : ∀ X : 𝒮, Lh.obj X ⟶ Lq.obj (Lπ.obj X))
    (hτl : ∀ {X X' : 𝒯} (f : X ⟶ X') (Y : 𝒯), Lq.map (f ▷ Y) ≫ τq X' Y = τq X Y ≫ Lq.map f ▷ _)
    (hτr : ∀ (X : 𝒯) {Y Y' : 𝒯} (g : Y ⟶ Y'), Lq.map (X ◁ g) ≫ τq X Y' = τq X Y ≫ _ ◁ Lq.map g)
    (hτβ : ∀ X Y : 𝒯, Lq.map (β_ X Y).hom ≫ τq Y X = τq X Y ≫ (β_ _ _).hom)
    {A B : 𝒮} (hc : c (A ⊗ B) ≫ Lq.map (τπ A B) ≫ τq _ _ = τh A B ≫ c A ▷ _ ≫ _ ◁ c B)
    {U V₁ V : 𝒯} {P₁ P₁' P₁'' P₂ : 𝒰} (Φ : Lπ.obj A ⟶ U) (c₁ : Lπ.obj B ⟶ V₁) (c₂ : V₁ ⟶ V)
    (T₁ : Lq.obj V ⟶ P₁) (T₂ : Lq.obj U ⟶ P₂) (e : P₁ ⟶ P₁') (e' : P₁' ⟶ P₁'') :
    c (A ⊗ B) ≫ Lq.map (τπ A B ≫ Φ ▷ Lπ.obj B) ≫
        Lq.map (U ◁ c₁ ≫ U ◁ c₂ ≫ (β_ U V).hom) ≫ τq V U ≫ T₁ ▷ Lq.obj U ≫ P₁ ◁ T₂ ≫
        (β_ P₂ P₁).inv ≫ P₂ ◁ e ≫ P₂ ◁ e' =
      τh A B ≫ (c A ≫ Lq.map Φ ≫ T₂) ▷ _ ≫ _ ◁ (c B ≫ Lq.map c₁ ≫ Lq.map c₂ ≫ T₁ ≫ e ≫ e') := by
  have h₁ : Lq.map (U ◁ c₁ ≫ U ◁ c₂ ≫ (β_ U V).hom) ≫ τq V U =
      τq U (Lπ.obj B) ≫ _ ◁ Lq.map c₁ ≫ _ ◁ Lq.map c₂ ≫ (β_ _ _).hom := by
    simp only [Functor.map_comp, Category.assoc, hτβ, reassoc_of% (hτr U c₂),
      reassoc_of% (hτr U c₁)]
  have h₂ : Lq.map (τπ A B ≫ Φ ▷ Lπ.obj B) ≫ τq U (Lπ.obj B) =
      Lq.map (τπ A B) ≫ τq _ _ ≫ Lq.map Φ ▷ _ := by
    rw [Functor.map_comp, Category.assoc, hτl]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% hc]
  refine congrArg (τh A B ≫ ·) ?_
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine congrArg (c A ▷ _ ≫ ·) ?_
  rw [whisker_exchange_assoc]
  refine congrArg (Lq.map Φ ▷ _ ≫ ·) ?_
  rw [← BraidedCategory.braiding_naturality_right_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The normal form of the transposed right hand side: a morphism in each variable, followed by
the composition isomorphism `Lh ≅ La ⋙ Lp`, the tensor comparisons of `La` and `Lp` and a
morphism in each factor, is the tensor comparison of `Lh` followed by one morphism in each
factor. -/
private lemma map_comp_compIso_comp_tensorComparison_eq {𝒮 𝒳 𝒰 : Type*} [Category* 𝒮]
    [Category* 𝒳] [Category* 𝒰] [MonoidalCategory 𝒮] [MonoidalCategory 𝒳] [MonoidalCategory 𝒰]
    {La : 𝒮 ⥤ 𝒳} {Lp : 𝒳 ⥤ 𝒰} {Lh : 𝒮 ⥤ 𝒰} (Cp : Lh ≅ La ⋙ Lp)
    (τa : ∀ X Y : 𝒮, La.obj (X ⊗ Y) ⟶ La.obj X ⊗ La.obj Y)
    (τp : ∀ X Y : 𝒳, Lp.obj (X ⊗ Y) ⟶ Lp.obj X ⊗ Lp.obj Y)
    (τh : ∀ X Y : 𝒮, Lh.obj (X ⊗ Y) ⟶ Lh.obj X ⊗ Lh.obj Y)
    (hal : ∀ {X X' : 𝒮} (f : X ⟶ X') (Y : 𝒮), La.map (f ▷ Y) ≫ τa X' Y = τa X Y ≫ La.map f ▷ _)
    (har : ∀ (X : 𝒮) {Y Y' : 𝒮} (g : Y ⟶ Y'), La.map (X ◁ g) ≫ τa X Y' = τa X Y ≫ _ ◁ La.map g)
    (hpl : ∀ {X X' : 𝒳} (f : X ⟶ X') (Y : 𝒳), Lp.map (f ▷ Y) ≫ τp X' Y = τp X Y ≫ Lp.map f ▷ _)
    (hpr : ∀ (X : 𝒳) {Y Y' : 𝒳} (g : Y ⟶ Y'), Lp.map (X ◁ g) ≫ τp X Y' = τp X Y ≫ _ ◁ Lp.map g)
    {X X' Y Y' : 𝒮}
    (hc : Cp.hom.app (X ⊗ Y) ≫ Lp.map (τa X Y) ≫ τp _ _ =
      τh X Y ≫ Cp.hom.app X ▷ _ ≫ _ ◁ Cp.hom.app Y)
    {U V : 𝒰} (f : X ⟶ X') (g : Y ⟶ Y') (u : Lp.obj (La.obj X') ⟶ U)
    (v : Lp.obj (La.obj Y') ⟶ V) :
    Lh.map (f ▷ Y ≫ X' ◁ g) ≫ Cp.hom.app _ ≫ Lp.map (τa X' Y') ≫ τp _ _ ≫ u ▷ _ ≫ _ ◁ v =
      τh X Y ≫ (Cp.hom.app X ≫ Lp.map (La.map f) ≫ u) ▷ _ ≫
        _ ◁ (Cp.hom.app Y ≫ Lp.map (La.map g) ≫ v) := by
  have hn : Lh.map (f ▷ Y ≫ X' ◁ g) ≫ Cp.hom.app _ =
      Cp.hom.app _ ≫ Lp.map (La.map (f ▷ Y ≫ X' ◁ g)) := Cp.hom.naturality _
  have ha : La.map (f ▷ Y ≫ X' ◁ g) ≫ τa X' Y' = τa X Y ≫ La.map f ▷ _ ≫ _ ◁ La.map g := by
    rw [Functor.map_comp, Category.assoc, har, reassoc_of% (hal f Y)]
  have hp : Lp.map (La.map f ▷ La.obj Y ≫ La.obj X' ◁ La.map g) ≫ τp _ _ =
      τp _ _ ≫ Lp.map (La.map f) ▷ _ ≫ _ ◁ Lp.map (La.map g) := by
    rw [Functor.map_comp, Category.assoc, hpr, reassoc_of% (hpl (La.map f) (La.obj Y))]
  rw [reassoc_of% hn, ← Lp.map_comp_assoc, ha, Lp.map_comp_assoc, reassoc_of% hp,
    reassoc_of% hc]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine congrArg (τh X Y ≫ Cp.hom.app X ▷ _ ≫ ·) ?_
  simp only [whisker_exchange_assoc]

/-- The assembly of the Künneth step over the point: both sides are transposed along `Lh ⊣ Rh`
and brought to the normal form `τh ≫ (- ▷ -) ≫ (- ◁ -)`. -/
private lemma comp_map_comp_compIso_eq_of_counit {𝒮 𝒯 𝒰 𝒳 : Type*} [Category* 𝒮]
    [Category* 𝒯] [Category* 𝒰] [Category* 𝒳] [MonoidalCategory 𝒮] [MonoidalCategory 𝒯]
    [MonoidalCategory 𝒰] [MonoidalCategory 𝒳] [BraidedCategory 𝒯] [BraidedCategory 𝒰]
    {Lπ : 𝒮 ⥤ 𝒯} {Rπ : 𝒯 ⥤ 𝒮} (adjπ : Lπ ⊣ Rπ) {Lq : 𝒯 ⥤ 𝒰} {Rq : 𝒰 ⥤ 𝒯} (adjq : Lq ⊣ Rq)
    {Lh : 𝒮 ⥤ 𝒰} {Rh : 𝒰 ⥤ 𝒮} (adjh : Lh ⊣ Rh) {La : 𝒮 ⥤ 𝒳} {Lp : 𝒳 ⥤ 𝒰}
    (Cp : Lh ≅ Lπ ⋙ Lq) (Rc : Rq ⋙ Rπ ≅ Rh) (Cpa : Lh ≅ La ⋙ Lp)
    (hc : ∀ M, Lh.map (Rc.hom.app M) ≫ adjh.counit.app M =
      Cp.hom.app _ ≫ Lq.map (adjπ.counit.app _) ≫ adjq.counit.app M)
    (τπ : ∀ X Y : 𝒮, Lπ.obj (X ⊗ Y) ⟶ Lπ.obj X ⊗ Lπ.obj Y)
    (τq : ∀ X Y : 𝒯, Lq.obj (X ⊗ Y) ⟶ Lq.obj X ⊗ Lq.obj Y)
    (τh : ∀ X Y : 𝒮, Lh.obj (X ⊗ Y) ⟶ Lh.obj X ⊗ Lh.obj Y)
    (τa : ∀ X Y : 𝒮, La.obj (X ⊗ Y) ⟶ La.obj X ⊗ La.obj Y)
    (τp : ∀ X Y : 𝒳, Lp.obj (X ⊗ Y) ⟶ Lp.obj X ⊗ Lp.obj Y)
    (hτl : ∀ {X X' : 𝒯} (f : X ⟶ X') (Y : 𝒯), Lq.map (f ▷ Y) ≫ τq X' Y = τq X Y ≫ Lq.map f ▷ _)
    (hτr : ∀ (X : 𝒯) {Y Y' : 𝒯} (g : Y ⟶ Y'), Lq.map (X ◁ g) ≫ τq X Y' = τq X Y ≫ _ ◁ Lq.map g)
    (hτβ : ∀ X Y : 𝒯, Lq.map (β_ X Y).hom ≫ τq Y X = τq X Y ≫ (β_ _ _).hom)
    (hal : ∀ {X X' : 𝒮} (f : X ⟶ X') (Y : 𝒮), La.map (f ▷ Y) ≫ τa X' Y = τa X Y ≫ La.map f ▷ _)
    (har : ∀ (X : 𝒮) {Y Y' : 𝒮} (g : Y ⟶ Y'), La.map (X ◁ g) ≫ τa X Y' = τa X Y ≫ _ ◁ La.map g)
    (hpl : ∀ {X X' : 𝒳} (f : X ⟶ X') (Y : 𝒳), Lp.map (f ▷ Y) ≫ τp X' Y = τp X Y ≫ Lp.map f ▷ _)
    (hpr : ∀ (X : 𝒳) {Y Y' : 𝒳} (g : Y ⟶ Y'), Lp.map (X ◁ g) ≫ τp X Y' = τp X Y ≫ _ ◁ Lp.map g)
    {A B A' B' : 𝒮} {A₁ : 𝒮} {U V₁ V : 𝒯} {P₁ P₁' P₁'' P₂ : 𝒰}
    (hcq : Cp.hom.app (A ⊗ B) ≫ Lq.map (τπ A B) ≫ τq _ _ =
      τh A B ≫ Cp.hom.app A ▷ _ ≫ _ ◁ Cp.hom.app B)
    (hca : Cpa.hom.app (A ⊗ B) ≫ Lp.map (τa A B) ≫ τp _ _ =
      τh A B ≫ Cpa.hom.app A ▷ _ ≫ _ ◁ Cpa.hom.app B)
    (f₁ : A ⊗ B ⟶ A₁) (f₂ : A₁ ⟶ Rπ.obj (U ⊗ Lπ.obj B)) (Φ : Lπ.obj A ⟶ U)
    (hA : Lπ.map (f₁ ≫ f₂) ≫ adjπ.counit.app _ = τπ A B ≫ Φ ▷ Lπ.obj B)
    (c₁ : Lπ.obj B ⟶ V₁) (c₂ : V₁ ⟶ V) (k : V ⊗ U ⟶ Rq.obj (P₁ ⊗ P₂))
    (T₁ : Lq.obj V ⟶ P₁) (T₂ : Lq.obj U ⟶ P₂)
    (hB : Lq.map k ≫ adjq.counit.app _ = τq V U ≫ T₁ ▷ _ ≫ _ ◁ T₂)
    (e : P₁ ⟶ P₁') (e' : P₁' ⟶ P₁'') (f : A ⟶ A') (g : B ⟶ B')
    (KM : A' ⊗ B' ⟶ Rh.obj (P₂ ⊗ P₁'')) (u : Lp.obj (La.obj A') ⟶ P₂)
    (v : Lp.obj (La.obj B') ⟶ P₁'')
    (hKM : Lh.map KM ≫ adjh.counit.app _ =
      Cpa.hom.app _ ≫ Lp.map (τa A' B') ≫ τp _ _ ≫ u ▷ _ ≫ _ ◁ v)
    (hL : Cp.hom.app A ≫ Lq.map Φ ≫ T₂ = Cpa.hom.app A ≫ Lp.map (La.map f) ≫ u)
    (hK : Cp.hom.app B ≫ Lq.map c₁ ≫ Lq.map c₂ ≫ T₁ ≫ e ≫ e' =
      Cpa.hom.app B ≫ Lp.map (La.map g) ≫ v)
    (LHS : A ⊗ B ⟶ Rh.obj (P₂ ⊗ P₁'')) (RHS : A ⊗ B ⟶ Rh.obj (P₂ ⊗ P₁''))
    (hLHS : LHS = f₁ ≫ f₂ ≫ Rπ.map (U ◁ c₁ ≫ U ◁ c₂ ≫ (β_ U V).hom ≫ k) ≫ Rc.hom.app _ ≫
        Rh.map ((β_ P₂ P₁).inv ≫ P₂ ◁ e ≫ P₂ ◁ e'))
    (hRHS : RHS = f ▷ B ≫ A' ◁ g ≫ KM) :
    LHS = RHS := by
  subst hLHS hRHS
  apply (adjh.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit]
  have hR : Lh.map (f ▷ B ≫ A' ◁ g ≫ KM) ≫ adjh.counit.app _ =
      Lh.map (f ▷ B ≫ A' ◁ g) ≫ Cpa.hom.app _ ≫ Lp.map (τa A' B') ≫ τp _ _ ≫ u ▷ _ ≫ _ ◁ v := by
    rw [← hKM, ← Category.assoc (f ▷ B), Functor.map_comp, Category.assoc]
  rw [map_comp_map_comp_compIso_comp_counit adjπ adjq adjh Cp Rc hc, hA, hR,
    map_comp_compIso_comp_tensorComparison_eq Cpa τa τp τh hal har hpl hpr hca, ← hL, ← hK]
  have h₂ := comp_map_comp_braiding_eq τπ τq τh (fun X ↦ Cp.hom.app X) hτl hτr hτβ hcq Φ c₁ c₂
    T₁ T₂ e e'
  simp only [Functor.map_comp, Category.assoc] at h₂ ⊢
  rw [reassoc_of% hB]
  exact h₂

/-- The square isomorphism of the derived pullbacks of the square `ρ₂ ≫ 𝟙 = ρ₁ ≫ 𝟙`, pulled back
along `q`, through the composition isomorphisms of `q ≫ ρ₁ = q ≫ ρ₂ = p ≫ a`. -/
private lemma leftDerivedUpperStarComp_hom_app_map_derivedSquareUpperStarIso_hom_app
    {P T S Y : Scheme.{u}}
    (q : P ⟶ T) (ρ₁ ρ₂ : T ⟶ S) (p : P ⟶ Y) (b : Y ⟶ S) (sq : CommSq ρ₂ ρ₁ (𝟙 S) (𝟙 S))
    (h₂ : q ≫ ρ₂ = p ≫ b) (h₁ : q ≫ ρ₁ = p ≫ b)
    (Z : DerivedCategory (Sheaf S.smallEtaleTopology 𝔸)) :
    (leftDerivedUpperStarComp 𝔸 q ρ₁ (q ≫ ρ₁) rfl).hom.app ((L((𝟙 S)^*[𝔸])).obj Z) ≫
        (L((q)^*[𝔸])).map ((derivedSquareUpperStarIso 𝔸 sq).hom.app Z) ≫
        (leftDerivedUpperStarComp 𝔸 q ρ₂ (q ≫ ρ₂) rfl).inv.app ((L((𝟙 S)^*[𝔸])).obj Z) ≫
        (leftDerivedUpperStarComp 𝔸 p b (q ≫ ρ₂) h₂).hom.app ((L((𝟙 S)^*[𝔸])).obj Z) =
      (leftDerivedUpperStarComp 𝔸 p b (q ≫ ρ₁) h₁).hom.app ((L((𝟙 S)^*[𝔸])).obj Z) := by
  have hπ : ρ₂ = ρ₁ ≫ 𝟙 S := by simpa using sq.w
  rw [← cancel_mono ((L((p)^*[𝔸])).map ((L((b)^*[𝔸])).map
    ((leftDerivedUpperStarId 𝔸 S).hom.app Z)))]
  have n₁ : (leftDerivedUpperStarComp 𝔸 p b (q ≫ ρ₂) h₂).hom.app ((L((𝟙 S)^*[𝔸])).obj Z) ≫
      (L((p)^*[𝔸])).map ((L((b)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 S).hom.app Z)) =
      (L((q ≫ ρ₂)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 S).hom.app Z) ≫
        (leftDerivedUpperStarComp 𝔸 p b (q ≫ ρ₂) h₂).hom.app Z :=
    ((leftDerivedUpperStarComp 𝔸 p b (q ≫ ρ₂) h₂).hom.naturality _).symm
  have n₂ : (leftDerivedUpperStarComp 𝔸 q ρ₂ (q ≫ ρ₂) rfl).inv.app ((L((𝟙 S)^*[𝔸])).obj Z) ≫
      (L((q ≫ ρ₂)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 S).hom.app Z) =
      (L((q)^*[𝔸])).map ((L((ρ₂)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 S).hom.app Z)) ≫
        (leftDerivedUpperStarComp 𝔸 q ρ₂ (q ≫ ρ₂) rfl).inv.app Z :=
    ((leftDerivedUpperStarComp 𝔸 q ρ₂ (q ≫ ρ₂) rfl).inv.naturality _).symm
  have n₃ : (derivedSquareUpperStarIso 𝔸 sq).hom.app Z ≫
      (L((ρ₂)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 S).hom.app Z) =
      (leftDerivedUpperStarComp 𝔸 ρ₁ (𝟙 S) ρ₂ hπ).inv.app Z := by
    rw [derivedSquareUpperStarIso_hom_app_eq 𝔸 sq ρ₂ (Category.comp_id ρ₂).symm, Category.assoc,
      leftDerivedUpperStarComp_id_right_hom_app, Category.comp_id]
  have n₄ := leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarComp_inv_app 𝔸 q ρ₁ (𝟙 S)
    (q ≫ ρ₁) ρ₂ (q ≫ ρ₂) rfl hπ (by rw [hπ, Category.comp_id, Category.comp_id]) Z
  have n₅ := leftDerivedUpperStarComp_inv_app_comp_hom_app_congr 𝔸 (q ≫ ρ₁) (𝟙 S) p b
    (q ≫ ρ₂) (q ≫ ρ₁) (by rw [hπ, Category.comp_id, Category.comp_id]) h₂ (Category.comp_id _).symm
    h₁ Z
  have n₆ : (leftDerivedUpperStarComp 𝔸 (q ≫ ρ₁) (𝟙 S) (q ≫ ρ₁)
      (Category.comp_id _).symm).inv.app Z =
      (L((q ≫ ρ₁)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 S).hom.app Z) := by
    rw [← cancel_epi ((leftDerivedUpperStarComp 𝔸 (q ≫ ρ₁) (𝟙 S) (q ≫ ρ₁)
      (Category.comp_id _).symm).hom.app Z), Iso.hom_inv_id_app,
      leftDerivedUpperStarComp_id_right_hom_app]
  have n₇ : (leftDerivedUpperStarComp 𝔸 p b (q ≫ ρ₁) h₁).hom.app ((L((𝟙 S)^*[𝔸])).obj Z) ≫
      (L((p)^*[𝔸])).map ((L((b)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 S).hom.app Z)) =
      (L((q ≫ ρ₁)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 S).hom.app Z) ≫
        (leftDerivedUpperStarComp 𝔸 p b (q ≫ ρ₁) h₁).hom.app Z :=
    ((leftDerivedUpperStarComp 𝔸 p b (q ≫ ρ₁) h₁).hom.naturality _).symm
  simp only [Category.assoc]
  rw [n₁, reassoc_of% n₂, ← Functor.map_comp_assoc, n₃, reassoc_of% n₄, Iso.hom_inv_id_app_assoc,
    n₅, n₆, n₇]

/-- The composition isomorphism `L(f ≫ 𝟙)^* ≅ L𝟙^* ⋙ Lf^*`, read through `L(f ≫ 𝟙)^* = Lf^*`, is
`Lf^*` of `L𝟙^* ≅ 𝟭`. -/
lemma leftDerivedUpperStarComp_id_inv_app_comp_eqToHom {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (N : DerivedCategory (Sheaf Z.smallEtaleTopology 𝔸))
    (h : (L((f ≫ 𝟙 Z)^*[𝔸])).obj N = (L((f)^*[𝔸])).obj N) :
    (leftDerivedUpperStarComp 𝔸 f (𝟙 Z)).inv.app N ≫ eqToHom h =
      (L((f)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 Z).hom.app N) := by
  have key : ∀ (c : Y ⟶ Z) (hc : c = f ≫ 𝟙 Z) (h' : (L((c)^*[𝔸])).obj N = (L((f)^*[𝔸])).obj N)
      (hf : f = f ≫ 𝟙 Z),
      (leftDerivedUpperStarComp 𝔸 f (𝟙 Z) c hc).inv.app N ≫ eqToHom h' =
        (leftDerivedUpperStarComp 𝔸 f (𝟙 Z) f hf).inv.app N := by
    intro c hc h' hf
    obtain rfl : c = f := hc.trans hf.symm
    simp
  rw [key _ rfl h (Category.comp_id f).symm, ← cancel_epi ((leftDerivedUpperStarComp 𝔸 f (𝟙 Z) f
    (Category.comp_id f).symm).hom.app N), Iso.hom_inv_id_app,
    leftDerivedUpperStarComp_id_right_hom_app]

/-- `L(f ≫ 𝟙)^* = Lf^*` followed by the composition isomorphism `L(f ≫ 𝟙)^* ≅ L𝟙^* ⋙ Lf^*` is
`Lf^*` of `𝟭 ≅ L𝟙^*`. -/
lemma eqToHom_comp_leftDerivedUpperStarComp_id_hom_app {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (N : DerivedCategory (Sheaf Z.smallEtaleTopology 𝔸))
    (h : (L((f)^*[𝔸])).obj N = (L((f ≫ 𝟙 Z)^*[𝔸])).obj N) :
    eqToHom h ≫ (leftDerivedUpperStarComp 𝔸 f (𝟙 Z)).hom.app N =
      (L((f)^*[𝔸])).map ((leftDerivedUpperStarId 𝔸 Z).inv.app N) := by
  have key : ∀ (c : Y ⟶ Z) (hc : c = f ≫ 𝟙 Z) (h' : (L((f)^*[𝔸])).obj N = (L((c)^*[𝔸])).obj N)
      (hf : f = f ≫ 𝟙 Z),
      eqToHom h' ≫ (leftDerivedUpperStarComp 𝔸 f (𝟙 Z) c hc).hom.app N =
        (leftDerivedUpperStarComp 𝔸 f (𝟙 Z) f hf).hom.app N := by
    intro c hc h' hf
    obtain rfl : c = f := hc.trans hf.symm
    simp
  rw [key _ rfl h (Category.comp_id f).symm, ← cancel_mono ((L((f)^*[𝔸])).map
    ((leftDerivedUpperStarId 𝔸 Z).hom.app N)), leftDerivedUpperStarComp_id_right_hom_app,
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

/-- The first factor of the transposed Künneth step: the counit of `L𝟙^* ⊣ R𝟙_*` and the counit
of `La^* ⊣ Ra_*`, read through the two factorizations `q ≫ π₂ = p₂ ≫ a` and `q ≫ π₁ = p₂ ≫ a`. -/
private lemma compIso_hom_app_comp_map_comp_tensorBaseChangeCounitApp_snd
    (h₁ : prodMapStructure a ≫ π₁ = pullback.snd a a ≫ a) :
    (leftDerivedUpperStarComp 𝔸 (prodMapStructure a) π₁ _ rfl).hom.app
        ((L((𝟙 𝔰)^*[𝔸])).obj ((R((𝟙 𝔰)_*[𝔸])).obj ((R((a)_*[𝔸])).obj L))) ≫
      (L((prodMapStructure a)^*[𝔸])).map
        ((derivedSquareUpperStarIso 𝔸
            (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq).hom.app
              ((R((𝟙 𝔰)_*[𝔸])).obj ((R((a)_*[𝔸])).obj L)) ≫
          (L((π₂)^*[𝔸])).map ((derivedUpperStarLowerStarAdjunction 𝔸 (𝟙 𝔰)).counit.app
            ((R((a)_*[𝔸])).obj L))) ≫
      tensorBaseChangeCounitApp 𝔸 (prodMapStructure a) (pullback.snd a a) π₂ a
        (pullback.lift_snd _ _ _) L =
    (leftDerivedUpperStarComp 𝔸 (pullback.snd a a) a _ h₁).hom.app
        ((L((𝟙 𝔰)^*[𝔸])).obj ((R((𝟙 𝔰)_*[𝔸])).obj ((R((a)_*[𝔸])).obj L))) ≫
      (L((pullback.snd a a)^*[𝔸])).map ((L((a)^*[𝔸])).map
        ((derivedUpperStarLowerStarAdjunction 𝔸 (𝟙 𝔰)).counit.app ((R((a)_*[𝔸])).obj L))) ≫
      (L((pullback.snd a a)^*[𝔸])).map
        ((derivedUpperStarLowerStarAdjunction 𝔸 a).counit.app L) := by
  have I := leftDerivedUpperStarComp_hom_app_map_derivedSquareUpperStarIso_hom_app
    (prodMapStructure a) π₁ π₂ (pullback.snd a a) a
    (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq (pullback.lift_snd _ _ _) h₁
    ((R((𝟙 𝔰)_*[𝔸])).obj ((R((a)_*[𝔸])).obj L))
  have n₁ := (leftDerivedUpperStarComp 𝔸 (prodMapStructure a) π₂ _ rfl).inv.naturality
    ((derivedUpperStarLowerStarAdjunction 𝔸 (𝟙 𝔰)).counit.app ((R((a)_*[𝔸])).obj L))
  have n₂ := (leftDerivedUpperStarComp 𝔸 (pullback.snd a a) a (prodMapStructure a ≫ π₂)
    (pullback.lift_snd _ _ _)).hom.naturality
    ((derivedUpperStarLowerStarAdjunction 𝔸 (𝟙 𝔰)).counit.app ((R((a)_*[𝔸])).obj L))
  simp only [Functor.comp_map] at n₁ n₂
  rw [tensorBaseChangeCounitApp, Functor.map_comp, Category.assoc,
    reassoc_of% n₁, reassoc_of% n₂, reassoc_of% I]

/-- The second factor of the transposed Künneth step: `L𝟙^* ≅ 𝟭` on both sides and the counit of
`La^* ⊣ Ra_*`, read through the factorizations `q ≫ π₁ = p₁ ≫ a` and `q ≫ π₁ = p₂ ≫ a`. -/
private lemma compIso_hom_app_comp_map_comp_tensorBaseChangeCounitApp_fst
    (h₁ : prodMapStructure a ≫ π₁ = pullback.snd a a ≫ a)
    (h₁' : prodMapStructure a ≫ π₁ = pullback.fst a a ≫ a) :
    (leftDerivedUpperStarComp 𝔸 (prodMapStructure a) π₁ _ rfl).hom.app
        ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K)) ≫
      (L((prodMapStructure a)^*[𝔸])).map
        ((leftDerivedUpperStarComp 𝔸 π₁ (𝟙 𝔰)).inv.app ((R((a)_*[𝔸])).obj K)) ≫
      (L((prodMapStructure a)^*[𝔸])).map (eqToHom (by rw [Category.comp_id])) ≫
      tensorBaseChangeCounitApp 𝔸 (prodMapStructure a) (pullback.fst a a) π₁ a
        (pullback.lift_fst _ _ _) K ≫
      eqToHom (by rw [Category.comp_id]) ≫
      (leftDerivedUpperStarComp 𝔸 (pullback.fst a a) (𝟙 X)).hom.app K =
    (leftDerivedUpperStarComp 𝔸 (pullback.snd a a) a _ h₁).hom.app
        ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K)) ≫
      (L((pullback.snd a a)^*[𝔸])).map ((L((a)^*[𝔸])).map
        ((leftDerivedUpperStarId 𝔸 𝔰).hom.app ((R((a)_*[𝔸])).obj K) ≫
          (R((a)_*[𝔸])).map ((leftDerivedUpperStarId 𝔸 X).inv.app K))) ≫
      (leftDerivedUpperStarComp 𝔸 (pullback.snd a a) a _ h₁).inv.app
        ((R((a)_*[𝔸])).obj ((L((𝟙 X)^*[𝔸])).obj K)) ≫
      (leftDerivedUpperStarComp 𝔸 (pullback.fst a a) a _ h₁').hom.app
        ((R((a)_*[𝔸])).obj ((L((𝟙 X)^*[𝔸])).obj K)) ≫
      (L((pullback.fst a a)^*[𝔸])).map
        ((derivedUpperStarLowerStarAdjunction 𝔸 a).counit.app ((L((𝟙 X)^*[𝔸])).obj K)) := by
  have nq := (leftDerivedUpperStarComp 𝔸 (prodMapStructure a) π₁ _ rfl).hom.naturality
    ((leftDerivedUpperStarId 𝔸 𝔰).hom.app ((R((a)_*[𝔸])).obj K))
  have na := (leftDerivedUpperStarComp 𝔸 (pullback.snd a a) a _ h₁).hom.naturality
    ((leftDerivedUpperStarId 𝔸 𝔰).hom.app ((R((a)_*[𝔸])).obj K) ≫
      (R((a)_*[𝔸])).map ((leftDerivedUpperStarId 𝔸 X).inv.app K))
  have nf := (leftDerivedUpperStarComp 𝔸 (pullback.fst a a) a _ h₁').hom.naturality
    ((R((a)_*[𝔸])).map ((leftDerivedUpperStarId 𝔸 X).inv.app K))
  have ne := (derivedUpperStarLowerStarAdjunction 𝔸 a).counit.naturality
    ((leftDerivedUpperStarId 𝔸 X).inv.app K)
  simp only [Functor.comp_map, Functor.id_map] at nq na nf ne
  rw [← Functor.map_comp_assoc, leftDerivedUpperStarComp_id_inv_app_comp_eqToHom,
    eqToHom_comp_leftDerivedUpperStarComp_id_hom_app, ← reassoc_of% nq, tensorBaseChangeCounitApp]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_app_assoc, ← reassoc_of% na, Iso.hom_inv_id_app_assoc, Functor.map_comp_assoc,
    reassoc_of% nf]
  have ne' := congrArg (L((pullback.fst a a)^*[𝔸])).map ne
  simp only [Functor.map_comp] at ne'
  exact congrArg (fun t ↦ _ ≫ _ ≫ t) ne'.symm

/-- **The Künneth map of `a × a` pushed forward to the point**: the base change map of the square
`π₂ ≫ 𝟙 = π₁ ≫ 𝟙` and the projection map of `π₁`, followed by `Rπ₁_*` of the Künneth map of
squares `Ra_* K ⊠ Ra_* L ⟶ R(a × a)_*(K ⊠ L)` and `Rπ₁_* R(a × a)_* ≅ R(p₁ ≫ a)_*`, is the counit
of `L𝟙^* ⊣ R𝟙_*` and `L𝟙^* ≅ 𝟭` followed by the Künneth map `Ra_* L ⊗ᴸ Ra_* K ⟶
R(p₁ ≫ a)_*(Lp₂^* L ⊗ᴸ Lp₁^* K)` of `X ×_s X` over the point. -/
theorem map_kunnethMapOfSquares_comp_rightDerivedLowerStarCompIsoOfComp_eq :
    ((derivedTensor 𝔸 𝔰).map ((derivedBaseChangeMap 𝔸
        (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq).app
          ((R((a)_*[𝔸])).obj L))).app ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K)) ≫
      ((rightDerivedLowerStarProjectionMap 𝔸 π₁).app
        ((L((π₂)^*[𝔸])).obj ((R((a)_*[𝔸])).obj L))).app
          ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K)) ≫
      (R((π₁)_*[𝔸])).map
        (((derivedTensor 𝔸 (pullback (𝟙 𝔰) (𝟙 𝔰))).obj _).map
            ((leftDerivedUpperStarComp 𝔸 π₁ (𝟙 𝔰)).inv.app ((R((a)_*[𝔸])).obj K)) ≫
          ((derivedTensor 𝔸 (pullback (𝟙 𝔰) (𝟙 𝔰))).obj _).map
            (eqToHom (by rw [Category.comp_id])) ≫
          (((derivedTensorBraiding 𝔸 (pullback (𝟙 𝔰) (𝟙 𝔰))).app _).app _).hom ≫
          kunnethMapOfSquares 𝔸 (prodMapStructure a) (pullback.fst a a)
            (pullback.snd a a) π₁ π₂ a a (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) K L) ≫
      (rightDerivedLowerStarCompIsoOfComp 𝔸 (prodMapStructure a) π₁ _ rfl).hom.app _ ≫
      (R((prodMapStructure a ≫ π₁)_*[𝔸])).map
        ((((derivedTensorBraiding 𝔸 (pullback a a)).app _).app _).inv ≫
          ((derivedTensor 𝔸 (pullback a a)).obj _).map (eqToHom (by rw [Category.comp_id])) ≫
          ((derivedTensor 𝔸 (pullback a a)).obj _).map
            ((leftDerivedUpperStarComp 𝔸 (pullback.fst a a) (𝟙 X)).hom.app K)) =
    ((derivedTensor 𝔸 𝔰).map ((derivedUpperStarLowerStarAdjunction 𝔸 (𝟙 𝔰)).counit.app
        ((R((a)_*[𝔸])).obj L))).app _ ≫
      ((derivedTensor 𝔸 𝔰).obj _).map
        ((leftDerivedUpperStarId 𝔸 𝔰).hom.app ((R((a)_*[𝔸])).obj K) ≫
          (R((a)_*[𝔸])).map ((leftDerivedUpperStarId 𝔸 X).inv.app K)) ≫
      kunnethMap 𝔸 (pullback.snd a a) (pullback.fst a a) a a (prodMapStructure a ≫ π₁)
        (by simp) (by simp) L ((L((𝟙 X)^*[𝔸])).obj K) := by
  refine comp_map_comp_compIso_eq_of_counit
    (derivedUpperStarLowerStarAdjunction 𝔸 π₁)
    (derivedUpperStarLowerStarAdjunction 𝔸 (prodMapStructure a))
    (derivedUpperStarLowerStarAdjunction 𝔸 (prodMapStructure a ≫ π₁))
    (leftDerivedUpperStarComp 𝔸 (prodMapStructure a) π₁ _ rfl)
    (rightDerivedLowerStarCompIsoOfComp 𝔸 (prodMapStructure a) π₁ _ rfl)
    (leftDerivedUpperStarComp 𝔸 (pullback.snd a a) a (prodMapStructure a ≫ π₁) (by simp))
    (map_rightDerivedLowerStarCompIsoOfComp_hom_app_comp_counit 𝔸 _ _ _ rfl)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison 𝔸 π₁).app X).app Y)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison 𝔸 (prodMapStructure a)).app X).app Y)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison 𝔸 (prodMapStructure a ≫ π₁)).app X).app Y)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison 𝔸 a).app X).app Y)
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison 𝔸 (pullback.snd a a)).app X).app Y)
    (fun f Y ↦ leftDerivedUpperStarTensorComparison_naturality_left 𝔸 _ f Y)
    (fun X _ _ g ↦ leftDerivedUpperStarTensorComparison_naturality_right 𝔸 _ X g)
    (fun X Y ↦ leftDerivedUpperStar_map_braiding_hom_comp_tensorComparison 𝔸 _ X Y)
    (fun f Y ↦ leftDerivedUpperStarTensorComparison_naturality_left 𝔸 _ f Y)
    (fun X _ _ g ↦ leftDerivedUpperStarTensorComparison_naturality_right 𝔸 _ X g)
    (fun f Y ↦ leftDerivedUpperStarTensorComparison_naturality_left 𝔸 _ f Y)
    (fun X _ _ g ↦ leftDerivedUpperStarTensorComparison_naturality_right 𝔸 _ X g)
    (leftDerivedUpperStarTensorComparison_comp_derivedTensor 𝔸 _ _ _ rfl _ _).symm
    (leftDerivedUpperStarTensorComparison_comp_derivedTensor 𝔸 _ _ _ _ _ _).symm
    (((derivedTensor 𝔸 𝔰).map ((derivedBaseChangeMap 𝔸
        (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq).app
          ((R((a)_*[𝔸])).obj L))).app ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K)))
    (((rightDerivedLowerStarProjectionMap 𝔸 π₁).app
        ((L((π₂)^*[𝔸])).obj ((R((a)_*[𝔸])).obj L))).app
          ((L((𝟙 𝔰)^*[𝔸])).obj ((R((a)_*[𝔸])).obj K)))
    ((derivedSquareUpperStarIso 𝔸
        (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq).hom.app
          ((R((𝟙 𝔰)_*[𝔸])).obj ((R((a)_*[𝔸])).obj L)) ≫
      (L((π₂)^*[𝔸])).map ((derivedUpperStarLowerStarAdjunction 𝔸 (𝟙 𝔰)).counit.app
        ((R((a)_*[𝔸])).obj L)))
    ?_
    ((leftDerivedUpperStarComp 𝔸 π₁ (𝟙 𝔰)).inv.app ((R((a)_*[𝔸])).obj K))
    (eqToHom (by rw [Category.comp_id]))
    (kunnethMapOfSquares 𝔸 (prodMapStructure a) (pullback.fst a a)
      (pullback.snd a a) π₁ π₂ a a (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) K L)
    (tensorBaseChangeCounitApp 𝔸 (prodMapStructure a) (pullback.fst a a) π₁ a
      (pullback.lift_fst _ _ _) K)
    (tensorBaseChangeCounitApp 𝔸 (prodMapStructure a) (pullback.snd a a) π₂ a
      (pullback.lift_snd _ _ _) L)
    (map_kunnethMapOfSquares_comp_counit a K L)
    (eqToHom (by rw [Category.comp_id]))
    ((leftDerivedUpperStarComp 𝔸 (pullback.fst a a) (𝟙 X)).hom.app K)
    ((derivedUpperStarLowerStarAdjunction 𝔸 (𝟙 𝔰)).counit.app ((R((a)_*[𝔸])).obj L))
    ((leftDerivedUpperStarId 𝔸 𝔰).hom.app ((R((a)_*[𝔸])).obj K) ≫
      (R((a)_*[𝔸])).map ((leftDerivedUpperStarId 𝔸 X).inv.app K))
    (kunnethMap 𝔸 (pullback.snd a a) (pullback.fst a a) a a (prodMapStructure a ≫ π₁)
        (by simp) (by simp) L ((L((𝟙 X)^*[𝔸])).obj K))
    ((L((pullback.snd a a)^*[𝔸])).map ((derivedUpperStarLowerStarAdjunction 𝔸 a).counit.app L))
    ((leftDerivedUpperStarComp 𝔸 (pullback.snd a a) a (prodMapStructure a ≫ π₁) (by simp)).inv.app
        _ ≫
      (leftDerivedUpperStarComp 𝔸 (pullback.fst a a) a (prodMapStructure a ≫ π₁) (by simp)).hom.app
        _ ≫
      (L((pullback.fst a a)^*[𝔸])).map ((derivedUpperStarLowerStarAdjunction 𝔸 a).counit.app
        ((L((𝟙 X)^*[𝔸])).obj K)))
    ?_ ?_ ?_ _ _ ?_ ?_
  · transport_exact map_baseChange_projectionMap_comp_counit a K L
  · exact ((derivedUpperStarLowerStarAdjunction 𝔸 _).homEquiv_counit _ _ _).symm.trans
      (Equiv.symm_apply_apply _ _)
  · transport_exact compIso_hom_app_comp_map_comp_tensorBaseChangeCounitApp_snd a L (by simp)
  · transport_exact compIso_hom_app_comp_map_comp_tensorBaseChangeCounitApp_fst a K (by simp)
      (by simp)
  · heq_congr
  · heq_congr

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
