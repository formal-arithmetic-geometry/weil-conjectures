/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ForgetSupportsComposition
public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineLineTrace
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Orientation
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ProjectiveLineSwapTrace
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit

/-!
# The trace map of the affine line on the zero section

Let `p : 𝔸¹_S ⟶ S` be the affine line, `s : V(t) ⟶ 𝔸¹_S` its zero section and `e = s ≫ p`, an
isomorphism. We compute the trace map `Tr_p` (`AlgebraicGeometry.Etale.affineLineTrace`) on the
Gysin map `Rs_! Λ ⟶ Λ(1)[2]` of the zero section, the orientation `pur_s`
(`AlgebraicGeometry.Etale.affineLineOrientation`) followed by the counit of `Rs_! ⊣ Rs^!`.

## Main statements

- `AlgebraicGeometry.Etale.affineLineTrace_zeroSection`: through the canonical identification
  `Λ_S ≅ Re_* Λ ≅ Re_! Λ ≅ Rp_! Rs_! Λ`, `Tr_p` sends the Gysin map of the zero section to `-1`.
- `AlgebraicGeometry.Etale.comp_gysin_eq_lineSwap_projectiveLineHyperplaneClassAux`: the class on
  `ℙ¹_S` of the zero section of the standard chart is `σ^*(-h)`.
- `AlgebraicGeometry.Etale.affineLineZeroSection_forgetSupports`: the composition isomorphism and
  the compactification `𝔸¹_S ⊆ ℙ¹_S` after forgetting supports.

## Implementation details

The identification `Λ_S ≅ Rp_! Rs_! Λ` is compared with the compactification of `p` through
the forget-supports maps (`AlgebraicGeometry.Etale.compactificationForgetSupports`), which are
compatible with the composition isomorphism and with changing the compactification. The class
with supports on `ℙ¹_S` is then the unique lift through the counit of `Ri_! ⊣ Ri^!`, and it is
determined by its restriction to the chart, where it is the Kummer boundary of the coordinate.
The proofs are split into many small lemmas: unification in these derived categories is costly.

The value `-1` in `affineLineTrace_zeroSection` comes about as follows: the class of the zero
section of `𝔸¹_S ⊆ ℙ¹_S` is `σ^* h`, whose trace is `1`
(`homEquiv_projectiveLineHyperplaneClass_lineSwap_comp_projectiveLineTrace`),
and its Kummer orientation carries the sign `-1`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] (S : Scheme.{u}) [HasInvertibleExponent Λ S]
  [hc : HasCompactification (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
    {AffineSpace.coord S (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); S) ↘ S))]

instance isIso_zeroLocusSubschemeι_comp_affineSpace :
    IsIso (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
      {AffineSpace.coord S (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); S) ↘ S)) :=
  inferInstanceAs (IsIso (AffineSpace.zeroSectionIsoZeroLocusSubscheme (ULift.{u} (Fin 1)) S
    (s := {AffineSpace.coord S (ULift.up 0)}) Set.range_unique).inv)

omit [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] [HasInvertibleExponent Λ S] in
/-- **The composition isomorphism and the compactification of the affine line, after forgetting
supports.** For the zero section `s` of `p : 𝔸¹_S ⟶ S` and `e = s ≫ p`, the composite

`R(e)_* ≅ R(e)_! ≅ Rp_! Rs_! ≅ Rq_* Dj_! Rs_! ⟶ Rp_* Rs_!`

of the forget-supports isomorphism of `e`, the composition isomorphism, the identification of
`Rp_!` with the compactification `𝔸¹_S ⊆ ℙ¹_S` and its forget-supports map is the composition
isomorphism `R(e)_* ≅ Rp_* Rs_*` followed by the inverse of the forget-supports isomorphism of `s`.
-/
theorem affineLineZeroSection_forgetSupports :
    inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
      (HasCompactification.compactification
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); S) ↘ S)))).app (constantComplex Λ _)) ≫
      (rightDerivedLowerShriekCompIso Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
        (𝔸(ULift.{u} (Fin 1); S) ↘ S)).hom.app _ ≫
      (rightDerivedLowerShriekIso Λ (sfAffineLineCompactification S)).inv.app _ ≫
      (compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (sfAffineLineCompactification S)).app _ =
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl).inv.app _ ≫
      (R((𝔸(ULift.{u} (Fin 1); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).map
        (inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
          (HasCompactification.compactification
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
            {AffineSpace.coord S (ULift.up 0)}))).app (constantComplex Λ _))) := by
  have h₂ := rightDerivedLowerShriekOfCompactificationIso_hom_app_comp_toLowerStar Λ
    (sfAffineLineCompactification S)
    (HasCompactification.compactification (𝔸(ULift.{u} (Fin 1); S) ↘ S))
    ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
      {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _))
  have h₂' : (rightDerivedLowerShriekIso Λ (sfAffineLineCompactification S)).inv.app
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)) ≫
      (compactificationForgetSupports (ModuleCat.{u + 1} Λ) (sfAffineLineCompactification S)).app
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)) =
      (compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification (𝔸(ULift.{u} (Fin 1); S) ↘ S))).app
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj
            (constantComplex Λ _)) := by
    rw [← cancel_epi ((rightDerivedLowerShriekIso Λ (sfAffineLineCompactification S)).hom.app _),
      Iso.hom_inv_id_app_assoc]
    exact h₂.symm
  have h₁ := rightDerivedLowerShriekCompIso_inv_app_comp_forgetSupports Λ
    (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
    (𝔸(ULift.{u} (Fin 1); S) ↘ S) (constantComplex Λ _)
  rw [h₂', IsIso.inv_comp_eq, ← cancel_epi ((rightDerivedLowerShriekCompIso Λ
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
      (𝔸(ULift.{u} (Fin 1); S) ↘ S)).inv.app (constantComplex Λ _)),
    Iso.inv_hom_id_app_assoc, reassoc_of% h₁]
  simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

omit [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
/-- Transposing a factorization through the counit of an adjunction. -/
private lemma comp_map_comp_counit_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {A : D} {X : C} {N L : D} (r : A ⟶ F.obj X) (ψ : X ⟶ G.obj N)
    (ε : N ⟶ L) (φ : X ⟶ G.obj L) (h : ψ ≫ G.map ε = φ) :
    r ≫ F.map φ ≫ adj.counit.app L = (r ≫ F.map ψ ≫ adj.counit.app N) ≫ ε := by
  subst h
  simp

omit [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
/-- Restricting a transposed factorization along a right adjoint with invertible unit. -/
private lemma comp_map_comp_map_comp_counit_comp {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {B : C} {A : D} {M T : C} {N : D}
    [IsIso (adj.unit.app M)] (c : B ⟶ G.obj A) (r : A ⟶ F.obj M) (a : M ⟶ T) (t : G.obj N ⟶ T)
    [IsIso t] :
    c ≫ G.map (r ≫ F.map (a ≫ inv t) ≫ adj.counit.app N) ≫ t =
      (c ≫ G.map r ≫ inv (adj.unit.app M)) ≫ a := by
  have h : G.map (F.map (a ≫ inv t) ≫ adj.counit.app N) = inv (adj.unit.app M) ≫ a ≫ inv t := by
    have e := (adj.homEquiv M N).apply_symm_apply (a ≫ inv t)
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at e
    rw [IsIso.eq_inv_comp, e]
  rw [Functor.map_comp, h]
  simp

omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
private lemma unit_comp_map_unit_comp_map_map_inv_comp_counit {C D : Type*} [Category* C]
    [Category* D] {F : C ⥤ D} {G : D ⥤ C} {R : C ⥤ D} (a₁ : F ⊣ G) (a₂ : G ⊣ R)
    [IsIso a₁.unit] (M : C) :
    a₁.unit.app M ≫ G.map (a₂.unit.app (F.obj M)) ≫ G.map (R.map ((inv a₁.unit).app M)) ≫
      a₂.counit.app M = 𝟙 M := by
  have := a₂.counit.naturality ((inv a₁.unit).app M)
  simp only [Functor.comp_map, Functor.id_map] at this
  erw [this]
  erw [← Category.assoc (G.map _), Adjunction.left_triangle_components, Category.id_comp]
  simp

omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
/-- For an open immersion `j`, the comparison `Dj_! ⟶ Rj_*` is inverse to the unit of
`Dj_! ⊣ Lj^*` after `Lj^*`, through the counit of `Lj^* ⊣ Rj_*`. -/
lemma unit_app_comp_map_derivedOpenImmersionLowerShriekToLowerStar_comp_counit {V T : Scheme.{u}}
    (j : V ⟶ T) [IsOpenImmersion j]
    (M : _root_.DerivedCategory (Sheaf V.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ j).unit.app M ≫
      (L((j)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedOpenImmersionLowerShriekToLowerStar (ModuleCat.{u + 1} Λ) j).app M) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app M = 𝟙 M := by
  rw [derivedUpperStarLowerStarAdjunction_eq]
  simp only [derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction,
    Adjunction.ofNatIsoRight_unit, Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  rw [← (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) j).inv.naturality_assoc,
    Iso.inv_hom_id_app_assoc]
  simp only [derivedOpenImmersionLowerShriekToLowerStar, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Category.id_comp, Functor.map_comp, Category.assoc]
  exact unit_comp_map_unit_comp_map_map_inv_comp_counit _ _ M

omit [HasKummerClass.IsNormalized Λ] hc in
/-- **The class of the zero section, from the trace map.** Let `j : 𝔸¹_S ⟶ ℙ¹_S` be the standard
chart and `s` the zero section of `𝔸¹_S`. For a morphism `r : Λ_{ℙ¹} ⟶ Dj_! Rs_! Λ` restricting
along `j` to the restriction map `Λ_{𝔸¹} ⟶ Rs_! Λ`, the class

`Λ_{ℙ¹} ⟶ Dj_! Rs_! Λ ⟶ Dj_!(Λ(1)[2]) ⟶ Λ_{ℙ¹}(1)[2]`

obtained from the Gysin map of `s` (the orientation `pur_s` followed by the counit of
`Rs_! ⊣ Rs^!`) and the counit of `Dj_! ⊣ Lj^*` is `σ^*(-h)`. -/
theorem comp_gysin_eq_lineSwap_projectiveLineHyperplaneClassAux
    (r : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)))
    (hr : (leftDerivedUpperStarConstantComplexIso Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv ≫
      (L((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)^*[ModuleCat.{u + 1} Λ])).map r ≫
      inv ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).unit.app _) =
      supportedRestrictionMap Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})) :
    r ≫ (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).map
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
            {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ S) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
              {AffineSpace.coord S (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧) ≫
          (leftDerivedUpperStarTateTwoIso Λ
            (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv) ≫
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app
          ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) =
      (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.lineSwap S)).inv ≫
        (L((ProjectiveSpace.lineSwap S)^*[ModuleCat.{u + 1} Λ])).map
          (projectiveLineHyperplaneClassAux Λ S) ≫
        (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.lineSwap S)).hom := by
  have hsq := isPullback_id_comp_of_mono
    (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
    (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
  have hSR := (existsUnique_supportedRestriction Λ
    (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S) _ _ _ hsq
    ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
    ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧)
    (leftDerivedUpperStarTateTwoIso Λ _)).exists.choose_spec
  have := isIso_supportedRestriction_of_isOpenImmersion Λ
    (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S) _ _ _ hsq
    ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
    ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧)
    (leftDerivedUpperStarTateTwoIso Λ _)
  obtain ⟨SR, hSRdef⟩ : ∃ x, x = supportedRestriction Λ
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S) _ _
    _ hsq ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
    ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧) (leftDerivedUpperStarTateTwoIso Λ _) :=
    ⟨_, rfl⟩
  rw [← hSRdef] at this
  have hSR' : SR ≫ (rightDerivedUpperShriekAdjunction Λ
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})).counit.app
        ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧) =
      (L((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)^*[ModuleCat.{u + 1} Λ])).map ((rightDerivedUpperShriekAdjunction Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app
            ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)) ≫
        (leftDerivedUpperStarTateTwoIso Λ _).hom := by
    rw [hSRdef]
    exact hSR
  have hψ : ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
        {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
        (affineLineOrientation Λ S) ≫ inv SR) ≫
      (L((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)^*[ModuleCat.{u + 1} Λ])).map ((rightDerivedUpperShriekAdjunction Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app
            ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)) =
      (R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
            {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ S) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
              {AffineSpace.coord S (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧) ≫
          (leftDerivedUpperStarTateTwoIso Λ
            (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv := by
    rw [Category.assoc]
    congr 1
    rw [IsIso.inv_comp_eq, reassoc_of% hSR', Iso.hom_inv_id, Category.comp_id]
  refine Eq.trans ?_ (comp_counit_eq_lineSwap_projectiveLineHyperplaneClassAux Λ S
    (r ≫ (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).map ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
        {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
        (affineLineOrientation Λ S) ≫ inv SR) ≫
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app _) ?_)
  · have hnat := (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit_naturality
      ((rightDerivedUpperShriekAdjunction Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app
            ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧))
    exact comp_map_comp_counit_eq _ r _ _ _ hψ
  · subst hSRdef
    refine (comp_map_comp_map_comp_counit_comp
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S))
      (leftDerivedUpperStarConstantComplexIso Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv r
      ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
        {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
        (affineLineOrientation Λ S)) _).trans ?_
    rw [hr]
    exact supportedRestrictionMap_comp_map_supportedTranspose Λ _ _

omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
/-- Units of composite adjunctions: the transpose along `Lq ⊣ Rq` of a class `y`, followed by the
composition map `Rj ⋙ Rq ⟶ Rp`, is the unit of `e = s ≫ p` exactly when `y` restricts along
`j` to the unit of `s`. -/
private lemma counit_comp_eq_unit_of_homEquiv_comp {CY CP CA CV : Type*} [Category* CY]
    [Category* CP] [Category* CA]
    [Category* CV] {Lq : CY ⥤ CP} {Rq : CP ⥤ CY} {Lj : CP ⥤ CA} {Rj : CA ⥤ CP}
    {Ls : CA ⥤ CV} {Rs : CV ⥤ CA} {Lp : CY ⥤ CA} {Rp : CA ⥤ CY} {Le : CY ⥤ CV} {Re : CV ⥤ CY}
    (aq : Lq ⊣ Rq) (aj : Lj ⊣ Rj) (as : Ls ⊣ Rs) (ap : Lp ⊣ Rp) (ae : Le ⊣ Re)
    (Lcp : Lp ≅ Lq ⋙ Lj) (Lce : Le ≅ Lp ⋙ Ls) (compHom : Rj ⋙ Rq ⟶ Rp)
    (hcomp : ∀ N, Lp.map (compHom.app N) ≫ ap.counit.app N =
      Lcp.hom.app _ ≫ Lj.map (aq.counit.app (Rj.obj N)) ≫ aj.counit.app N)
    (compE : Rs ⋙ Rp ≅ Re)
    (hcompE : ∀ K, Le.map (compE.hom.app K) ≫ ae.counit.app K =
      Lce.hom.app _ ≫ Ls.map (ap.counit.app (Rs.obj K)) ≫ as.counit.app K)
    {ΛY : CY} {ΛP : CP} {ΛA : CA} {ΛV : CV} (cq : Lq.obj ΛY ≅ ΛP) (cj : Lj.obj ΛP ≅ ΛA)
    (cp : Lp.obj ΛY ≅ ΛA) (cs : Ls.obj ΛA ≅ ΛV) (ce : Le.obj ΛY ≅ ΛV)
    (hcp : cp = Lcp.app ΛY ≪≫ Lj.mapIso cq ≪≫ cj) (hce : ce = Lce.app ΛY ≪≫ Ls.mapIso cp ≪≫ cs)
    (y : ΛP ⟶ Rj.obj (Rs.obj ΛV))
    (h : aq.homEquiv _ _ (cq.hom ≫ y) ≫ compHom.app (Rs.obj ΛV) =
      ae.unit.app ΛY ≫ Re.map ce.hom ≫ compE.inv.app ΛV) :
    cj.inv ≫ Lj.map y ≫ aj.counit.app _ = as.unit.app ΛA ≫ Rs.map cs.hom := by
  have ht : Lp.map (ae.unit.app ΛY ≫ Re.map ce.hom ≫ compE.inv.app ΛV) ≫ ap.counit.app _ =
      cp.hom ≫ as.unit.app ΛA ≫ Rs.map cs.hom := by
    have h₁ : Le.map (ae.unit.app ΛY ≫ Re.map ce.hom ≫ compE.inv.app ΛV) ≫
        Le.map (compE.hom.app ΛV) ≫ ae.counit.app ΛV = ce.hom := by
      rw [← Functor.map_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
      erw [Category.comp_id]
      erw [Functor.map_comp, Category.assoc, Adjunction.counit_naturality,
        Adjunction.left_triangle_components_assoc]
    generalize ae.unit.app ΛY ≫ Re.map ce.hom ≫ compE.inv.app ΛV = v at h₁ ⊢
    rw [hcompE, ← Category.assoc] at h₁
    erw [Lce.hom.naturality] at h₁
    rw [Category.assoc, hce] at h₁
    simp only [Functor.comp_map, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at h₁
    simp only [Functor.id_obj, Functor.comp_obj] at h₁
    rw [cancel_epi] at h₁
    apply (as.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      Adjunction.counit_naturality, Adjunction.left_triangle_components_assoc]
    exact h₁
  have h₂ := congrArg (fun z ↦ Lp.map z ≫ ap.counit.app _) h
  rw [ht, Functor.map_comp, Category.assoc, hcomp] at h₂
  erw [Lcp.hom.naturality_assoc] at h₂
  have e : Lq.map (aq.homEquiv _ _ (cq.hom ≫ y)) ≫ aq.counit.app _ = cq.hom ≫ y := by
    simp [Adjunction.homEquiv_unit]
  simp only [Functor.comp_map] at h₂
  rw [← Functor.map_comp_assoc, e, hcp] at h₂
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc, Functor.map_comp,
    cancel_epi] at h₂
  rw [Iso.inv_comp_eq]
  exact h₂

omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
private lemma homEquiv_comp_comp_map_comp_app {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {H : E ⥤ D} {K : E ⥤ C}
    (τ : H ⋙ G ⟶ K) {X : C} {D₀ D₁ : D} {Y Y' : E} (a : F.obj X ⟶ D₀) (r : D₀ ⟶ D₁)
    (c : D₁ ⟶ H.obj Y) (b : Y ⟶ Y') {z : X ⟶ K.obj Y}
    (h : adj.homEquiv _ _ (a ≫ r) ≫ G.map c ≫ τ.app Y = z) :
    adj.homEquiv _ _ (a ≫ r ≫ c ≫ H.map b) ≫ τ.app Y' = z ≫ K.map b := by
  have := τ.naturality b
  simp only [Functor.comp_map] at this
  rw [← h, ← Category.assoc a r, ← Category.assoc, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc, this]
  simp

omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
private lemma comp_map_comp_counit_comp_eq {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {A : D} {P Q : C} {M N : D} (c : A ⟶ F.obj P)
    (r : P ⟶ Q) (fs : Q ⟶ G.obj M) (φ : M ⟶ N) {z : A ⟶ N}
    (h : c ≫ F.map (r ≫ fs ≫ G.map φ) ≫ adj.counit.app N = z) :
    (c ≫ F.map r ≫ F.map fs ≫ adj.counit.app M) ≫ φ = z := by
  rw [← h]
  simp

omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
private lemma comp_comp_inv_comp {C : Type*} [Category* C] {W X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (f : W ⟶ Z) [IsIso f] : (a ≫ b ≫ inv f) ≫ f = a ≫ b := by
  simp

omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] [HasInvertibleExponent Λ S] hc in
/-- The hypothesis of `AlgebraicGeometry.Etale.restrict_eq_supportedRestrictionMap`, moved past
the forget-supports isomorphism of `s`. -/
private lemma homEquiv_comp_forgetSupports_eq_of_eq
    (r : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)))
    (hΩ : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
            r) ≫
        (R((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).map
          ((derivedOpenImmersionLowerShriekToLowerStar (ModuleCat.{u + 1} Λ)
            (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).app _) ≫
        (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ)
          (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (𝔸(ULift.{u} (Fin 1); S) ↘ S)
          (AffineSpace.toRelativeProjectiveSpace_over _ S).symm).app _ =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
        (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
          (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl).inv.app _ ≫
        (R((𝔸(ULift.{u} (Fin 1); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).map
          (inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
            (HasCompactification.compactification
              (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
                {AffineSpace.coord S (ULift.up 0)}))).app (constantComplex Λ _)))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
        ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
          r ≫ (derivedOpenImmersionLowerShriekToLowerStar (ModuleCat.{u + 1} Λ)
            (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).app _ ≫
          (R((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)_*[
            ModuleCat.{u + 1} Λ])).map ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
              (HasCompactification.compactification
                (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
                  {AffineSpace.coord S (ULift.up 0)}))).app (constantComplex Λ _))) ≫
        (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ)
          (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (𝔸(ULift.{u} (Fin 1); S) ↘ S)
          (AffineSpace.toRelativeProjectiveSpace_over _ S).symm).app _ =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
        (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
          (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl).inv.app _ := by
  have hy := homEquiv_comp_comp_map_comp_app
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ)
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (𝔸(ULift.{u} (Fin 1); S) ↘ S)
      (AffineSpace.toRelativeProjectiveSpace_over _ S).symm)
    _ r _ ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
      (HasCompactification.compactification (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
        {AffineSpace.coord S (ULift.up 0)}))).app (constantComplex Λ _)) hΩ
  simp only [Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id] at hy
  erw [Category.comp_id] at hy
  exact hy


omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] [HasInvertibleExponent Λ S] hc in
/-- **The bridge restricts to the restriction map.** Let `r : Λ_{ℙ¹} ⟶ Dj_! Rs_! Λ` be a
morphism whose transpose along `Lq^* ⊣ Rq_*`, followed by the forget-supports map of the
compactification `𝔸¹_S ⊆ ℙ¹_S`, is the unit of `e = s ≫ p` read in `Rp_* Rs_! Λ`. Then `r`
restricts along the standard chart `j` to the restriction map `Λ_{𝔸¹} ⟶ Rs_! Λ`. -/
theorem restrict_eq_supportedRestrictionMap
    (r : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)))
    (hΩ : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
            r) ≫
        (R((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).map
          ((derivedOpenImmersionLowerShriekToLowerStar (ModuleCat.{u + 1} Λ)
            (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).app _) ≫
        (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ)
          (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (𝔸(ULift.{u} (Fin 1); S) ↘ S)
          (AffineSpace.toRelativeProjectiveSpace_over _ S).symm).app _ =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
        (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
          (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl).inv.app _ ≫
        (R((𝔸(ULift.{u} (Fin 1); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).map
          (inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
            (HasCompactification.compactification
              (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
                {AffineSpace.coord S (ULift.up 0)}))).app (constantComplex Λ _)))) :
    (leftDerivedUpperStarConstantComplexIso Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv ≫
      (L((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)^*[ModuleCat.{u + 1} Λ])).map r ≫
      inv ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).unit.app _) =
      supportedRestrictionMap Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)}) := by
  have hS := unit_comp_map_comp_inv_eq_supportedRestrictionMap_comp Λ
    (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
    (𝟙 (constantComplex Λ _))
  rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at hS
  have h78 : (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})).inv =
      inv (compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)}))) := by
    refine IsIso.eq_inv_of_hom_inv_id ?_
    rw [← rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_eq_compactificationForgetSupports Λ]
    exact Iso.hom_inv_id _
  rw [h78, NatIso.isIso_inv_app] at hS
  have hu := unit_app_comp_map_derivedOpenImmersionLowerShriekToLowerStar_comp_counit Λ
    (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
    ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
      {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _))
  rw [IsIso.inv_eq_of_hom_inv_id hu, ← hS, ← cancel_mono ((compactificationForgetSupports
    (ModuleCat.{u + 1} Λ) (HasCompactification.compactification
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
        {AffineSpace.coord S (ULift.up 0)}))).app (constantComplex Λ _))]
  have hy := homEquiv_comp_forgetSupports_eq_of_eq Λ S r hΩ
  have key := counit_comp_eq_unit_of_homEquiv_comp
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)}))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝔸(ULift.{u} (Fin 1); S) ↘ S))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); S) ↘ S)))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ)
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (𝔸(ULift.{u} (Fin 1); S) ↘ S)
      (AffineSpace.toRelativeProjectiveSpace_over _ S).symm)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ)
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
      (𝔸(ULift.{u} (Fin 1); S) ↘ S) _ rfl)
    _ (map_rightDerivedLowerStarCompHom_app_counit (ModuleCat.{u + 1} Λ)
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (𝔸(ULift.{u} (Fin 1); S) ↘ S)
      (AffineSpace.toRelativeProjectiveSpace_over _ S).symm)
    _ (map_rightDerivedLowerStarCompIsoOfComp_hom_app_comp_counit (ModuleCat.{u + 1} Λ)
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
      (𝔸(ULift.{u} (Fin 1); S) ↘ S) _ rfl)
    (leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (leftDerivedUpperStarConstantComplexIso Λ
      (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S))
    (leftDerivedUpperStarConstantComplexIso Λ (𝔸(ULift.{u} (Fin 1); S) ↘ S))
    (leftDerivedUpperStarConstantComplexIso Λ
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)}))
    (leftDerivedUpperStarConstantComplexIso Λ
      (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
        (𝔸(ULift.{u} (Fin 1); S) ↘ S)))
    (leftDerivedUpperStarConstantComplexIso_comp Λ _ _ _
      (AffineSpace.toRelativeProjectiveSpace_over _ S).symm)
    (leftDerivedUpperStarConstantComplexIso_comp Λ _ _ _ rfl) _ hy
  refine comp_map_comp_counit_comp_eq _ _ r _ _ (key.trans ?_)
  exact (comp_comp_inv_comp _ _ _).symm

omit [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] in
private lemma homEquiv_comp_map_comp_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {X : C} {P Q Q' R : D} (Ω : X ⟶ G.obj Q) (c : F.obj X ⟶ P)
    (r : P ⟶ Q) (g : Q ⟶ Q') (g' : Q' ⟶ R) {T : C} (t : G.obj R ⟶ T)
    (h : adj.homEquiv _ _ (c ≫ r) = Ω) :
    Ω ≫ G.map g ≫ G.map g' ≫ t = adj.homEquiv _ _ (c ≫ r ≫ g ≫ g') ≫ t := by
  rw [← h]
  simp [Adjunction.homEquiv_unit]

omit hc in
/-- **The trace map of the affine line on the zero section, from a bridge.** -/
private lemma affineLineTrace_zeroSection_of_bridge
    (Ω : constantComplex Λ S ⟶
      (R((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).obj
      ((D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _))))
    (r : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)))
    (hr : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
            r) = Ω)
    (hcl : r ≫ (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).map
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
            {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ S) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
              {AffineSpace.coord S (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧) ≫
          (leftDerivedUpperStarTateTwoIso Λ
            (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv) ≫
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app
          ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) =
      (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.lineSwap S)).inv ≫
        (L((ProjectiveSpace.lineSwap S)^*[ModuleCat.{u + 1} Λ])).map
          (projectiveLineHyperplaneClassAux Λ S) ≫
        (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.lineSwap S)).hom) :
    Ω ≫ (Rf_!(sfAffineLineCompactification S)[ModuleCat.{u + 1} Λ]).map
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
            {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ S) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
              {AffineSpace.coord S (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧)) ≫
      affineLineTraceOfCompactification Λ S = -𝟙 _ := by
  have h₁ := homEquiv_comp_map_comp_eq
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    Ω _ r ((D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).map
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
            {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ S) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
              {AffineSpace.coord S (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧)))
    ((D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).map
        (leftDerivedUpperStarTateTwoIso Λ
          (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv ≫
        (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
          (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app _)
    (projectiveLineTrace Λ S) hr
  refine (h₁.trans ?_)
  rw [← Functor.map_comp_assoc, Category.assoc, hcl, projectiveLineTrace_eq_neg,
    Preadditive.comp_neg]
  erw [homEquiv_projectiveLineHyperplaneClassAux_lineSwap_comp_projectiveLineTraceAux]

omit [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] [HasInvertibleExponent Λ S] in
/-- The bridge `Λ_S ⟶ Rq_* Dj_! Rs_! Λ` of the zero section, after forgetting supports. -/
private lemma bridge_forgetSupports
    (r : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)))
    (hr : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
            r) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
        (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
          (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
        inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
          (HasCompactification.compactification
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
              (𝔸(ULift.{u} (Fin 1); S) ↘ S)))).app (constantComplex Λ _)) ≫
        (rightDerivedLowerShriekCompIso Λ
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
          (𝔸(ULift.{u} (Fin 1); S) ↘ S)).hom.app _ ≫
        (rightDerivedLowerShriekIso Λ (sfAffineLineCompactification S)).inv.app _) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
            r) ≫
        (R((ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).map
          ((derivedOpenImmersionLowerShriekToLowerStar (ModuleCat.{u + 1} Λ)
            (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).app _) ≫
        (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ)
          (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (𝔸(ULift.{u} (Fin 1); S) ↘ S)
          (AffineSpace.toRelativeProjectiveSpace_over _ S).symm).app _ =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
        (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
          (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl).inv.app _ ≫
        (R((𝔸(ULift.{u} (Fin 1); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).map
          (inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
            (HasCompactification.compactification
              (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
                {AffineSpace.coord S (ULift.up 0)}))).app (constantComplex Λ _))) := by
  rw [hr]
  have h := affineLineZeroSection_forgetSupports Λ S
  have h' := ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
        (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
          (leftDerivedUpperStarConstantComplexIso Λ _).hom) ≫= h
  simp only [Category.assoc] at h'
  simp only [Category.assoc]
  exact h'

omit [HasKummerClass.IsNormalized Λ] in
/-- A bridge of the zero section: a class on `ℙ¹_S` whose transpose is the canonical
identification `Λ_S ≅ Rp_! Rs_! Λ` read in `Rq_* Dj_! Rs_! Λ`, and the class of the zero section it
defines. -/
private lemma exists_bridge :
    ∃ r : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)),
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
            r) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
        (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
          (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
        inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
          (HasCompactification.compactification
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
              (𝔸(ULift.{u} (Fin 1); S) ↘ S)))).app (constantComplex Λ _)) ≫
        (rightDerivedLowerShriekCompIso Λ
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
          (𝔸(ULift.{u} (Fin 1); S) ↘ S)).hom.app _ ≫
        (rightDerivedLowerShriekIso Λ (sfAffineLineCompactification S)).inv.app _ ∧
      r ≫ (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).map
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
            {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ S) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
              {AffineSpace.coord S (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧) ≫
          (leftDerivedUpperStarTateTwoIso Λ
            (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv) ≫
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app
          ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) =
      (leftDerivedUpperStarConstantComplexIso Λ (ProjectiveSpace.lineSwap S)).inv ≫
        (L((ProjectiveSpace.lineSwap S)^*[ModuleCat.{u + 1} Λ])).map
          (projectiveLineHyperplaneClassAux Λ S) ≫
        (leftDerivedUpperStarTateTwoIso Λ (ProjectiveSpace.lineSwap S)).hom := by
  obtain ⟨r, hr⟩ : ∃ r : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1))
          S)_!open[ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)),
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _
          ((leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).hom ≫
            r) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
        (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
          (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
        inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
          (HasCompactification.compactification
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
              (𝔸(ULift.{u} (Fin 1); S) ↘ S)))).app (constantComplex Λ _)) ≫
        (rightDerivedLowerShriekCompIso Λ
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
          (𝔸(ULift.{u} (Fin 1); S) ↘ S)).hom.app _ ≫
        (rightDerivedLowerShriekIso Λ (sfAffineLineCompactification S)).inv.app _ :=
    ⟨(leftDerivedUpperStarConstantComplexIso Λ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).inv ≫
      ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).homEquiv _ _).symm _, by
      rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]⟩
  have hcl := comp_gysin_eq_lineSwap_projectiveLineHyperplaneClassAux Λ S r
    (restrict_eq_supportedRestrictionMap Λ S r (bridge_forgetSupports Λ S r hr))
  exact ⟨r, hr, hcl⟩

/-- **The trace map of the affine line on the zero section.** Let `p : 𝔸¹_S ⟶ S` be the affine
line, `s` its zero section, `e = s ≫ p` (an isomorphism) and `g = ε_s ∘ Rs_!(pur_s)` the Gysin
map of `s`, the orientation `pur_s` (`AlgebraicGeometry.Etale.affineLineOrientation`) followed by
the counit of `Rs_! ⊣ Rs^!`. Through the canonical identification

`Λ_S ⟶ Re_* Le^* Λ_S ≅ Re_* Λ ≅ Re_! Λ ≅ Rp_! Rs_! Λ`

(the unit of `e`, the forget-supports isomorphism of the proper `e` and the composition
isomorphism), the trace map `Tr_p` (`AlgebraicGeometry.Etale.affineLineTrace`) sends `Rp_!(g)` to
`-1`. -/
theorem affineLineTrace_zeroSection :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S))).unit.app (constantComplex Λ S) ≫
      (R((𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); S) ↘ S))_*[ModuleCat.{u + 1} Λ])).map
        (leftDerivedUpperStarConstantComplexIso Λ _).hom ≫
      inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification
          (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
            (𝔸(ULift.{u} (Fin 1); S) ↘ S)))).app (constantComplex Λ _)) ≫
      (rightDerivedLowerShriekCompIso Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
        (𝔸(ULift.{u} (Fin 1); S) ↘ S)).hom.app _ ≫
      (R(𝔸(ULift.{u} (Fin 1); S) ↘ S)_![ModuleCat.{u + 1} Λ]).map
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
            {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
            (affineLineOrientation Λ S) ≫
          (rightDerivedUpperShriekAdjunction Λ
            (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
              {AffineSpace.coord S (ULift.up 0)})).counit.app
            ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧)) ≫
      affineLineTrace Λ S = -𝟙 _ := by
  obtain ⟨r, hr, hcl⟩ := exists_bridge Λ S
  have hb := affineLineTrace_zeroSection_of_bridge Λ S _ r hr hcl
  have hn := (rightDerivedLowerShriekIso Λ (sfAffineLineCompactification S)).inv.naturality
    ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
        {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
        (affineLineOrientation Λ S) ≫
      (rightDerivedUpperShriekAdjunction Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})).counit.app
        ((tateObject Λ 𝔸(ULift.{u} (Fin 1); S) 1)⟦(2 : ℤ)⟧))
  rw [affineLineTrace, reassoc_of% hn]
  simp only [Category.assoc] at hb
  exact hb

end Etale

end AlgebraicGeometry
