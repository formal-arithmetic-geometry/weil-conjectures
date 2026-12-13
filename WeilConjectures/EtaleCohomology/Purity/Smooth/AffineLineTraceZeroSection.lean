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
  [HasCompactification (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
    {AffineSpace.coord S (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); S) ↘ S))]

instance isIso_zeroLocusSubschemeι_comp_affineSpace :
    IsIso (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
      {AffineSpace.coord S (ULift.up 0)} ≫ (𝔸(ULift.{u} (Fin 1); S) ↘ S)) :=
  inferInstanceAs (IsIso (AffineSpace.zeroSectionIsoZeroLocusSubscheme (ULift.{u} (Fin 1)) S
    (s := {AffineSpace.coord S (ULift.up 0)}) Set.range_unique).inv)

/-- **The composition isomorphism and the compactification of the affine line, after forgetting
supports.** For the zero section `s` of `p : 𝔸¹_S ⟶ S` and `e = s ≫ p`, the composite

`R(e)_* ≅ R(e)_! ≅ Rp_! Rs_! ≅ Rq_* Dj_! Rs_! ⟶ Rp_* Rs_!`

of the forget-supports isomorphism of `e`, the composition isomorphism, the identification of
`Rp_!` with the compactification `𝔸¹_S ⊆ ℙ¹_S` and its forget-supports map is the composition
isomorphism `R(e)_* ≅ Rp_* Rs_*` followed by the inverse of the forget-supports isomorphism of `s`.
-/
theorem affineLineZeroSection_forgetSupports :
    inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ) (HasCompactification.compactification
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          (𝔸(ULift.{u} (Fin 1); S) ↘ S)))).app (constantComplex Λ _)) ≫
      (rightDerivedLowerShriekCompIso Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})
        (𝔸(ULift.{u} (Fin 1); S) ↘ S)).hom.app _ ≫
      (rightDerivedLowerShriekIso Λ (sfAffineLineCompactification S)).inv.app _ ≫
      (compactificationForgetSupports (ModuleCat.{u + 1} Λ) (sfAffineLineCompactification S)).app _ =
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl).inv.app _ ≫
      (R((𝔸(ULift.{u} (Fin 1); S) ↘ S)_*[ModuleCat.{u + 1} Λ])).map
        (inv ((compactificationForgetSupports (ModuleCat.{u + 1} Λ) (HasCompactification.compactification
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
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)) := by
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
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, IsIso.hom_inv_id,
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
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  rw [← (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) j).inv.naturality_assoc,
    Iso.inv_hom_id_app_assoc]
  simp only [derivedOpenImmersionLowerShriekToLowerStar, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Category.id_comp, Functor.map_comp, Category.assoc, Adjunction.counit_naturality,
    Adjunction.left_triangle_components_assoc]
  exact unit_comp_map_unit_comp_map_map_inv_comp_counit _ _ M

/-- **The class of the zero section, from the trace map.** Let `j : 𝔸¹_S ⟶ ℙ¹_S` be the standard
chart and `s` the zero section of `𝔸¹_S`. For a morphism `r : Λ_{ℙ¹} ⟶ Dj_! Rs_! Λ` restricting
along `j` to the restriction map `Λ_{𝔸¹} ⟶ Rs_! Λ`, the class

`Λ_{ℙ¹} ⟶ Dj_! Rs_! Λ ⟶ Dj_!(Λ(1)[2]) ⟶ Λ_{ℙ¹}(1)[2]`

obtained from the Gysin map of `s` (the orientation `pur_s` followed by the counit of
`Rs_! ⊣ Rs^!`) and the counit of `Dj_! ⊣ Lj^*` is `σ^*(-h)`. -/
theorem comp_gysin_eq_lineSwap_projectiveLineHyperplaneClassAux
    (r : constantComplex Λ ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
      (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)_!open[
          ModuleCat.{u + 1} Λ])).obj
        ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
          {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ _)))
    (hr : (leftDerivedUpperStarConstantComplexIso Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).inv ≫
      (L((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)^*[
          ModuleCat.{u + 1} Λ])).map r ≫
      inv ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ
        (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).unit.app _) =
      supportedRestrictionMap Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)})) :
    r ≫ (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)_!open[
          ModuleCat.{u + 1} Λ])).map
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
      (L((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)^*[
          ModuleCat.{u + 1} Λ])).map ((rightDerivedUpperShriekAdjunction Λ
        (𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι {AffineSpace.coord S (ULift.up 0)} ≫
          AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)).counit.app
            ((tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)) ≫
        (leftDerivedUpperStarTateTwoIso Λ _).hom := by
    rw [hSRdef]
    exact hSR
  have hψ : ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
        {AffineSpace.coord S (ULift.up 0)})_![ModuleCat.{u + 1} Λ]).map
        (affineLineOrientation Λ S) ≫ inv SR) ≫
      (L((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)^*[
          ModuleCat.{u + 1} Λ])).map ((rightDerivedUpperShriekAdjunction Λ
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
    (r ≫ (D((AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S)_!open[
          ModuleCat.{u + 1} Λ])).map ((R(𝔸(ULift.{u} (Fin 1); S).zeroLocusSubschemeι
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

end Etale

end AlgebraicGeometry
