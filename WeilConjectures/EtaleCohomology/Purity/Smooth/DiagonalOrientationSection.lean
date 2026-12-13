/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.CompositionBaseChange
public import WeilConjectures.EtaleCohomology.Purity.Smooth.OrientationComposition
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionTwistShiftTransport

/-!
# The canonical orientation along a section

Let `p : X ⟶ Y` be smooth separated of relative dimension `d`, let `s : B ⟶ X` be a closed
immersion such that `s ≫ p : B ⟶ Y` is an isomorphism, and let `g := p ≫ (s ≫ p)⁻¹`, so that `s`
is a section of `g`. Restricted along `s`, the canonical orientation
`θ_p : ω_p ≅ Λ_X(d)[2d]` (`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso`) is the section
invariant isomorphism `𝒞(g, s) ≅ Λ_B(d)[2d]`
(`AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection`), through the base change
identification `ω_p ≅ ω_g` of the dualizing complexes along the square `𝟙 ≫ p = g ≫ (s ≫ p)`
(`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso_section`).

The proof base changes the diagonal `Δ : X ⟶ X ×_Y X`, a section of the first projection, along
`(g ≫ s, 𝟙) : X ⟶ X ×_Y X` (`AlgebraicGeometry.Etale.sectionGraphMap`): the base change of `Δ` is
`s`, and `AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection_baseChange` applies.

## Main statements

- `AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso_section`: the canonical orientation
  restricted along `s` is the section invariant isomorphism of `s`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

section Geometry

variable {X Y B : Scheme.{u}} (p : X ⟶ Y) {s : B ⟶ X} {g : X ⟶ B} (hg : g ≫ s ≫ p = p)

/-- The morphism `(g ≫ s, 𝟙) : X ⟶ X ×_Y X`, along which the diagonal restricts to `s`. -/
noncomputable def sectionGraphMap : X ⟶ pullback p p :=
  pullback.lift (g ≫ s) (𝟙 X) (by rw [Category.assoc, hg, Category.id_comp])

@[reassoc (attr := simp)]
lemma sectionGraphMap_fst : sectionGraphMap p hg ≫ pullback.fst p p = g ≫ s :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma sectionGraphMap_snd : sectionGraphMap p hg ≫ pullback.snd p p = 𝟙 X :=
  pullback.lift_snd _ _ _

include hg in
/-- The square `𝟙 ≫ p = g ≫ (s ≫ p)` is cartesian when `s ≫ p` is an isomorphism. -/
lemma isPullback_id_sectionComp [IsIso (s ≫ p)] : IsPullback (𝟙 X) g p (s ≫ p) :=
  IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hg]⟩

/-- The square `(g ≫ s, 𝟙) ≫ p₁ = g ≫ s`, the base change of the first projection of `X ×_Y X`
along `s`. -/
lemma isPullback_sectionGraphMap_fst [IsIso (s ≫ p)] :
    IsPullback (sectionGraphMap p hg) g (pullback.fst p p) s :=
  IsPullback.of_right (by simpa using isPullback_id_sectionComp p hg)
    (sectionGraphMap_fst p hg) (IsPullback.of_hasPullback p p).flip

/-- The diagonal of `p` restricts to `s` along `(g ≫ s, 𝟙) : X ⟶ X ×_Y X`. -/
lemma isPullback_section_diagonal [IsIso (s ≫ p)] (hs : s ≫ g = 𝟙 B) :
    IsPullback s s (pullback.diagonal p) (sectionGraphMap p hg) :=
  IsPullback.of_bot
    (by simpa only [hs, pullback.diagonal_fst] using IsPullback.of_id_snd (f := s))
    (by ext <;> simp [reassoc_of% hs]) (isPullback_sectionGraphMap_fst p hg)

end Geometry

section Orientation

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {X Y B : Scheme.{u}} (p : X ⟶ Y)
  [HasCompactification p] {s : B ⟶ X} {g : X ⟶ B} (hg : g ≫ s ≫ p = p) [IsIso (s ≫ p)]
  [HasCompactification g] [QuasiCompact g]

/-- The identification `ω_p ≅ L(𝟙)^* ω_p ⟶ ω_g` of the dualizing complexes of `p` and of
`g = p ≫ (s ≫ p)⁻¹`: the base change map along the cartesian square `𝟙 ≫ p = g ≫ (s ≫ p)`
(`AlgebraicGeometry.Etale.dualizingComplexBaseChangeMap`). -/
noncomputable def dualizingComplexSectionCompMap : dualizingComplex Λ p ⟶ dualizingComplex Λ g :=
  (leftDerivedUpperStarId _ X).inv.app _ ≫
    dualizingComplexBaseChangeMap Λ (isPullback_id_sectionComp p hg)

variable {Λ p hg}

omit [Finite Λ] [HasCompactification p] [IsIso (s ≫ p)] [HasCompactification g] [QuasiCompact g] in
/-- The pullback coherence behind `AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso_section`:
`Ls^* Lp₂^* ≅ Ls^* LΔ^* Lp₂^* ≅ Ls^* Le^* Lp₂^* ≅ Ls^* L(𝟙)^*` is `Ls^*` of `𝟭 ≅ L(𝟙)^*`. -/
lemma leftDerivedUpperStar_map_compSectionIso_inv_sectionGraphMap
    (hsq : CommSq s s (pullback.diagonal p) (sectionGraphMap p hg))
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((s)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarCompSectionIso _ (pullback.diagonal p) (pullback.snd p p)
          (pullback.diagonal_snd p)).inv.app K) ≫
      derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ) hsq _ ≫
      (L((s)^*[ModuleCat.{u + 1} Λ])).map
        ((leftDerivedUpperStarComp _ (sectionGraphMap p hg) (pullback.snd p p) (𝟙 X)
          (sectionGraphMap_snd p hg).symm).inv.app K) =
    (L((s)^*[ModuleCat.{u + 1} Λ])).map ((leftDerivedUpperStarId _ X).inv.app K) := by
  have h₁ := map_leftDerivedUpperStarComp_hom_app_leftDerivedUpperStarComp_inv_app
    (ModuleCat.{u + 1} Λ) s (pullback.diagonal p) (pullback.snd p p) (s ≫ pullback.diagonal p)
    (𝟙 X) s rfl (pullback.diagonal_snd p).symm
    (by rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]) K
  have h₂ := leftDerivedUpperStarComp_hom_app_map_leftDerivedUpperStarComp_inv_app
    (ModuleCat.{u + 1} Λ) s (sectionGraphMap p hg) (pullback.snd p p) (s ≫ pullback.diagonal p)
    (𝟙 X) s hsq.w (sectionGraphMap_snd p hg).symm
    (by rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]) K
  simp only [leftDerivedUpperStarCompSectionIso, derivedSquareUpperStarIsoInvApp,
    derivedSquareUpperStarIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% h₁]
  erw [h₂]
  rw [Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

omit [IsIso (s ≫ p)] in
/-- Restricted along `s`, the identification `𝒞(p₁, Δ) ≅ ω_p`
(`AlgebraicGeometry.Etale.sectionInvariantDiagonalIso`), followed by the base change of the
diagonal along `(g ≫ s, 𝟙)`, is `Ls^*` of `ω_p ⟶ ω_g`
(`AlgebraicGeometry.Etale.dualizingComplexSectionCompMap`). -/
lemma leftDerivedUpperStar_map_sectionInvariantDiagonalIso_inv_sectionGraphMap (d : ℕ)
    [SmoothOfRelativeDimension d p] [HasInvertibleExponent Λ X] [QuasiSeparatedSpace Y]
    [QuasiCompact p] (hsq : IsPullback s s (pullback.diagonal p) (sectionGraphMap p hg))
    (sqV : IsPullback (sectionGraphMap p hg) g (pullback.fst p p) s)
    (sq₃ : IsPullback (𝟙 X) g p (s ≫ p)) :
    (L((s)^*[ModuleCat.{u + 1} Λ])).map (sectionInvariantDiagonalIso Λ p d).inv ≫
      derivedSquareUpperStarIsoInvApp (ModuleCat.{u + 1} Λ) hsq.toCommSq _ ≫
      (L((s)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexBaseChangeMap Λ sqV) =
    (L((s)^*[ModuleCat.{u + 1} Λ])).map ((leftDerivedUpperStarId _ X).inv.app _ ≫
      dualizingComplexBaseChangeMap Λ sq₃) := by
  have hpaste := dualizingComplexBaseChangeMap_paste_horiz (Λ := Λ)
    (IsPullback.of_hasPullback p p).flip sqV sq₃ (sectionGraphMap_snd p hg).symm
  have hnat := (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) hsq.toCommSq).inv.naturality
    (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback p p).flip)
  simp only [Functor.comp_map] at hnat
  have hc := leftDerivedUpperStar_map_compSectionIso_inv_sectionGraphMap hsq.toCommSq
    (dualizingComplex Λ p)
  have hpaste' : (L((sectionGraphMap p hg)^*[ModuleCat.{u + 1} Λ])).map
        (dualizingComplexBaseChangeMap Λ (IsPullback.of_hasPullback p p).flip) ≫
      dualizingComplexBaseChangeMap Λ sqV =
      (leftDerivedUpperStarComp _ (sectionGraphMap p hg) (pullback.snd p p) (𝟙 X)
        (sectionGraphMap_snd p hg).symm).inv.app _ ≫ dualizingComplexBaseChangeMap Λ sq₃ := by
    rw [hpaste, Iso.inv_hom_id_app_assoc]
  simp only [sectionInvariantDiagonalIso, dualizingComplexPullbackFstIso, Iso.trans_inv,
    Iso.app_inv, Functor.mapIso_inv, Iso.symm_inv, asIso_hom, Functor.map_comp, Category.assoc]
  rw [derivedSquareUpperStarIsoInvApp, reassoc_of% hnat, ← Functor.map_comp, hpaste',
    Functor.map_comp, ← reassoc_of% hc]
  rfl

end Orientation

section Main

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ] {X Y B : Scheme.{u}} (p : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d p] [IsSeparated p] [HasCompactification p]
  [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ B] {s : B ⟶ X} [IsClosedImmersion s]
  {g : X ⟶ B} (hs : s ≫ g = 𝟙 B) (hg : g ≫ s ≫ p = p) [IsIso (s ≫ p)]
  [SmoothOfRelativeDimension d g] [HasCompactification g] [QuasiCompact g] {k : Type u} [Field k]
  (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]

/-- **The canonical orientation along a section.** Let `s : B ⟶ X` be a closed immersion such
that `s ≫ p` is an isomorphism, and `g = p ≫ (s ≫ p)⁻¹`. Restricted along `s`, the canonical
orientation `θ_p : ω_p ≅ Λ_X(d)[2d]` (`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso`) is
the section invariant isomorphism `𝒞(g, s) = Ls^* ω_g ≅ Λ_B(d)[2d]`
(`AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection`), through the identification
`ω_p ⟶ ω_g` (`AlgebraicGeometry.Etale.dualizingComplexSectionCompMap`):
```
Ls^* ω_p ──Ls^* θ_p──▶ Ls^*(Λ_X(d)[2d])
    │                          │ ≅
    ▼                          ▼
Ls^* ω_g ─────────────▶ Λ_B(d)[2d]
```
-/
theorem dualizingComplexTwistShiftIso_section :
    (L((s)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTwistShiftIso Λ p d aY).hom ≫
        (twistShiftConstantComplexBaseChangeIso Λ s d).hom =
      (L((s)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexSectionCompMap Λ p hg) ≫
        (sectionInvariantTwistShiftIsoOfSection Λ d g s hs (s ≫ p ≫ aY)).hom := by
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated aY
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (p ≫ aY)
  have : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated (s ≫ p ≫ aY)
  have : QuasiCompact p := HasCompactification.quasiCompact_of_locallyOfFiniteType p aY
  have := SmoothOfRelativeDimension.smooth d p
  have : HasInvertibleExponent Λ (pullback p p) := .of_hom (pullback.fst p p)
  have hsq := isPullback_section_diagonal p hg hs
  have sqV := isPullback_sectionGraphMap_fst p hg
  have hS := sectionInvariantTwistShiftIsoOfSection_baseChange Λ d (pullback.fst p p)
    (pullback.diagonal p) (pullback.diagonal_fst p) g s hs (sectionGraphMap p hg) hsq (p ≫ aY)
    (s ≫ p ≫ aY) (dualizingComplexBaseChangeIso Λ sqV d)
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_baseChange Λ sqV d
      (pullback.diagonal_fst p) hs hsq)
  have hC := leftDerivedUpperStar_map_sectionInvariantDiagonalIso_inv_sectionGraphMap (Λ := Λ) d
    hsq sqV
    (isPullback_id_sectionComp p hg)
  simp only [dualizingComplexTwistShiftIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc]
  rw [hS, show (L((s)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexSectionCompMap Λ p hg) = _ from
    hC.symm]
  simp only [Category.assoc]
  rfl

end Main

end AlgebraicGeometry.Etale
