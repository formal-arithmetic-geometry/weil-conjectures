/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag
public import WeilConjectures.CategoryTheory.Adjunction.ExceptionalBaseChangePasteHoriz
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangePaste
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekCanonicalMaps
import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalPasteHoriz
import WeilConjectures.Tactic.ExactByKernel

/-!
# Exceptional base change on the diagonal of the point

Let `s = Spec Ω`, `Λ` a finite ring, `δ : s ⟶ s ×_s s` the diagonal and `p₁`, `p₂` the
projections of `s ×_s s`. This file records the cartesian squares `δ ≫ p₁ = 𝟙 ≫ 𝟙`,
`p₂ ≫ 𝟙 = p₁ ≫ 𝟙` and `𝟙 ≫ 𝟙 = 𝟙 ≫ 𝟙`, and shows that the exceptional base change maps of the
first two paste to the one of the third
(`AlgebraicGeometry.Etale.pointDiagonal_map_baseChangeMap_comp_baseChangeMap`).

## Implementation details

The horizontal pasting lemma
`AlgebraicGeometry.Etale.rightDerivedUpperShriekBaseChangeMap_paste_horiz` is restated in the
spelling of the derived pullbacks used on the point and checked by the kernel alone
(`exact_by_kernel`); this is kept in a file of its own for memory reasons.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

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

section Squares

variable {Ω : Type u} [Field Ω]

/-- The square `δ ≫ p₁ = 𝟙 ≫ 𝟙` of the point is cartesian. -/
lemma isPullback_pointDiagonal_fst :
    IsPullback (δ𝔰 : 𝔰 ⟶ pullback (𝟙 𝔰) (𝟙 𝔰)) (𝟙 𝔰) p₁𝔰 (𝟙 𝔰) :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The square `p₂ ≫ 𝟙 = p₁ ≫ 𝟙` of the point is cartesian. -/
lemma isPullback_point_snd_fst : IsPullback p₂𝔰 p₁𝔰 (𝟙 𝔰) (𝟙 𝔰) :=
  (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip

/-- The identity square of the point is cartesian. -/
lemma isPullback_point_id : IsPullback (𝟙 𝔰) (𝟙 𝔰) (𝟙 𝔰) (𝟙 𝔰) :=
  IsPullback.of_horiz_isIso ⟨rfl⟩

end Squares

/-- A morphism into `R (G N)` followed by `R` of `c.inv` and of `c.hom` at `N`. -/
private lemma comp_comp_map_inv_app_comp_map_hom_app {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ C} (R : C ⥤ D) (c : F ≅ G) (N : C) {Y Z : D} (f : Y ⟶ Z)
    (g : Z ⟶ R.obj (G.obj N)) :
    f ≫ g ≫ R.map (c.inv.app N) ≫ R.map (c.hom.app N) = f ≫ g := by
  rw [← R.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

/-- **Pasting of exceptional base change on the point**: `Lδ^*` of the exceptional base change
map of `p₂ ≫ 𝟙 = p₁ ≫ 𝟙`, followed by the one of `δ ≫ p₁ = 𝟙 ≫ 𝟙`, is the exceptional base change
map of the identity square, read through the composition isomorphisms of the derived pullbacks. -/
@[reassoc]
lemma pointDiagonal_map_baseChangeMap_comp_baseChangeMap
    (N : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔏δ).map ((rightDerivedUpperShriekBaseChangeMap Λ isPullback_point_snd_fst).app N) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ isPullback_pointDiagonal_fst).app
          ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N) =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ𝔰 p₂𝔰 (𝟙 𝔰)
          (pullback.diagonal_snd _).symm).inv.app ((R(𝟙 𝔰)^![Λ]).obj N) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ isPullback_point_id).app N ≫
        (R(𝟙 𝔰)^![Λ]).map ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) (𝟙 𝔰)
          (Category.comp_id _).symm).hom.app N) := by
  have hp : (rightDerivedUpperShriekBaseChangeMap Λ isPullback_point_id).app N =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ𝔰 p₂𝔰 (𝟙 𝔰)
          (pullback.diagonal_snd _).symm).hom.app ((R(𝟙 𝔰)^![Λ]).obj N) ≫
        (𝔏δ).map ((rightDerivedUpperShriekBaseChangeMap Λ isPullback_point_snd_fst).app N) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ isPullback_pointDiagonal_fst).app
          ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N) ≫
        (R(𝟙 𝔰)^![Λ]).map ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) (𝟙 𝔰)
          (Category.comp_id _).symm).inv.app N) := by
    exact_by_kernel rightDerivedUpperShriekBaseChangeMap_paste_horiz (Λ := Λ)
      isPullback_point_snd_fst isPullback_pointDiagonal_fst isPullback_point_id
      (Category.comp_id _).symm (pullback.diagonal_snd _).symm N
  rw [hp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  exact (comp_comp_map_inv_app_comp_map_hom_app (R(𝟙 𝔰)^![Λ])
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) (𝟙 𝔰) (Category.comp_id _).symm)
    N _ _).symm

end AlgebraicGeometry.Etale
