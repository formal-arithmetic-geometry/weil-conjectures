/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RawRestrictedCohomologyComparisonCoefficient
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius

/-!
# Functions on the base act on the raw cohomology presheaf of `𝔾ₐ`

For a morphism `f : X ⟶ S` and an étale `S`-scheme `U`, a function `a ∈ Γ(U, 𝒪)` acts on the raw
cohomology `Hᵠ(U ×_S X, 𝔾ₐ)` (the value at `U` of the raw presheaf whose sheafification is
`Rᵠf_* 𝔾ₐ`) through multiplication by its pullback to `U ×_S X`. The map induced by the
Frobenius of `𝔾ₐ` is `p`-semilinear for this action.

## Main definitions

- `AlgebraicGeometry.Etale.gaRestrictedMul`: multiplication by `a` on the restriction of `𝔾ₐ`
  to `U ×_S X`.
- `AlgebraicGeometry.Etale.higherDirectImageGaSMul`: the action of `a` on the raw cohomology of
  `𝔾ₐ`.

## Main statements

- `AlgebraicGeometry.Etale.higherDirectImageGaSMul_comp_frobenius`: `F (a x) = aᵖ F x`.

## Implementation details

The action is transported along the evaluation comparison
`rawRestrictedCohomologyComparisonIso`, which identifies the raw derived `Hom` presentation with
the cohomology of the restriction of `𝔾ₐ` to `U ×_S X`, from the map induced on cohomology by
`gaRestrictedMul`. Semilinearity follows from the naturality of the comparison in the
coefficient sheaf and from `F (a x) = aᵖ F x` on `𝔾ₐ` itself.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace AlgebraicGeometry.Etale

open Scheme

variable {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Etale)

instance : Etale (pullback.snd U.hom f) := by
  have := U.prop
  infer_instance

/-- Multiplication by a function `a ∈ Γ(U, 𝒪)` on the restriction of `𝔾ₐ` to the étale
`X`-scheme `U ×_S X`: under `snd^* 𝔾ₐ ≅ 𝔾ₐ` it is multiplication by `fst^* a`. -/
noncomputable def gaRestrictedMul (a : Γ(U.left, ⊤)) :
    (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).obj X.gaSheaf ⟶
      (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).obj X.gaSheaf :=
  upperStarGaSheafToGaSheaf (pullback.snd U.hom f) ≫ gaMul ((pullback.fst U.hom f).appTop a) ≫
    inv (upperStarGaSheafToGaSheaf (pullback.snd U.hom f))

/-- The Frobenius of `𝔾ₐ`, restricted to `U ×_S X`, is semilinear for `gaRestrictedMul`. -/
lemma gaRestrictedMul_comp_upperStar_map_gaFrobenius (p : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (a : Γ(U.left, ⊤)) :
    gaRestrictedMul f U a ≫
        (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).map (X.gaFrobenius p hp) =
      (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).map (X.gaFrobenius p hp) ≫
        gaRestrictedMul f U (a ^ p) := by
  have hF : (upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).map (X.gaFrobenius p hp) =
      upperStarGaSheafToGaSheaf (pullback.snd U.hom f) ≫
        (pullback U.hom f).gaFrobenius p ((pullback.snd U.hom f).natCast_eq_zero_of_base hp) ≫
        inv (upperStarGaSheafToGaSheaf (pullback.snd U.hom f)) := by
    rw [← upperStar_map_gaFrobenius_comp_upperStarGaSheafToGaSheaf_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  simp only [hF, gaRestrictedMul, Category.assoc, IsIso.inv_hom_id_assoc,
    reassoc_of% gaMul_comp_gaFrobenius, map_pow]

variable (q : ℕ)

/-- **Functions on the base act on the raw cohomology of `𝔾ₐ`.** For an étale `S`-scheme `U`, a
function `a ∈ Γ(U, 𝒪)` acts on `Hᵠ(U ×_S X, 𝔾ₐ)`, presented as raw derived `Hom`, by the map
induced on cohomology by multiplication by `a` on `𝔾ₐ` over `U ×_S X`. -/
noncomputable def higherDirectImageGaSMul (a : Γ(U.left, ⊤)) :
    (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) ⟶
      (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) :=
  (rawRestrictedCohomologyComparisonIso f q X.gaSheaf U).hom ≫
    (cohomology AddCommGrpCat.{u + 1} (pullback U.hom f) (q : ℤ)).map
      (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (gaRestrictedMul f U a))) ≫
    (rawRestrictedCohomologyComparisonIso f q X.gaSheaf U).inv

/-- The map induced by the Frobenius of `𝔾ₐ` on the raw cohomology presheaf is semilinear for
the action `higherDirectImageGaSMul` of functions on the base: `F (a x) = aᵖ F x`. -/
lemma higherDirectImageGaSMul_comp_frobenius (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0)
    (a : Γ(U.left, ⊤)) :
    higherDirectImageGaSMul f U q a ≫
        (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U) =
      (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U) ≫
        higherDirectImageGaSMul f U q (a ^ p) := by
  let e := rawRestrictedCohomologyComparisonIso f q X.gaSheaf U
  let ρ := (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U)
  let Φ : rawAffineRestrictedCohomology f q X.gaSheaf U ⟶
      rawAffineRestrictedCohomology f q X.gaSheaf U :=
    (cohomology AddCommGrpCat.{u + 1} (pullback U.hom f) (q : ℤ)).map
    (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map
      ((upperStar AddCommGrpCat.{u + 1} (pullback.snd U.hom f)).map (X.gaFrobenius p hp))))
  let M (b : Γ(U.left, ⊤)) :
      rawAffineRestrictedCohomology f q X.gaSheaf U ⟶
        rawAffineRestrictedCohomology f q X.gaSheaf U :=
    (cohomology AddCommGrpCat.{u + 1} (pullback U.hom f) (q : ℤ)).map
    (DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (gaRestrictedMul f U b)))
  have hR : ρ ≫ e.hom = e.hom ≫ Φ :=
    abelianHigherDirectImageRawPresheafMap_app_comp_rawRestrictedCohomologyComparison f q _ U
  have hR' : e.inv ≫ ρ = Φ ≫ e.inv := by
    simp only [Iso.inv_comp_eq, ← reassoc_of% hR, Iso.hom_inv_id, Category.comp_id]
  have hM : M a ≫ Φ = Φ ≫ M (a ^ p) := by
    have h := congrArg (CochainComplex.singleFunctor _ 0 ⋙ DerivedCategory.Q ⋙
      cohomology AddCommGrpCat.{u + 1} (pullback U.hom f) (q : ℤ)).map
      (gaRestrictedMul_comp_upperStar_map_gaFrobenius f U p hp a)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  change (e.hom ≫ M a ≫ e.inv) ≫ ρ = ρ ≫ e.hom ≫ M (a ^ p) ≫ e.inv
  simp only [Category.assoc, hR', reassoc_of% hM, reassoc_of% hR]

end AlgebraicGeometry.Etale
