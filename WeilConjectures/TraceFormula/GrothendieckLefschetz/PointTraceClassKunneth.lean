/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag

/-!
# The exceptional Künneth isomorphism on the point

Let `s = Spec Ω`, `Λ` a finite ring of exponent invertible in `Ω` and `δ : s ⟶ s ×_s s` the
diagonal. This file computes the inverse of the exceptional Künneth isomorphism
`Rp₁^! K ≅ K ⊠ ω_s` transported along `Lδ^*`: it is `K ⊗ ω_s ≅ K ⊗ Λ_s ≅ K`
(`AlgebraicGeometry.Etale.pointDiagonal_μ_rightDerivedUpperShriekPullbackFstIso_inv`).

## Implementation details

The computation is not yet proved. The exceptional Künneth isomorphism is built from the inverses
of the tensor map of `Rp₁^!` (the mate of the projection formula) and of the base change map. The
identification `Lδ^* Rp₁^! ≅ 𝟭` is the exceptional base change map of the square
`δ ≫ p₁ = 𝟙 ≫ 𝟙` followed by `R(𝟙)^! ≅ 𝟭`; through it, the tensor map of `Rp₁^!` reduces to the
one of `R(𝟙)^!`, which is the identity, and the base change part reduces, by horizontal pasting
of base change squares, to the base change map of the identity square.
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

section Transport

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  (K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ)))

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
  sorry

end Transport

end AlgebraicGeometry.Etale
