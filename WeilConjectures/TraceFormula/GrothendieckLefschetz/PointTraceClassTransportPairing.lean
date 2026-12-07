/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag
import WeilConjectures.Tactic.ExactByKernel

/-!
# The Künneth–Verdier isomorphism on the point as a transpose

For `K ∈ Dctf(s, Λ)` on the point `s = Spec Ω`, the inverse of the Künneth–Verdier isomorphism
`κ : K ⊠ 𝔻K ≅ RHom(Lp₂^* K, Rp₁^! K)` followed by the pairing
`Lp₂^* K ⊗ (Lp₁^* K ⊗ Lp₂^* 𝔻K) ⟶ Lp₁^* K ⊗ Lp₂^* ω ≅ Rp₁^! K` is the evaluation
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph_kunnethVerdierIso_inv_pairing`).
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


set_option hygiene false in
/-- The object `Lp₂^* K` of `D(s ×_s s)`. -/
local notation "𝔄" => (L((pullback.snd (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj K

set_option hygiene false in
/-- The object `Rp₁^! K` of `D(s ×_s s)`. -/
local notation "𝔅" => (R(pullback.fst (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))^![Λ]).obj K

set_option hygiene false in
/-- The object `RHom(Lp₂^* K, Rp₁^! K)` of `D(s ×_s s)`. -/
local notation "𝔥" => (RHom(pullback (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))[ModuleCat.{u + 1} Λ].obj (op 𝔄)).obj 𝔅

set_option hygiene false in
/-- The object `Lp₁^* K ⊗ Lp₂^* 𝔻K` of `D(s ×_s s)`. -/
local notation "𝔓" => (L((pullback.fst (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj K ⊗
    (L((pullback.snd (𝟙 (Spec (CommRingCat.of Ω)))
      (𝟙 (Spec (CommRingCat.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
        ((verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K))

namespace CohomologicalCorrespondence

section Point

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable [HasInvertibleExponent Λ 𝔰]

/-- The inverse of the Künneth–Verdier isomorphism followed by the pairing
`Lp₂^* K ⊗ (Lp₁^* K ⊗ Lp₂^* 𝔻K) ⟶ Lp₁^* K ⊗ Lp₂^* ω ≅ Rp₁^! K` is the evaluation of
`RHom(Lp₂^* K, Rp₁^! K)`. -/
lemma pointGraph_kunnethVerdierIso_inv_pairing
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) 𝔰 K) :
    𝔄 ◁ ((kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).inv : 𝔥 ⟶ 𝔓) ≫
      ((α_ ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))).inv ≫
          (β_ ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ▷
              (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K) ≫
          (α_ ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))).hom ≫
          (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ◁
            μ (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])) K (𝔇 K) ≫
          (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ◁
            (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ (𝟙 𝔰) K) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).inv) =
      ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄).counit.app 𝔅 : 𝔄 ⊗ 𝔥 ⟶ 𝔅) := by
  sorry

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
