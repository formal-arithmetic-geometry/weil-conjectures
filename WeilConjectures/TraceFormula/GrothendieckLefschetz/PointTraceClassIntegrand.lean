/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag

/-!
# The integrand of a Borel–Moore section on the point

Let `s = Spec Ω` and `Λ` a finite ring. For the graph correspondence `(𝟙, 𝟙)` on `s`, this file
computes the integrand of the Borel–Moore section of its fixed scheme induced by a morphism
`z : Λ_s ⟶ Rδ^! RΔ_* ω_s`: it is `z` read through `Rδ^! ≅ Lδ^*`, the counit of `Lδ^* ⊣ Rδ_*`
along the diagonal and `ω_s ≅ Λ_s`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClassOf_pointGraph`).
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

namespace CohomologicalCorrespondence

section Point

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- **The integrand on the point**: the integrand of the Borel–Moore section of the fixed scheme
of the graph correspondence `(𝟙, 𝟙)` on the point induced by `z : Λ_s ⟶ Rδ^! RΔ_* ω_s` is `z`
followed by `Rδ^! ≅ Lδ^*`, the counit of `LΔ^* ⊣ RΔ_*` and `ω_s ≅ Λ_s`. -/
theorem integrand_traceClassOf_pointGraph (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    (z : 𝟙_ _ ⟶ (R((pointGraph ψ).support)^![Λ]).obj
      ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))) :
    ((pointGraph ψ).traceClassOf z).integrand =
      z ≫ (pointDiagonalUpperShriekIso Λ Ω).hom.app
          ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) δ𝔰).counit.app
          (dualizingComplex Λ (𝟙 𝔰)) ≫
        (dualizingComplexIdIso Λ 𝔰).hom := by
  sorry

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
