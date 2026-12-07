/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag
public import WeilConjectures.CategoryTheory.IsoAppWrapper
import WeilConjectures.Tactic.ExactByKernel

/-!
# The exchange of `Rδ^!` with internal homs on the point

For the diagonal `δ : s ⟶ s ×_s s` of the point `s = Spec Ω`, the isomorphism
`Rδ^! RHom(Lp₂^* K, Rp₁^! K) ≅ RHom(Lδ^* Lp₂^* K, Rδ^! Rp₁^! K)` is, through `Rδ^! ≅ Lδ^*`,
the closed structure of the monoidal functor `Lδ^*`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointDiagonal_derivedHomIso_inv_comp_counit`).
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

/-- The isomorphism `Rδ^! RHom(Lp₂^* K, Rp₁^! K) ≅ RHom(Lδ^* Lp₂^* K, Rδ^! Rp₁^! K)` is
compatible, through `Rδ^! ≅ Lδ^*` and the monoidal structure of `Lδ^*`, with the evaluations. -/
lemma pointDiagonal_derivedHomIso_inv_comp_counit :
    (𝔏δ).obj 𝔄 ◁ ((rightDerivedUpperShriekDerivedHomIso Λ δ𝔰 𝔄 𝔅).inv ≫
        (pointDiagonalUpperShriekIso Λ Ω).hom.app 𝔥) ≫ μ (𝔏δ) 𝔄 𝔥 ≫
      (𝔏δ).map ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄).counit.app 𝔅 :
        𝔄 ⊗ 𝔥 ⟶ 𝔅) =
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) ((𝔏δ).obj 𝔄)).counit.app
        ((R(δ𝔰)^![Λ]).obj 𝔅) :
      (𝔏δ).obj 𝔄 ⊗ (RHom(𝔰)[ModuleCat.{u + 1} Λ].obj (op ((𝔏δ).obj 𝔄))).obj
        ((R(δ𝔰)^![Λ]).obj 𝔅) ⟶ _) ≫
      (pointDiagonalUpperShriekIso Λ Ω).hom.app 𝔅 := by
  sorry

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
