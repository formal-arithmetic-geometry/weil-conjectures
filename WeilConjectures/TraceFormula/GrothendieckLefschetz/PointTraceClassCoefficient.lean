/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag

/-!
# The coefficient of the graph correspondence on the point

Let `s = Spec Ω`, `Λ` a finite ring of exponent invertible in `Ω` and `K ∈ Dctf(s, Λ)`. For the
graph correspondence `(𝟙, 𝟙)` on `s` with coefficient `ψ : L(𝟙)^* K ⟶ K`, the mate of the
coefficient followed by the external duality isomorphism is a coevaluation `Λ_s ⟶ Rδ^!(K ⊠ 𝔻K)`;
read through `Rδ^! ≅ Lδ^*` and `Lδ^*(K ⊠ 𝔻K) ≅ K ⊗ 𝔻K`, it satisfies the zigzag identity with
the evaluation twisted by `ψ`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph_zigzag`). This is obtained by
transport along the monoidal functor `Lδ^*`
(`CategoryTheory.MonoidalCategory.zigzag_eq_of_transport_tensor`) from the computation of the
transported coefficient
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph_transport`).

## Implementation details

`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph_transport` is not yet proved. The
Künneth–Verdier isomorphism `κ` is the transpose of the pairing of the statement
(`CategoryTheory.curry_eq_externalHomMap_comp`, once `RHom(Λ, M) ≅ M` and `Λ ⊠ N ≅ Lp₂^* N` are
identified with `CategoryTheory.MonoidalClosed.unitNatIso` and `CategoryTheory.unitExternalMap`).
By naturality of `Rδ^! ≅ Lδ^*`, `Rδ^! κ⁻¹` cancels against the pairing, leaving the evaluation of
`Rδ^! RHom(Lp₂^* K, Rp₁^! K) ≅ RHom(Lδ^* Lp₂^* K, Rδ^! Rp₁^! K)`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso`). For the isomorphism `δ` this
comparison of right adjoints is, through `Rδ^! ≅ Lδ^*`, the closed structure of the monoidal
functor `Lδ^*`: both come from the identification of the projection formula of `Rδ_!` with the
monoidal structure of `L(δ⁻¹)^*`. What remains is the evaluation of the transpose `curry' u` of
the coefficient `u`, which is `u` read through the composition isomorphisms `Lδ^* Lp₂^* ≅ L(𝟙)^*`
and `Rδ^! Rp₁^! ≅ R(𝟙)^!`, and `u` read through `R(𝟙)^! ≅ 𝟭` is `ψ`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.coeff_graphOfLeftDerived_comp`).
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

variable [HasInvertibleExponent Λ 𝔰]

/-- **The transport of the coefficient on the point**: the mate of the coefficient `ψ` of the
graph correspondence `(𝟙, 𝟙)` followed by the external duality isomorphism, transported along
`Lδ^*` and paired through the inverse of the Künneth–Verdier isomorphism, is `ψ`. -/
lemma pointGraph_transport (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) 𝔰 K)
    (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (ρ_ K).inv ≫
      ((pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) K).inv ⊗ₘ
        (((pointGraph ψ).mate ≫ ((pointGraph ψ).verdierDualityIso hK).hom) ≫
          (pointDiagonalUpperShriekIso Λ Ω).hom.app (𝔈 K) :
            𝟙_ _ ⟶ (𝔏δ).obj
              ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
                (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)))) ≫
      μ (𝔏δ) ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗ (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)) ≫
      (𝔏δ).map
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
          (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).inv) ≫
      (pointDiagonalUpperShriekFstIso K).hom =
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).inv.app K ≫ ψ := by
  sorry

/-- **The twisted zigzag identity on the point**: the mate of the coefficient of the graph
correspondence `(𝟙, 𝟙)` with coefficient `ψ` on the point followed by the external duality
isomorphism satisfies, read through `Rδ^! ≅ Lδ^*` and `Lδ^* (K ⊠ 𝔻K) ≅ K ⊗ 𝔻K`, the zigzag
identity with the evaluation twisted by `ψ`, read through `L(𝟙)^* ≅ 𝟭`. -/
theorem pointGraph_zigzag (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) 𝔰 K)
    (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (ρ_ K).inv ≫ K ◁ (((pointGraph ψ).mate ≫ ((pointGraph ψ).verdierDualityIso hK).hom) ≫
          (pointDiagonalUpperShriekIso Λ Ω).hom.app
          (externalProduct (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) K
            ((verdierDual Λ (𝟙 𝔰)).obj (op K))) ≫
          (diagonalUpperStarExternalProductIso (𝟙 𝔰) K ((verdierDual Λ (𝟙 𝔰)).obj (op K))).hom) ≫
        (α_ K K _).inv ≫ (β_ K K).hom ▷ _ ≫ (α_ K K _).hom ≫
        K ◁ (verdierDualEvaluation Λ (𝟙 𝔰) K ≫ (dualizingComplexIdIso Λ 𝔰).hom) ≫
        (ρ_ K).hom = (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).inv.app K ≫ ψ :=
  zigzag_eq_of_transport_tensor (𝔏δ)
    (μ (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])) K (𝔇 K))
    ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ (𝟙 𝔰) K))
    (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).inv _ rfl
    (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) K)
    (pointDiagonalUpperStarProjIso p₁𝔰 (pullback.diagonal_fst _) K).hom
    (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) _).hom
    (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) _).hom
    _ _ (pointDiagonalUpperShriekFstIso K).hom
    (((pointGraph ψ).mate ≫ ((pointGraph ψ).verdierDualityIso hK).hom) ≫
      (pointDiagonalUpperShriekIso Λ Ω).hom.app (𝔈 K) :
        𝟙_ _ ⟶ (𝔏δ).obj
          ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
            (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))) _ _
    (by simp only [diagonalUpperStarExternalProductIso_hom_point, Category.assoc])
    (pointDiagonal_μ_braiding K) (pointDiagonal_μ_evaluation K)
    (pointDiagonal_μ_rightDerivedUpperShriekPullbackFstIso_inv K) (pointGraph_transport hK ψ)

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
