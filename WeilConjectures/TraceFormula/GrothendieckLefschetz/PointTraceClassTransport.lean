/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassTransportExchange
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassTransportMate
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassTransportPairing
public import WeilConjectures.CategoryTheory.Monoidal.Closed.MateTransport
import WeilConjectures.Tactic.ExactByKernel

/-!
# The transport of the coefficient of the graph correspondence on the point

Let `s = Spec Ω`, `Λ` a finite ring of exponent invertible in `Ω` and `K ∈ Dctf(s, Λ)`. For the
graph correspondence `(𝟙, 𝟙)` on `s` with coefficient `ψ : L(𝟙)^* K ⟶ K`, this file shows that
the mate of the coefficient followed by the external duality isomorphism, transported along `Lδ^*`
and paired through the inverse of the Künneth–Verdier isomorphism, gives back `ψ`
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
  refine Functor.LaxMonoidal.tensorHom_comp_μ_comp_map_eq_of_mate (𝔏δ)
    (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) K)
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((𝔏δ).obj ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K))).homEquiv _ _
        ((ρ_ _).hom ≫ pointGraphDiagonalCoeff ψ))
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((𝔏δ).obj ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K))).counit.app
        ((R(δ𝔰)^![Λ]).obj ((R(p₁𝔰)^![Λ]).obj K)) :
      (𝔏δ).obj ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ⊗ _ ⟶ _)
    (pointGraphDiagonalCoeff ψ) ?hm
    (rightDerivedUpperShriekDerivedHomIso Λ δ𝔰 ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
      ((R(p₁𝔰)^![Λ]).obj K)).inv
    ((pointDiagonalUpperShriekIso Λ Ω).hom.app
      ((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ].obj
        (op ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K))).obj ((R(p₁𝔰)^![Λ]).obj K)))
    ((pointDiagonalUpperShriekIso Λ Ω).hom.app ((R(p₁𝔰)^![Λ]).obj K))
    ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)).counit.app ((R(p₁𝔰)^![Λ]).obj K) :
        (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗ _ ⟶ _) ?hχ
    ((R(δ𝔰)^![Λ]).map (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).inv)
    ((pointDiagonalUpperShriekIso Λ Ω).hom.app (𝔈 K) :
      _ ⟶ (𝔏δ).obj ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)))
    ((kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).inv :
      _ ⟶ (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
        (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)) ?hκ _ ?hp _ ?hz _
    (((rightDerivedUpperShriekCompIso Λ δ𝔰 p₁𝔰).app K).inv ≫
      ((rightDerivedUpperShriekIsoOfEq (Λ := Λ) (pullback.diagonal_fst (𝟙 𝔰))).app K).hom ≫
      (rightDerivedUpperShriekIdIso Λ 𝔰).hom.app K) ?hφ _ ?hr
  case hm =>
    exact ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) _).homEquiv_counit _ _ _).symm.trans
      (Equiv.symm_apply_apply _ _)
  case hχ => exact_by_kernel pointDiagonal_derivedHomIso_inv_comp_counit (Λ := Λ) (Ω := Ω) (K := K)
  case hκ =>
    exact_by_kernel map_kunnethVerdierIso_inv_comp_pointDiagonalUpperShriekIso
      (Ω := Ω) hK
  case hp => exact_by_kernel pointGraph_kunnethVerdierIso_inv_pairing (Ω := Ω) hK
  case hz => exact_by_kernel pointGraph_mate_comp_verdierDualityIso_hom hK ψ
  case hφ =>
    exact_by_kernel pointDiagonalUpperShriekIso_hom_app_comp_pointDiagonalUpperShriekFstIso_hom
      (Λ := Λ) (Ω := Ω) (K := K)
  case hr => exact_by_kernel inv_comp_pointGraphDiagonalCoeff_comp ψ

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
