/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationReductionSupports
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransition
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperShriekCanonical

/-!
# The change of level of the reduction comparison for `Ri^!`, `i` a closed immersion

Write `red_m` for the reduction modulo `ℓᵐ` of bounded constructible `𝒪_E`-complexes read on the
étale site (`ProEtale.CondensedRing.etaleReduction`), `β : Ψ(red_{n+1} K) ≅ red_n K`
(`ProEtale.CondensedRing.etaleReductionExtendScalarsIso`) for the change of level
`Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ`, and, for a morphism `g`, `γ_g : Rg_! ⋙ red ≅ red ⋙ Rg_!` and
its transpose `ζ_g : Rg^! ⋙ red ≅ red ⋙ Rg^!`
(`ProEtale.CondensedRing.etaleReductionLowerShriekIsoOfCompactification`,
`ProEtale.CondensedRing.etaleReductionUpperShriekIso`).

For a closed immersion `i`, the commutation `Ψ Ri_! ≅ Ri_! Ψ`
(`Etale.derivedExtendScalarsLowerShriekIso`) has a transpose `Ψ Ri^! ⟶ Ri^! Ψ`
(`Etale.derivedExtendScalarsUpperShriekMap`). This file shows that `ζ_i` is compatible with `β`
and with `Ψ Ri^! ⟶ Ri^! Ψ` as soon as `γ_i` is compatible with `β` and with `Ψ Ri_! ≅ Ri_! Ψ`
(`ProEtale.CondensedRing.map_etaleReductionUpperShriekIso_hom_app_comp_of_lowerShriek`). The
argument is a computation with transposes in plain categories
(`CategoryTheory.mateEquiv_app_comp_mateEquiv_app_comp_eq`).
-/

@[expose] public section

universe u

open CategoryTheory Category Limits

open scoped CategoryTheory.Obj

namespace CategoryTheory

variable {I₁ I₂ A₁ A₂ B₁ B₂ : Type*} [Category I₁] [Category I₂] [Category A₁] [Category A₂]
  [Category B₁] [Category B₂] {L : I₁ ⥤ I₂} {R : I₂ ⥤ I₁} {L' : A₁ ⥤ A₂} {R' : A₂ ⥤ A₁}
  {L'' : B₁ ⥤ B₂} {R'' : B₂ ⥤ B₁} (adj : L ⊣ R) (adj' : L' ⊣ R') (adj'' : L'' ⊣ R'')
  {r₁ : I₁ ⥤ A₁} {r₂ : I₂ ⥤ A₂} {s₁ : I₁ ⥤ B₁} {s₂ : I₂ ⥤ B₂} {Ψ₁ : A₁ ⥤ B₁} {Ψ₂ : A₂ ⥤ B₂}

/-- **Transposes of squares compatible with a change of coefficients.** Let `γ : L ⋙ r₂ ≅ r₁ ⋙ L'`,
`γ' : L ⋙ s₂ ≅ s₁ ⋙ L''` and `δ : L' ⋙ Ψ₂ ≅ Ψ₁ ⋙ L''` be compatible with `β_i : r_i ⋙ Ψ_i ≅ s_i`:
`δ⁻¹ ≫ Ψ₂(γ⁻¹) ≫ β₂ = L''(β₁) ≫ γ'⁻¹`. Then their transposes `ζ`, `ζ'` and `ξ` under the
adjunctions `L ⊣ R`, `L' ⊣ R'`, `L'' ⊣ R''` are compatible with `β`:
`Ψ₁(ζ) ≫ ξ ≫ R''(β₂) = β₁ ≫ ζ'`. -/
lemma mateEquiv_app_comp_mateEquiv_app_comp_eq (γ : L ⋙ r₂ ≅ r₁ ⋙ L')
    (γ' : L ⋙ s₂ ≅ s₁ ⋙ L'') (δ : L' ⋙ Ψ₂ ≅ Ψ₁ ⋙ L'') (β₁ : r₁ ⋙ Ψ₁ ≅ s₁)
    (β₂ : r₂ ⋙ Ψ₂ ≅ s₂)
    (h : ∀ M, δ.inv.app (r₁.obj M) ≫ Ψ₂.map (γ.inv.app M) ≫ β₂.hom.app (L.obj M) =
      L''.map (β₁.hom.app M) ≫ γ'.inv.app M) (K : I₂) :
    Ψ₁.map ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ γ.inv)).app K) ≫
        (mateEquiv adj' adj'' (TwoSquare.mk _ _ _ _ δ.inv)).app (r₂.obj K) ≫
        R''.map (β₂.hom.app K) =
      β₁.hom.app (R.obj K) ≫ (mateEquiv adj adj'' (TwoSquare.mk _ _ _ _ γ'.inv)).app K := by
  apply (adj''.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, assoc]
  have hc := mateEquiv_counit adj adj' (TwoSquare.mk _ _ _ _ γ.inv) K
  have hc' := mateEquiv_counit adj adj'' (TwoSquare.mk _ _ _ _ γ'.inv) K
  have hc'' := mateEquiv_counit adj' adj'' (TwoSquare.mk _ _ _ _ δ.inv) (r₂.obj K)
  have hδ := δ.inv.naturality ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ γ.inv)).app K)
  have hβ := β₂.hom.naturality (adj.counit.app K)
  simp only [TwoSquare.mk, Functor.id_obj, Functor.comp_obj, Functor.comp_map] at hc hc' hc'' hδ hβ
  rw [adj''.counit_naturality, reassoc_of% hc'', reassoc_of% hδ, ← Ψ₂.map_comp_assoc, hc,
    Ψ₂.map_comp_assoc, hβ, reassoc_of% (h (R.obj K)), hc']

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.CondensedRing

open PadicAlgCl (integersModPowULiftTransition integersModPowULiftTransition_surjective
  ker_integersModPowULiftTransition)
open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {Z W : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
  (i : Z ⟶ W) [IsClosedImmersion i.left]

attribute [local instance] HasCompactification.of_over

/-- **The reduction comparison for `Ri^!` is compatible with the change of level**, for a closed
immersion `i`, as soon as the one for `Ri_!` is. Suppose that, for every `M`, the commutation
`Ψ Ri_! ≅ Ri_! Ψ` (`Etale.derivedExtendScalarsLowerShriekIso`), followed by `Ψ` of
`γ_i : Ri_! ⋙ red ≅ red ⋙ Ri_!` at level `n + 1`
(`etaleReductionLowerShriekIsoOfCompactification` for `compactificationOverField i`) and by `β`,
is `Ri_!(β)` followed by `γ_i` at level `n`. Then, for every `K`, `Ψ` of
`ζ_i : Ri^! ⋙ red ≅ red ⋙ Ri^!` at level `n + 1` (`etaleReductionUpperShriekIso`), followed by
`Ψ Ri^! ⟶ Ri^! Ψ` (`Etale.derivedExtendScalarsUpperShriekMap`) and `Ri^!(β)`, is `β` followed by
`ζ_i` at level `n`. -/
theorem map_etaleReductionUpperShriekIso_hom_app_comp_of_lowerShriek
    (h : ∀ M : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (Etale.derivedExtendScalarsLowerShriekIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) i.left).inv.app
          ((etaleReduction ℓ E (n + 1) Z).obj M) ≫
        (integersModPowDerivedExtendScalars ℓ E n W.left).map
          ((etaleReductionLowerShriekIsoOfCompactification ℓ E (n + 1)
            (compactificationOverField i)).inv.app M) ≫
        (etaleReductionExtendScalarsIso ℓ E n W).hom.app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E i).obj M) =
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          i.left).map ((etaleReductionExtendScalarsIso ℓ E n Z).hom.app M) ≫
        (etaleReductionLowerShriekIsoOfCompactification ℓ E n
          (compactificationOverField i)).inv.app M)
    (K : Dᵇc(W.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (integersModPowDerivedExtendScalars ℓ E n Z.left).map
        ((etaleReductionUpperShriekIso ℓ E (n + 1) i).hom.app K) ≫
      (Etale.derivedExtendScalarsUpperShriekMap
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) i.left).app
        ((etaleReduction ℓ E (n + 1) W).obj K) ≫
      (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E n) i.left).map
        (etaleReductionExtendScalarsIsoApp ℓ E n W K).hom =
    (etaleReductionExtendScalarsIso ℓ E n Z).hom.app _ ≫
      (etaleReductionUpperShriekIso ℓ E n i).hom.app K := by
  rw [← etaleReductionExtendScalarsIso_app, Iso.app_hom, etaleReductionUpperShriekIso_hom,
    etaleReductionUpperShriekIso_hom]
  exact mateEquiv_app_comp_mateEquiv_app_comp_eq _ _ _ _ _ _ _ _ h K

end AlgebraicGeometry.ProEtale.CondensedRing
