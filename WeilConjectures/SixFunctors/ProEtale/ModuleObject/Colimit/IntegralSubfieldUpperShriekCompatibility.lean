/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralSubfieldBiproductUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.SubfieldUpperShriekCompatibility
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProperLowerStarLeftAdjoint

/-!
# Extension of scalars along `𝒪_E ⟶ 𝒪_F` commutes with `g^!` for proper `g`

Let `E ≤ F` be finite subextensions of `ℚ̄_ℓ / ℚ_ℓ`, with rings of integers `𝒪_E ⊆ 𝒪_F`, and
`g : Z ⟶ Y` a proper morphism of separated `k`-schemes of finite type. The (Push) comparison
`ProEtale.CondensedRing.boundedConstructibleLowerStarExtendScalarsIntegralSubfield`
`Rg_*^{𝒪_E} ⋙ T_Y ≅ T_Z ⋙ Rg_*^{𝒪_F}` is an isomorphism; we show that its mate
`Rg^!_{𝒪_E} ⋙ T_Z ⟶ T_Y ⋙ Rg^!_{𝒪_F}` under the adjunctions `Rg_* ⊣ Rg^!` is an isomorphism as
well (`isIso_mateEquiv_boundedConstructibleLowerStarExtendScalarsIntegralSubfield`).

As for finite extensions of fields, the proof uses that the monads `Res ∘ T` are biproduct powers
`K ↦ K ^ d`, via an `𝒪_E`-basis of `𝒪_F`
(`ProEtale.CondensedRing.exists_isIso_biproductDesc_unit_smul_integralSubfield`), compatibly with
`Rg_*`, which is `𝒪_F`-linear; see
`CategoryTheory.Adjunction.isIso_mateEquiv_inv_of_isIso_biproductDesc_unit`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

attribute [local instance] padicIntegersModLinear

variable (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F)
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {Z Y : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (g : Z ⟶ Y)

/-- **`g^!` commutes with extension of scalars along `𝒪_E ⟶ 𝒪_F`**, for a proper morphism `g`:
the mate `Rg^!_{𝒪_E} ⋙ T_Z ⟶ T_Y ⋙ Rg^!_{𝒪_F}` of the inverse of (Push) under the adjunctions
`Rg_* ⊣ Rg^!` is an isomorphism. -/
theorem isIso_mateEquiv_boundedConstructibleLowerStarExtendScalarsIntegralSubfield
    [IsProper g.left] :
    IsIso (mateEquiv
      (Adjunction.ofIsLeftAdjoint (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val g))
      (Adjunction.ofIsLeftAdjoint (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g))
      (TwoSquare.mk (boundedConstructibleExtendScalarsIntegralSubfield Z.left ℓ h)
        (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val g)
        (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g)
        (boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h)
        (inv (boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h g)))) := by
  have := noetherianSpace_left_of_over Z
  have := noetherianSpace_left_of_over Y
  have hex := exists_isIso_biproductDesc_unit_smul_integralSubfield.{u} ℓ h
  obtain ⟨d, hex⟩ := hex
  obtain ⟨b, hb⟩ := hex
  have := (Adjunction.ofIsLeftAdjoint
    (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val g)).right_adjoint_additive
  have := linear_boundedConstructibleLowerStar_padicIntegers ℓ F g
  have hμ (i : Fin d) (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ F.val⟧) :=
    boundedConstructibleLowerStar_map_smul_id_padicIntegers ℓ F g (b i) K
  have hZ (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) := hb Z.left K
  have hY (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) := hb Y.left K
  have H := Adjunction.isIso_mateEquiv_inv_of_isIso_biproductDesc_unit
    (boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction Z.left ℓ h)
    (boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction Y.left ℓ h)
    (Adjunction.ofIsLeftAdjoint (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val g))
    (Adjunction.ofIsLeftAdjoint (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g))
    (boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso ℓ h g)
    (TwoSquare.mk _ _ _ _ (boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h g))
    (Equiv.apply_symm_apply _ _)
    (fun i ↦ (Linear.toCatCenter (PadicAlgCl.integers ℓ F.val) _ (b i)).asHom)
    (fun i ↦ (Linear.toCatCenter (PadicAlgCl.integers ℓ F.val) _ (b i)).asHom)
    hμ hZ hY
  with_reducible exact H

end AlgebraicGeometry.ProEtale.CondensedRing
