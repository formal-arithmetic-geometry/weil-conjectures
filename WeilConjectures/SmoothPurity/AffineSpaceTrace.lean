/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.AffineSpaceEmbedding
public import WeilConjectures.EtaleCohomology.PoincareDuality.AffineSpaceTrace
public import WeilConjectures.PoincareDuality.Biduality.CoefficientChange
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsShriekCounit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralToPadicAlgClUpperShriekCompatibility
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionConservative
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperShriekCanonical
public import WeilConjectures.SmoothPurity.Defs
public import WeilConjectures.TraceFormula.Basic

/-!
# The trace map of affine space with `ℚ̄_ℓ`-coefficients

Let `a : 𝔸ʳ_k ⟶ Spec k` be affine space over a field `k` of characteristic `p ≠ ℓ`. The trace
map `Tr_a : Ra_! ℚ̄_ℓ(r)[2r] ⟶ ℚ̄_ℓ` on bounded constructible `ℚ̄_ℓ`-complexes
(`AlgebraicGeometry.ProEtale.CondensedRing.smoothTrace`) is an isomorphism: the isomorphism
`RΓ_c(𝔸ʳ, ℚ̄_ℓ) ≅ ℚ̄_ℓ(-r)[-2r]` is the trace map for compactly supported cohomology.

## Main statements

- `AlgebraicGeometry.ProEtale.CondensedRing.isIso_counit_affineSpace`: the counit
  `Ra_! Ra^! ℚ̄_ℓ ⟶ ℚ̄_ℓ` is an isomorphism.
- `AlgebraicGeometry.ProEtale.CondensedRing.isIso_smoothTrace_affineSpace`: the trace map
  `Ra_! ℚ̄_ℓ(r)[2r] ⟶ ℚ̄_ℓ` is an isomorphism.

## Implementation details

The counit is an isomorphism with finite coefficients `𝒪_E ⧸ ℓ`
(`AlgebraicGeometry.Etale.isIso_rightDerivedUpperShriekAdjunction_counit_affineSpace`). Reduction
modulo `ℓ` carries the counit of `𝒪_E`-complexes to it and reflects isomorphisms, and extension of
scalars `𝒪_E ⟶ ℚ̄_ℓ` carries the counit of `𝒪_E`-complexes to the counit of `ℚ̄_ℓ`-complexes.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (r : ℕ)

/-- With coefficients `𝒪_E`, the counit `Ra_! Ra^! 𝒪_E ⟶ 𝒪_E` of affine space
`a : 𝔸ʳ_k ⟶ Spec k` is an isomorphism. -/
theorem PadicIntegersRingObj.isIso_counit_affineSpace (E : PadicAlgCl.FiniteIntermediateField ℓ) :
    IsIso ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.1
      (toPoint (affineSpaceOver k r))).counit.app (𝟙_ _)) := by
  let f : affineSpaceOver k r ⟶ point k :=
    Over.homMk (𝔸(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k)) (Category.comp_id _)
  rw [toPoint_ext (toPoint _) f]
  have := HasCompactification.of_over f
  let e := etaleReductionLowerShriekIsoOfCompactification ℓ E.1 1 (compactificationOverField f)
  have h₁ : IsIso ((Etale.rightDerivedUpperShriekAdjunction _ f.left).counit.app
      ((etaleReduction ℓ E.1 1 (point k)).obj (𝟙_ _))) := by
    have : IsIso ((Etale.rightDerivedUpperShriekAdjunction _ f.left).counit.app (𝟙_ _)) :=
      Etale.isIso_rightDerivedUpperShriekAdjunction_counit_affineSpace
        (Λ := integersModPowCoeff.{u} ℓ E.1 1) (ULift.{u} (Fin r)) (Spec (.of k))
    exact (Etale.rightDerivedUpperShriekAdjunction _ f.left).isIso_counit_app_of_iso'
      (etaleReductionUnitIso ℓ E.1 1 (point k)).symm
  have h₂ := isIso_mateEquiv_etaleReductionLowerShriekIsoOfCompactification ℓ E.1 1
    (compactificationOverField f)
  have h := hom_app_comp_map_mateEquiv_app_comp_counit
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.1 f)
    (Etale.rightDerivedUpperShriekAdjunction _ f.left) e (𝟙_ _)
  have : IsIso ((etaleReduction ℓ E.1 1 (point k)).map
      ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.1 f).counit.app
        (𝟙_ _))) := by
    rw [← h]
    infer_instance
  exact isIso_of_isIso_etaleReduction_map ℓ E.1 one_ne_zero _ this

/-- The counit `Ra_! Ra^! ℚ̄_ℓ ⟶ ℚ̄_ℓ` of affine space `a : 𝔸ʳ_k ⟶ Spec k` is an isomorphism. -/
theorem isIso_counit_affineSpace :
    IsIso ((boundedConstructibleUpperShriekAdjunction ℓ (toPoint (affineSpaceOver k r))).counit.app
      (𝟙_ _)) := by
  let f := toPoint (affineSpaceOver k r)
  suffices ∀ E : PadicAlgCl.FiniteIntermediateField ℓ,
      IsIso ((boundedConstructibleUpperShriekAdjunction ℓ f).counit.app (𝟙_ _)) from
    this ⟨⊥, inferInstance⟩
  intro E
  let T := boundedConstructibleExtendScalars (point k).left ℓ E ⋙
    boundedConstructibleToPadicAlgCl (point k).left ℓ E
  have := PadicIntegersRingObj.isIso_counit_affineSpace ℓ k r E
  have h := boundedConstructibleLowerShriekIntegersToPadicAlgClIso_inv_app_comp_counit ℓ E f
    (𝟙_ _)
  have : IsIso (mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.1 f)
      (boundedConstructibleUpperShriekAdjunction ℓ f)
      (TwoSquare.mk _ _ _ _ (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).hom)) :=
    isIso_boundedConstructibleUpperShriekIntegersToPadicAlgCl ℓ E f
  have hT : IsIso ((boundedConstructibleUpperShriekAdjunction ℓ f).counit.app (T.obj (𝟙_ _))) :=
    IsIso.of_isIso_fac_left ((Category.assoc _ _ _).trans h)
  have : IsIso ((boundedConstructibleUpperShriekAdjunction ℓ f).counit.app
      ((constructibleToPadicAlgCl (point k).left ℓ E).obj
        ((boundedConstructibleExtendScalars (point k).left ℓ E).obj (𝟙_ _)))) := hT
  exact (boundedConstructibleUpperShriekAdjunction ℓ f).isIso_counit_app_of_iso'
    ((constructibleToPadicAlgCl (point k).left ℓ E).mapIso
        (Functor.Monoidal.εIso (boundedConstructibleExtendScalars (point k).left ℓ E)).symm ≪≫
      (Functor.Monoidal.εIso (constructibleToPadicAlgCl (point k).left ℓ E)).symm)

/-- **The trace map of affine space is an isomorphism**: for affine space `a : 𝔸ʳ_k ⟶ Spec k`,
the trace map `Tr_a : Ra_! ℚ̄_ℓ(r)[2r] ⟶ ℚ̄_ℓ` is an isomorphism, so that
`RΓ_c(𝔸ʳ, ℚ̄_ℓ) ≅ ℚ̄_ℓ(-r)[-2r]` is given by the trace map. -/
theorem isIso_smoothTrace_affineSpace :
    IsIso (smoothTrace ℓ (toPoint (affineSpaceOver k r)) r) := by
  have := isIso_counit_affineSpace ℓ k r
  have : SmoothOfRelativeDimension r (toPoint (affineSpaceOver k r)).left := by
    rw [toPoint_left]
    infer_instance
  rw [smoothTrace_eq]
  infer_instance

end AlgebraicGeometry.ProEtale.CondensedRing
