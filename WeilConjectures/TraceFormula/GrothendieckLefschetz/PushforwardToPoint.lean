/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethVerdierPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.VerdierDualEvaluation

/-!
# The pushforward of a correspondence to the point, finite coefficients

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a` and
`c = (C, c₁, c₂, u)` a cohomological correspondence on `K ∈ D(X_ét, Λ)` with proper pullback leg
`c₂`. The *pushforward of `c` to the point* `s = Spec Ω`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pushforwardToPoint`) is the graph
correspondence of `𝟙_s` on `Ra_! K` whose coefficient is the global operator of `c` before global
sections. This file states the compatibility of the integrands of the trace classes with this
pushforward
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClass_eq_pushforwardToPoint`)
and reduces it to the kernel sections on `X ×_s X` and `s ×_s s`: both integrands are the
integrands of the kernel sections
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClass_eq_kernelSection`), and
integrands are invariant under proper pushforward.

The kernel section is the kernel point `θ_c(u) : Λ_P ⟶ K ⊠ 𝔻_X K` followed by the evaluation
kernel and the trace of the diagonal. The pushforward along `q = a × a` of the kernel section is
the kernel section of the pushforward to the point
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pushforward_kernelSection_eq`), by two steps
through the Künneth map to the point `ρ : Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ Rq_* (K ⊠ 𝔻_X K)`:
* *maps into `P`*: `Rq_* θ_c(u)` is `θ_{c'}` followed by `ρ`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.unit_comp_map_kernelPoint_eq`);
* *evaluation*: `ρ` exchanges the evaluation kernels
  (`CohomologicalCorrespondence.kunnethPushforwardMap_comp_map_evaluationKernel`).

The step *maps into `P`* is reduced to the same statement for the kernel maps
`Λ_P ⟶ RHom(Lp₂^* K, Rp₁^! K)`, read through the pushforward map of internal homs
(`CohomologicalCorrespondence.unit_comp_map_kernelHom_comp_derivedHomPushforwardMap`,
not yet proved), and to the compatibility of the Künneth–Verdier isomorphisms with `ρ`
(`CohomologicalCorrespondence.kunnethPushforwardMap_comp_derivedHomPushforwardMap`), since `ρ` is
an isomorphism by the Künneth formula.

## Implementation details

The κ-free step
(`CohomologicalCorrespondence.unit_comp_map_kernelHom_comp_derivedHomPushforwardMap`) is open.
After uncurrying along `Lπ₂^* Ra_! K ⊗ - ⊣ RHom(Lπ₂^* Ra_! K, -)` and transposing along
`Rπ₁_! ⊣ Rπ₁^!`, both sides are morphisms `Rπ₁_! (Lπ₂^* Ra_! K ⊗ Λ) ⟶ Ra_! K`. The kernel map
of the pushforward to the point gives the global operator `T_c(u)`, read through
`Rπ₁_! Lπ₂^* ≅ 𝟭` (the graph correspondence on the point, as in
`CohomologicalCorrespondence.pointGraph_mate_comp_verdierDualityIso_hom`). The kernel map of `c`
is, after uncurrying, `Lp₂^* K ⟶ Rc_* Lc^* Lp₂^* K ≅ Rc_! Lc₂^* K ⟶ Rc_! Rc₁^! K ⟶ Rp₁^! K`, the
adjoint of the mate of `u` through `Rc^! RHom(A, B) ≅ RHom(Lc^* A, Rc^! B)`; its pushforward is
`T_c(u)` by the compatibility of the projection formulas and of the units with composition along
`c ≫ p₁ = c₁`, `(a × a) ≫ π₁ = p₁ ≫ a` and `c₁ ≫ a = c₂ ≫ a`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The *pushforward to the point* `s = Spec Ω` of a correspondence with proper pullback leg on
a proper scheme: the graph correspondence of `𝟙_s` on `(s, Ra_! K)` whose coefficient is the
global operator before global sections,
`L(𝟙)^* Ra_! K ≅ Ra_! K --T_c(u)--> Ra_! K`. -/
noncomputable abbrev pushforwardToPoint [IsProper c.c₂] :
    CohomologicalCorrespondence Λ (𝟙 (Spec (.of Ω))) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) :=
  graphOfLeftDerived (𝟙 _) (Category.comp_id _)
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) _).hom.app _ ≫ c.lowerShriekOperator)

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- **Maps into `P`, without the Künneth–Verdier isomorphisms**: the pushforward along
`a × a : X ×_s X ⟶ s ×_s s` of the kernel map `Λ_P ⟶ RHom(Lp₂^* K, Rp₁^! K)` of `c`, followed
by the pushforward map of internal homs, is the kernel map of the pushforward of `c` to the
point. -/
theorem unit_comp_map_kernelHom_comp_derivedHomPushforwardMap [IsProper c.c₂] :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).unit.app _ ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (prodMapStructure a)).hom ≫
            c.kernelHom) ≫
        derivedHomPushforwardMap a K =
      c.pushforwardToPoint.kernelHom := by
  sorry

omit [Finite Λ] in
/-- If `ρ` is invertible and `ρ ≫ F κ_X ≫ Φ = κ_S`, then `F κ_X⁻¹` is `Φ ≫ κ_S⁻¹ ≫ ρ`, so that
`ℓ ≫ F (x ≫ y) ≫ Φ = θ` gives `ℓ ≫ F (x ≫ y ≫ κ_X⁻¹) = (θ ≫ κ_S⁻¹) ≫ ρ`. -/
private lemma comp_map_inv_eq_of_comp {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    {T A C : 𝒟} {P H B E : 𝒞} (ℓ : T ⟶ F.obj B) (x : B ⟶ E) (y : E ⟶ H) (θ : T ⟶ C)
    (κX : P ≅ H) (ρ : A ⟶ F.obj P) [IsIso ρ] (Φ : F.obj H ⟶ C) (κS : A ≅ C)
    (h₁ : ρ ≫ F.map κX.hom ≫ Φ = κS.hom) (h₂ : ℓ ≫ F.map (x ≫ y) ≫ Φ = θ) :
    ℓ ≫ F.map (x ≫ y ≫ κX.inv) = (θ ≫ κS.inv) ≫ ρ := by
  have : F.map κX.inv = Φ ≫ κS.inv ≫ ρ := by
    rw [← cancel_epi (F.map κX.hom), ← F.map_comp, κX.hom_inv_id, F.map_id,
      ← cancel_epi ρ, Category.comp_id, reassoc_of% h₁, κS.hom_inv_id_assoc]
  rw [← Category.assoc x, F.map_comp, this, ← h₂]
  simp only [Category.assoc]

/-- **Maps into the external product, pushed forward to the point**: the pushforward along
`a × a : X ×_s X ⟶ s ×_s s` of the kernel point `θ_c(u) : Λ_P ⟶ K ⊠ 𝔻_X K` is the kernel point
of the pushforward of `c` to the point, followed by the Künneth map to the point. -/
theorem unit_comp_map_kernelPoint_eq [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).unit.app _ ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (prodMapStructure a)).hom ≫
            c.kernelPoint hK) =
      c.pushforwardToPoint.kernelPoint
          (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK) ≫
        kunnethPushforwardMap a K := by
  rw [kernelPoint_eq, kernelPoint_eq]
  exact comp_map_inv_eq_of_comp _ _ _ _ _ _ _ _ _
    (kunnethPushforwardMap_comp_derivedHomPushforwardMap a K hK)
    (unit_comp_map_kernelHom_comp_derivedHomPushforwardMap c)

/-- The pushforward along `a × a : X ×_s X ⟶ s ×_s s` of the kernel section of `c` is the kernel
section of the pushforward of `c` to the point. -/
theorem pushforward_kernelSection_eq [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    BorelMooreSection.pushforward (prodMapStructure a)
        (c.kernelSection hK ≫
          eqToHom (dualizingComplex_eq_of_eq Λ structureMorphismProduct_eq_prodMapStructure_comp)) =
      c.pushforwardToPoint.kernelSection
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK) := by
  rw [BorelMooreSection.pushforward_comp_eqToHom_eq _
      structureMorphismProduct_eq_prodMapStructure_comp, kernelSection_eq, kernelSection_eq,
    ← Category.assoc _ (c.kernelPoint hK), Functor.map_comp]
  simp only [Category.assoc]
  rw [← kunnethPushforwardMap_comp_map_evaluationKernel (a := a) (K := K),
    ← reassoc_of% (unit_comp_map_kernelPoint_eq c hK)]

/-- **Compatibility of the trace class with proper pushforward to the point**: for `X` proper over
`s = Spec Ω`, `K ∈ Dctf(X, Λ)` and a correspondence `c` on `K` with proper pullback leg, the
integrand of the trace class `Tr_c(u)` over the proper fixed scheme `Fix(c)` is the integrand of
the trace class of the pushforward of `c` to the point, the graph correspondence of `𝟙_s` on
`Ra_! K` with coefficient the global operator `T_c(u)` before global sections. -/
theorem integrand_traceClass_eq_pushforwardToPoint
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) [IsProper c.c₂] :
    (c.traceClass hK).integrand =
      (c.pushforwardToPoint.traceClass
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)).integrand := by
  rw [integrand_traceClass_eq_kernelSection, integrand_traceClass_eq_kernelSection,
    ← BorelMooreSection.integrand_comp_eqToHom structureMorphismProduct_eq_prodMapStructure_comp,
    ← BorelMooreSection.integrand_pushforward (prodMapStructure a)]
  exact congrArg _ (c.pushforward_kernelSection_eq hK)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
