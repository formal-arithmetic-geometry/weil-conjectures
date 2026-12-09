/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethVerdierPairingPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.VerdierDualEvaluation
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelHomPushforward
import WeilConjectures.Tactic.TransportExact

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
reduced to the scheme-level
`AlgebraicGeometry.Etale.homEquiv_sectionTrace_comp_exceptionalPushforwardMap`, not yet proved),
and to the compatibility of the Künneth–Verdier isomorphisms with `ρ`
(`CohomologicalCorrespondence.kunnethPushforwardMap_comp_derivedHomPushforwardMap`), since `ρ` is
an isomorphism by the Künneth formula.

## Implementation details

The κ-free step
(`CohomologicalCorrespondence.unit_comp_map_kernelHom_comp_derivedHomPushforwardMap`) is reduced,
by uncurrying both kernel maps
(`CohomologicalCorrespondence.derivedTensor_map_kernelHom_comp_counit`)
and the pushforward pairing, to
`AlgebraicGeometry.Etale.homEquiv_sectionTrace_comp_exceptionalPushforwardMap`, which is open.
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

section KernelHom

attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf


set_option hygiene false in
local notation "𝔰" => Spec (CommRingCat.of Ω)
set_option hygiene false in
local notation "π₁" => pullback.fst (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))
set_option hygiene false in
local notation "π₂" => pullback.snd (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))
set_option hygiene false in
local notation "𝔮" => prodMapStructure a
set_option hygiene false in
local notation "K'" => (R(a)_![ModuleCat.{u + 1} Λ]).obj K
set_option hygiene false in
local notation "𝔄'" => (L((π₂)^*[ModuleCat.{u + 1} Λ])).obj K'
set_option hygiene false in
local notation "𝔄" => (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- **The core of the maps-into-`P` step**: the trace of the coefficient of `c` on `P`, read
through the base change counit and the exceptional pushforward map, is the trace of the
coefficient of the pushforward of `c` to the point. -/
private theorem homEquiv_comp_exceptionalPushforwardMap_eq [IsProper c.c₂] :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) 𝔮).homEquiv _ _
        (sndBaseChangeCounit a K ≫
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c.support).unit.app 𝔄 ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c.support).inv.app
            ((L((c.support)^*[ModuleCat.{u + 1} Λ])).obj 𝔄) ≫
          (R(c.support)_![ModuleCat.{u + 1} Λ]).map
            (((leftDerivedUpperStarComp _ c.support (pullback.snd a a)).app K).inv ≫
            (eqToIso (by rw [pullback.lift_snd]) :
              (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
                (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K).hom ≫ c.coeff ≫
            ((rightDerivedUpperShriekIsoOfEq (Λ := Λ)
              (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K).hom ≫
            ((rightDerivedUpperShriekCompIso Λ c.support (pullback.fst a a)).app K).hom) ≫
          (rightDerivedUpperShriekAdjunction Λ c.support).counit.app
            ((R(pullback.fst a a)^![Λ]).obj K)) ≫
        exceptionalPushforwardMap a K =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          c.pushforwardToPoint.support).unit.app 𝔄' ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
          c.pushforwardToPoint.support).inv.app
          ((L((c.pushforwardToPoint.support)^*[ModuleCat.{u + 1} Λ])).obj 𝔄') ≫
        (R(c.pushforwardToPoint.support)_![ModuleCat.{u + 1} Λ]).map
          (((leftDerivedUpperStarComp _ c.pushforwardToPoint.support π₂).app K').inv ≫
          (eqToIso (by rw [pullback.lift_snd]) :
            (L((c.pushforwardToPoint.support ≫ π₂)^*[ModuleCat.{u + 1} Λ])).obj K' ≅
              (L((c.pushforwardToPoint.c₂)^*[ModuleCat.{u + 1} Λ])).obj K').hom ≫
            c.pushforwardToPoint.coeff ≫
          ((rightDerivedUpperShriekIsoOfEq (Λ := Λ)
            (pullback.lift_fst c.pushforwardToPoint.c₁ c.pushforwardToPoint.c₂
              c.pushforwardToPoint.w).symm).app K').hom ≫
          ((rightDerivedUpperShriekCompIso Λ c.pushforwardToPoint.support π₁).app K').hom) ≫
        (rightDerivedUpperShriekAdjunction Λ c.pushforwardToPoint.support).counit.app
          ((R(π₁)^![Λ]).obj K') := by
  have hcq : (c.c₂ ≫ a) ≫ c.pushforwardToPoint.support = c.support ≫ 𝔮 := by
    have h₁ : c.pushforwardToPoint.support ≫ π₁ = 𝟙 𝔰 := pullback.lift_fst _ _ _
    have h₂ : c.pushforwardToPoint.support ≫ π₂ = 𝟙 𝔰 := pullback.lift_snd _ _ _
    have hq : 𝔮 ≫ π₁ = pullback.fst a a ≫ a := pullback.lift_fst _ _ _
    have hq₂ : 𝔮 ≫ π₂ = pullback.snd a a ≫ a := pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc c.support, hq, ← Category.assoc c.support, pullback.lift_fst, c.w]
      erw [Category.assoc, Category.assoc, h₁, Category.comp_id]
    · rw [Category.assoc c.support, hq₂, ← Category.assoc c.support, pullback.lift_snd]
      erw [Category.assoc, Category.assoc, h₂, Category.comp_id]
  have hu' : HEq c.pushforwardToPoint.coeff
      (((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app K' ≫ c.lowerShriekOperator) ≫
        (rightDerivedUpperShriekIdIso Λ 𝔰).inv.app K') := by
    exact heq_of_eq ((Iso.eq_comp_inv ((rightDerivedUpperShriekIdIso Λ 𝔰).app K')).2
      (coeff_graphOfLeftDerived_comp (𝟙 𝔰) (Category.comp_id _)
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app K' ≫ c.lowerShriekOperator)))
  have key := homEquiv_sectionTrace_comp_exceptionalPushforwardMap c.support 𝔮 π₁ π₂
    (pullback.fst a a) (pullback.snd a a) a
    c.pushforwardToPoint.support c.c₁ c.c₂ c.pushforwardToPoint.c₁ c.pushforwardToPoint.c₂
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) c.w (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) rfl rfl hcq
    (hδ := (inferInstance : IsProper c.pushforwardToPoint.support))
    (hδπ := (inferInstance : HasCompactification (c.pushforwardToPoint.support ≫ π₁)))
    (hδπ' := (inferInstance : QuasiCompact (c.pushforwardToPoint.support ≫ π₁)))
    (hca' := c.quasiCompact) (hc₁'c := c.pushforwardToPoint.hasCompactification)
    K c.coeff c.pushforwardToPoint.coeff c.lowerShriekOperator rfl
    (by transport_exact hu')
    (sndBaseChangeCounit a K) (by transport_exact sndBaseChangeCounit.eq_1 a K)
    (exceptionalPushforwardMap a K)
    (by transport_exact exceptionalPushforwardMap.eq_1 a K)
  transport_exact key

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
private theorem unit_comp_map_kernelHom_comp_derivedHomPushforwardMap_aux [IsProper c.c₂] :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).unit.app _ ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (prodMapStructure a)).hom ≫
            c.kernelHom) ≫
        derivedHomPushforwardMap a K =
      c.pushforwardToPoint.kernelHom := by
  rw [derivedHomPushforwardMap]
  transport_exact Adjunction.unit_comp_map_comp_homEquiv_pushforwardPairing_eq
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) 𝔮)
    (-⊗ᴸ-(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ])
    (fun X Y ↦ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) 𝔮 X Y).hom)
    (fun M _ _ f ↦ map_whiskerLeft_comp_leftDerivedUpperStarTensorIso_hom M f)
    (sndBaseChangeCounit a K)
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄) (exceptionalPushforwardMap a K)
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄')
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) 𝔮).hom c.kernelHom
    c.pushforwardToPoint.kernelHom (ρ_ 𝔄').hom (ρ_ 𝔄).hom _ _
    tensorIso_hom_comp_whiskerRight_comp_whiskerLeft_comp_rightUnitor_q
    (derivedTensor_map_kernelHom_comp_counit c)
    (derivedTensor_map_kernelHom_comp_counit c.pushforwardToPoint)
    (homEquiv_comp_exceptionalPushforwardMap_eq c)


end KernelHom

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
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
  exact unit_comp_map_kernelHom_comp_derivedHomPushforwardMap_aux c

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
