/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.External
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPoint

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
integrands are invariant under proper pushforward. Since `c ≫ (a × a) = (c₁ ≫ a) ≫ Δ_s` and the
pushforward is functorial
(`AlgebraicGeometry.Etale.BorelMooreSection.pushforward_comp`), this reduces further to the
support sections: the remaining step, that the pushforward along `c₁ ≫ a : C ⟶ s` of the support
section of `c` is the support section of the pushforward to the point, is not yet proved.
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

variable (a) in
/-- The product map `a × a : X ×_s X ⟶ s ×_s s`. -/
noncomputable abbrev prodMapStructure :
    pullback a a ⟶ pullback (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))) :=
  pullback.map a a (𝟙 _) (𝟙 _) a a (𝟙 _) (by simp) (by simp)

omit [IsProper a] in
/-- The structure morphism of `X ×_s X` factors through `a × a : X ×_s X ⟶ s ×_s s`. -/
lemma structureMorphismProduct_eq_prodMapStructure_comp :
    structureMorphismProduct a =
      prodMapStructure a ≫ structureMorphismProduct (𝟙 (Spec (.of Ω))) := by
  simp [structureMorphismProduct]

instance : IsProper (prodMapStructure a) := by
  have : IsProper (prodMapStructure a ≫ structureMorphismProduct (𝟙 (Spec (.of Ω)))) := by
    rw [← structureMorphismProduct_eq_prodMapStructure_comp]
    infer_instance
  exact IsProper.of_comp (prodMapStructure a) (structureMorphismProduct (𝟙 (Spec (.of Ω))))

variable (a K) in
/-- The *Verdier-duality exchange* `𝔻_s (Ra_! K) ⟶ Ra_* 𝔻_X K` of the proper `a : X ⟶ s`: the
inverse of the tensor–Hom exchange `Ra_* RHom(K, Ra^! ω_s) ≅ RHom(Ra_! K, ω_s)` followed by
`Ra^! ω_s ≅ ω_X`. -/
noncomputable def verdierDualExchangeMap :
    (verdierDual Λ (𝟙 (Spec (.of Ω)))).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ⟶
      (R((a)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K)) :=
  ((derivedHomRightDerivedLowerShriekIsoOfFinite Λ a).inv.app (op K)).app
      (dualizingComplex Λ (𝟙 (Spec (.of Ω)))) ≫
    (R((a)_*[ModuleCat.{u + 1} Λ])).map (((RHom(X)[ModuleCat.{u + 1} Λ]).obj (op K)).map
      ((rightDerivedUpperShriekDualizingComplexIso Λ a (𝟙 _)
        (rightDerivedLowerShriekCompIso Λ a (𝟙 _))).hom ≫
        eqToHom (dualizingComplex_eq_of_eq Λ (Category.comp_id a))))

variable (a K) in
/-- The *Künneth map to the point* `Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ R(a × a)_* (K ⊠ 𝔻_X K)`: the
identification `Ra_! ≅ Ra_*` on the first factor, the Verdier-duality exchange on the second
factor and the Künneth map `Ra_* K ⊠ Ra_* 𝔻_X K ⟶ R(a × a)_* (K ⊠ 𝔻_X K)`. -/
noncomputable def kunnethPushforwardMap :
    externalProduct (ModuleCat.{u + 1} Λ) (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
        ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ⟶
      (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :=
  ((derivedTensor (ModuleCat.{u + 1} Λ) _).map
      ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app
          K))).app _ ≫
    ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj _).map
      ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
        (verdierDualExchangeMap a K)) ≫
    kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
      (pullback.snd a a) (pullback.fst _ _) (pullback.snd _ _) a a (by simp) (by simp) K _

omit [IsProper a] in
/-- The diagonal of `X` followed by `a × a` is `a` followed by the diagonal of `s`. -/
lemma diagonal_comp_prodMapStructure :
    pullback.diagonal a ≫ prodMapStructure a = a ≫ pullback.diagonal (𝟙 (Spec (.of Ω))) := by
  ext <;> simp [-pullback.fst_comp_eq_toBase, -pullback.snd_comp_eq_toBase]

variable (a) in
/-- The comparison `R(a × a)_* RΔ_{X*} ≅ RΔ_{s*} Ra_*` of direct images through
`Δ_X ≫ (a × a) = a ≫ Δ_s`. -/
noncomputable def diagonalLowerStarIso :
    R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ]) ⋙
        R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ]) ≅
      R((a)_*[ModuleCat.{u + 1} Λ]) ⋙
        R((pullback.diagonal (𝟙 (Spec (.of Ω))))_*[ModuleCat.{u + 1} Λ]) :=
  rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ diagonal_comp_prodMapStructure ≪≫
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) _ _ _ rfl).symm

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- **Evaluation, pushed forward to the point**: the evaluation kernel of `Ra_! K` is the Künneth
map to the point followed by the pushforward along `a × a` of the evaluation kernel `e_K` and the
trace `τ_a : Ra_* ω_X ⟶ ω_s`, read through `R(a × a)_* RΔ_{X*} ≅ RΔ_{s*} Ra_*`. -/
theorem kunnethPushforwardMap_comp_map_evaluationKernel_comp_trace
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kunnethPushforwardMap a K ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map (evaluationKernel a K) ≫
        (diagonalLowerStarIso a).hom.app _ ≫
        (R((pullback.diagonal (𝟙 (Spec (.of Ω))))_*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a)) =
      evaluationKernel (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) := by
  sorry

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
  sorry

/-- **Evaluation, pushed forward to the point**: the Künneth map to the point, followed by the
pushforward along `a × a` of the evaluation kernel `e_K`, the trace of the diagonal of `X` and
the trace of `a × a`, is the evaluation kernel of `Ra_! K` followed by the trace of the diagonal
of `s`. -/
theorem kunnethPushforwardMap_comp_map_evaluationKernel
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kunnethPushforwardMap a K ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
          (evaluationKernel a K ≫ diagonalTrace a) ≫
        dualizingComplexTrace Λ (prodMapStructure a) (structureMorphismProduct (𝟙 _))
          structureMorphismProduct_eq_prodMapStructure_comp.symm =
      evaluationKernel (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫ diagonalTrace (𝟙 _) := by
  have h₁ := map_dualizingComplexTrace_comp_dualizingComplexTrace Λ (pullback.diagonal a)
    (prodMapStructure a) _ diagonal_comp_prodMapStructure
    structureMorphismProduct_eq_prodMapStructure_comp.symm
    (diagonal_comp_structureMorphismProduct (a := a))
    (by rw [Category.assoc, diagonal_comp_structureMorphismProduct, Category.comp_id])
  have h₂ := map_dualizingComplexTrace_comp_dualizingComplexTrace Λ a
    (pullback.diagonal (𝟙 (Spec (.of Ω)))) _ rfl
    (diagonal_comp_structureMorphismProduct (a := 𝟙 (Spec (.of Ω)))) (Category.comp_id a)
    (by rw [Category.assoc, diagonal_comp_structureMorphismProduct, Category.comp_id])
  rw [← kunnethPushforwardMap_comp_map_evaluationKernel_comp_trace hK]
  simp only [Functor.map_comp, Category.assoc, diagonalTrace, diagonalLowerStarIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app]
  rw [h₁, h₂, Iso.inv_hom_id_app_assoc]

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
  rw [← kunnethPushforwardMap_comp_map_evaluationKernel hK,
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
