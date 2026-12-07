/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PushforwardComp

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

open CategoryTheory Limits MonoidalCategory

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

/-- **Compatibility of the trace class with proper pushforward to the point**: for `X` proper over
`s = Spec Ω`, `K ∈ Dctf(X, Λ)` and a correspondence `c` on `K` with proper pullback leg, the
integrand of the trace class `Tr_c(u)` over the proper fixed scheme `Fix(c)` is the integrand of
the trace class of the pushforward of `c` to the point, the graph correspondence of `𝟙_s` on
`Ra_! K` with coefficient the global operator `T_c(u)` before global sections. -/
theorem integrand_traceClass_eq_pushforwardToPoint
    [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) [IsProper c.c₂] :
    (c.traceClass hK).integrand =
      (c.pushforwardToPoint.traceClass
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)).integrand := by
  rw [integrand_traceClass_eq_kernelSection, integrand_traceClass_eq_kernelSection,
    ← BorelMooreSection.integrand_comp_eqToHom structureMorphismProduct_eq_prodMapStructure_comp,
    ← BorelMooreSection.integrand_pushforward (prodMapStructure a)]
  -- It remains that the kernel section is compatible with the pushforward along `a × a`.
  congr 1
  have hsupp : c.support ≫ prodMapStructure a =
      (c.c₁ ≫ a : c.C ⟶ c.pushforwardToPoint.C) ≫ c.pushforwardToPoint.support := by
    ext <;> simp [c.w, -pullback.fst_comp_eq_toBase, -pullback.snd_comp_eq_toBase]
  have hstr : c.support ≫ structureMorphismProduct a =
      (c.c₁ ≫ a : c.C ⟶ c.pushforwardToPoint.C) ≫ c.pushforwardToPoint.support ≫
        structureMorphismProduct (𝟙 (Spec (.of Ω))) := by
    rw [structureMorphismProduct_eq_prodMapStructure_comp, reassoc_of% hsupp, Category.assoc]
  -- The core statement: the pushforward along `C ⟶ s` of the support section of `c` is the
  -- support section of the pushforward to the point.
  have hcore : BorelMooreSection.pushforward (c.c₁ ≫ a : c.C ⟶ c.pushforwardToPoint.C)
      (c.supportSection hK ≫ eqToHom (dualizingComplex_eq_of_eq Λ hstr)) =
      c.pushforwardToPoint.supportSection
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK) := by
    sorry
  rw [kernelSection, kernelSection,
    BorelMooreSection.pushforward_comp_eqToHom structureMorphismProduct_eq_prodMapStructure_comp,
    BorelMooreSection.pushforward_comp, BorelMooreSection.pushforward_congr hsupp, ← hcore,
    BorelMooreSection.pushforward_comp]
  simp only [Category.assoc, eqToHom_trans]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
