/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalProductMap
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass

/-!
# Dinaturality of the evaluation kernel, finite coefficients

The evaluation kernel `e_K : K ⊠ 𝔻_X K ⟶ RΔ_* ω_X` (`AlgebraicGeometry.Etale.evaluationKernel`) is
dinatural in `K`: for `f : K₁ ⟶ K₂`, `e_{K₂} ∘ (f ⊠ 𝟙) = e_{K₁} ∘ (𝟙 ⊠ 𝔻 f)`
(`AlgebraicGeometry.Etale.externalProductMap_comp_evaluationKernel`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

section Evaluation

variable {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) [HasCompactification a]

/-- **Dinaturality of the evaluation kernel**: for `f : K₁ ⟶ K₂`,
`e_{K₂} ∘ (f ⊠ 𝟙) = e_{K₁} ∘ (𝟙 ⊠ 𝔻 f)` as morphisms `K₁ ⊠ 𝔻 K₂ ⟶ RΔ_* ω_X`. -/
lemma externalProductMap_comp_evaluationKernel
    {K₁ K₂ : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : K₁ ⟶ K₂) :
    externalProductMap (ModuleCat.{u + 1} Λ) a a f (𝟙 ((verdierDual Λ a).obj (op K₂))) ≫
        evaluationKernel a K₂ =
      externalProductMap (ModuleCat.{u + 1} Λ) a a (𝟙 K₁) ((verdierDual Λ a).map f.op) ≫
        evaluationKernel a K₁ := by
  sorry

end Evaluation

end AlgebraicGeometry.Etale
