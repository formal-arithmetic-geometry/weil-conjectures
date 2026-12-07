/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.Abelian.RightDerived.Connecting

/-!
# Left exact functors and short exact sequences with acyclic first term

Let `F` be a left exact additive functor between abelian categories, and
`0 ⟶ A ⟶ B ⟶ C ⟶ 0` a short exact sequence. If `R¹F A = 0`, then
`0 ⟶ F A ⟶ F B ⟶ F C ⟶ 0` is short exact
(`CategoryTheory.ShortComplex.ShortExact.map_of_isZero_rightDerived_one`). If moreover
`RᵠF B = 0` and `Rᵠ⁺¹F A = 0`, then `RᵠF C = 0`
(`CategoryTheory.ShortComplex.ShortExact.isZero_rightDerived_X₃`).
-/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C] {S : ShortComplex C} (hS : S.ShortExact)
  (F : C ⥤ D) [F.Additive]

namespace ShortComplex.ShortExact

include hS in
/-- A left exact functor preserves a short exact sequence whose first term `A` has
`R¹F A = 0`. -/
lemma map_of_isZero_rightDerived_one [PreservesFiniteLimits F]
    (h : IsZero ((F.rightDerived 1).obj S.X₁)) : (S.map F).ShortExact := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  have : Mono S.f := hS.mono_f
  have hmono : Mono (F.map S.f) := inferInstance
  have hex : (S.map F).Exact :=
    hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
  have hepi₀ : Epi ((F.rightDerived 0).map S.g) :=
    (hS.rightDerivedδ_exact₂ F 0).epi_f (h.eq_of_tgt _ _)
  have hepi : Epi (F.map S.g) := by
    have e : F.map S.g = F.rightDerivedZeroIsoSelf.inv.app S.X₂ ≫
        (F.rightDerived 0).map S.g ≫ F.rightDerivedZeroIsoSelf.hom.app S.X₃ := by
      rw [F.rightDerivedZeroIsoSelf.hom.naturality, Iso.inv_hom_id_app_assoc]
    rw [e]
    infer_instance
  exact ShortComplex.ShortExact.mk' hex hmono hepi

include hS in
/-- If `RᵠF B = 0` and `Rᵠ⁺¹F A = 0` for a short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0`, then
`RᵠF C = 0`. -/
lemma isZero_rightDerived_X₃ (q : ℕ) (h₂ : IsZero ((F.rightDerived q).obj S.X₂))
    (h₁ : IsZero ((F.rightDerived (q + 1)).obj S.X₁)) :
    IsZero ((F.rightDerived q).obj S.X₃) := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  exact (hS.rightDerivedδ_exact₂ F q).isZero_X₂ (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

end ShortComplex.ShortExact

end CategoryTheory
