/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.Data.Nat.Squarefree
public import WeilConjectures.SixFunctors.CoefficientReduction
public import WeilConjectures.SixFunctors.Etale.Derived.PointUnit

/-!
# Reduction to primary coefficients

Let `Λ` be a commutative ring killed by a positive integer `n = ∏ ℓ ^ a_ℓ`. Then `Λ` is the
product of the rings `Λ_ℓ = Λ ⧸ ℓ ^ a_ℓ`, and a morphism in `D(X_ét, Λ)` vanishes as soon as its
derived extensions of scalars to all `Λ_ℓ` vanish
(`AlgebraicGeometry.Etale.eq_zero_of_forall_extendScalars_map_eq_zero`). This reduces statements
about finite coefficient rings of exponent invertible on the base to rings of prime power order.

## Implementation details

Writing `1 = ∑ μ_ℓ n / ℓ ^ a_ℓ`, the identity of `Λ` is the sum of the composites
`Λ ⟶ Λ_ℓ ⟶ Λ`, the second map being the multiplication by `μ_ℓ n / ℓ ^ a_ℓ`. Tensoring a morphism
`f` with this decomposition of the unit of `D(X_ét, Λ)` writes `f` as a sum of maps factoring
through the reductions `f ⊗ᴸ Λ_ℓ` (`AlgebraicGeometry.Etale.reductionModIdeal`), which are
the restrictions of scalars of the extensions of scalars of `f`
(`AlgebraicGeometry.Etale.reductionModIdealIsoExtendScalarsRestrictScalars`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] {X : Scheme.{u}}

/-- **Reduction to primary coefficients**: if `n ≠ 0` kills `Λ`, a morphism `f` of
`D(X_ét, Λ)` whose derived extensions of scalars to `Λ ⧸ ℓ ^ a_ℓ` vanish for every prime factor
`ℓ` of `n`, with `a_ℓ` its multiplicity, is zero. -/
theorem eq_zero_of_forall_extendScalars_map_eq_zero {n : ℕ} (hn : n ≠ 0) (hΛ : (n : Λ) = 0)
    {A B : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : A ⟶ B)
    (h : ∀ ℓ ∈ n.primeFactors, (L(sheafExtendScalars (algebraMap Λ
      (Λ ⧸ Ideal.span {((ℓ ^ n.factorization ℓ : ℕ) : Λ)})) X)).map f = 0) :
    f = 0 := by
  classical
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  swap
  · obtain rfl : n = 1 := by omega
    simpa using nsmul_id_eq_zero_of_natCast_eq_zero hΛ A =≫ f
  obtain ⟨c, hc, hcn⟩ := Nat.exists_sum_primeFactors_eq_one hn1
  let J (ℓ : ℕ) : Ideal Λ := Ideal.span {((ℓ ^ n.factorization ℓ : ℕ) : Λ)}
  let F := constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⋙
    DerivedCategory.singleFunctor _ 0
  let e := unitIsoSingleFunctorConstantSheaf Λ X
  have hker (ℓ : n.primeFactors) : J ℓ ≤ LinearMap.ker ((c ℓ : Λ) • LinearMap.id) := by
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
    obtain ⟨k, hk⟩ := hcn ℓ ℓ.property
    have := congrArg (Int.cast : ℤ → Λ) hk
    push_cast at this
    simp [this, hΛ]
  let u (ℓ : n.primeFactors) : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ (Λ ⧸ J ℓ) :=
    ModuleCat.ofHom (J ℓ).mkQ
  let v (ℓ : n.primeFactors) : ModuleCat.of Λ (Λ ⧸ J ℓ) ⟶ ModuleCat.of Λ Λ :=
    ModuleCat.ofHom ((J ℓ).liftQ _ (hker ℓ))
  have key : ∑ ℓ, u ℓ ≫ v ℓ = 𝟙 _ := by
    have hterm (ℓ : n.primeFactors) : (u ℓ ≫ v ℓ).hom 1 = (c ℓ : Λ) := by simp [u, v]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp only [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply, hterm, ModuleCat.hom_id,
      LinearMap.id_coe, id_eq, Finset.univ_eq_attach]
    rw [Finset.sum_attach n.primeFactors fun p ↦ (c p : Λ)]
    rw [← Int.cast_sum, hc, Int.cast_one]
  have hsum : ∑ ℓ, (e.hom ≫ F.map (u ℓ)) ≫ (F.map (v ℓ) ≫ e.inv) = 𝟙 (𝟙_ _) := by
    simp_rw [Category.assoc, ← F.map_comp_assoc, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← F.map_sum, key, F.map_id, Category.id_comp, e.hom_inv_id]
  have hred (ℓ : n.primeFactors) : f ▷ F.obj (ModuleCat.of Λ (Λ ⧸ J ℓ)) = 0 := by
    have h' : (L(sheafExtendScalars (Ideal.Quotient.mk (J ℓ)) X)).map f = 0 := h ℓ ℓ.property
    have := (reductionModIdealIsoExtendScalarsRestrictScalars (J ℓ) X).hom.naturality f
    rw [Functor.comp_map, h', Functor.map_zero, comp_zero] at this
    rwa [Preadditive.IsIso.comp_right_eq_zero] at this
  have h1 : f ▷ 𝟙_ _ = 0 := by
    rw [← Category.comp_id (f ▷ 𝟙_ _), ← MonoidalCategory.whiskerLeft_id, ← hsum,
      whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, hred ℓ, zero_comp, comp_zero]
  rw [whiskerRight_id] at h1
  simpa using h1

end AlgebraicGeometry.Etale
