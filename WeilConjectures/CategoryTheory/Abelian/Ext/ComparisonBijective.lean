/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Bijectivity of comparison maps of `Ext`-groups by dimension shifting

Let `Ψ : D ⥤ E` be an exact functor, `R : C ⥤ D` and `Y : C ⥤ E` additive functors with a natural
transformation `c : R ⋙ Ψ ⟶ Y`, and `a : B ⟶ Ψ.obj A`. For `X : C` this gives comparison maps
`Extⁿ(A, R X) → Extⁿ(B, Y X)`, `x ↦ a ∘ Ψ(x) ∘ c_X`
(`CategoryTheory.Abelian.Ext.mapExactFunctorComparison`). They are compatible with the
connecting homomorphisms of short exact sequences which stay exact under `R` and `Y`.

Dimension shifting then shows that these comparison maps are bijective in all degrees on a class
`P` of objects as soon as they are bijective in degree `0` and every object of `P` embeds into an
object of `P` with vanishing higher `Ext`-groups, with cokernel in `P`, by a short exact sequence
which stays exact under `R` and `Y`
(`CategoryTheory.Abelian.Ext.mapExactFunctorComparison_bijective`).
This is the usual argument for the comparison of two effaceable `δ`-functors.
-/

@[expose] public section

universe w w'

open CategoryTheory Limits

namespace CategoryTheory.Abelian.Ext

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasExt.{w} D] [HasExt.{w'} E]
  (Ψ : D ⥤ E) [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  {R : C ⥤ D} {Y : C ⥤ E} [R.Additive] [Y.Additive] (c : R ⋙ Ψ ⟶ Y) {A : D} {B : E}
  (a : B ⟶ Ψ.obj A)

/-- The comparison map `Extⁿ(A, R X) → Extⁿ(B, Y X)`, `x ↦ a ∘ Ψ(x) ∘ c_X`. -/
noncomputable def mapExactFunctorComparison (X : C) (n : ℕ) :
    Ext A (R.obj X) n →+ Ext B (Y.obj X) n :=
  ((mk₀ (c.app X)).postcomp B (add_zero n)).comp
    (((mk₀ a).precomp _ (zero_add n)).comp (Ψ.mapExtAddHom A (R.obj X) n))

omit [Abelian C] [R.Additive] [Y.Additive] in
lemma mapExactFunctorComparison_apply (X : C) {n : ℕ} (x : Ext A (R.obj X) n) :
    mapExactFunctorComparison Ψ c a X n x =
      ((mk₀ a).comp (x.mapExactFunctor Ψ) (zero_add n)).comp (mk₀ (c.app X)) (add_zero n) :=
  rfl

omit [Abelian C] [R.Additive] [Y.Additive] in
/-- The comparison maps are natural in `X`. -/
lemma mapExactFunctorComparison_comp_mk₀ {X X' : C} (f : X ⟶ X') {n : ℕ}
    (x : Ext A (R.obj X) n) :
    mapExactFunctorComparison Ψ c a X' n (x.comp (mk₀ (R.map f)) (add_zero n)) =
      (mapExactFunctorComparison Ψ c a X n x).comp (mk₀ (Y.map f)) (add_zero n) := by
  rw [mapExactFunctorComparison_apply, mapExactFunctorComparison_apply, mapExactFunctor_comp,
    mapExactFunctor_mk₀, comp_assoc_of_third_deg_zero, comp_assoc_of_third_deg_zero,
    comp_assoc_of_third_deg_zero, comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, mk₀_comp_mk₀]
  congr 3
  exact c.naturality f

/-- The comparison maps commute with the connecting homomorphisms of a short exact sequence
which stays exact under `R` and `Y`. -/
lemma mapExactFunctorComparison_comp_extClass {S : ShortComplex C}
    (hR : (S.map R).ShortExact) (hY : (S.map Y).ShortExact) {n : ℕ}
    (x : Ext A (R.obj S.X₃) n) :
    mapExactFunctorComparison Ψ c a S.X₁ (n + 1) (x.comp hR.extClass rfl) =
      (mapExactFunctorComparison Ψ c a S.X₃ n x).comp hY.extClass rfl := by
  let φ : (S.map R).map Ψ ⟶ S.map Y :=
    { τ₁ := c.app S.X₁
      τ₂ := c.app S.X₂
      τ₃ := c.app S.X₃
      comm₁₂ := (c.naturality S.f).symm
      comm₂₃ := (c.naturality S.g).symm }
  have h := (hR.map_of_exact Ψ).extClass_naturality hY φ
  rw [mapExactFunctorComparison_apply, mapExactFunctorComparison_apply, mapExactFunctor_comp,
    mapExactFunctor_extClass]
  simp only [comp_assoc_of_third_deg_zero]
  rw [h, ← comp_assoc_of_second_deg_zero]
  exact (comp_assoc _ _ _ (zero_add n) rfl (by lia)).symm

omit [Abelian C] [R.Additive] [Y.Additive] in
/-- Bijectivity of the comparison maps is invariant under isomorphisms. -/
lemma bijective_mapExactFunctorComparison_of_iso {X X' : C} (e : X ≅ X') (n : ℕ)
    (h : Function.Bijective (mapExactFunctorComparison Ψ c a X' n)) :
    Function.Bijective (mapExactFunctorComparison Ψ c a X n) := by
  have he : ⇑(mapExactFunctorComparison Ψ c a X n) =
      (postcompAddEquiv B (Y.mapIso e) n).symm ∘ mapExactFunctorComparison Ψ c a X' n ∘
        postcompAddEquiv A (R.mapIso e) n := by
    ext x
    simp only [Function.comp_apply, postcompAddEquiv_apply, Functor.mapIso_hom]
    rw [mapExactFunctorComparison_comp_mk₀, AddEquiv.eq_symm_apply, postcompAddEquiv_apply,
      Functor.mapIso_hom]
  rw [he]
  exact (postcompAddEquiv B (Y.mapIso e) n).symm.bijective.comp
    (h.comp (postcompAddEquiv A (R.mapIso e) n).bijective)

/-- **Bijectivity of the comparison maps by dimension shifting.** Let `P` be a class of objects
of `C` such that the comparison maps are bijective in degree `0` on `P`, and such that every
`X` in `P` sits in a short exact sequence `0 → X → I → Q → 0` which stays exact under `R` and
`Y`, with `I` and `Q` in `P` and `Extⁿ⁺¹(A, R I) = Extⁿ⁺¹(B, Y I) = 0`. Then the comparison maps
are bijective in all degrees on `P`. -/
theorem mapExactFunctorComparison_bijective (P : C → Prop)
    (h₀ : ∀ X, P X → Function.Bijective (mapExactFunctorComparison Ψ c a X 0))
    (hS : ∀ X, P X → ∃ (S : ShortComplex C) (_ : X ≅ S.X₁), (S.map R).ShortExact ∧
      (S.map Y).ShortExact ∧ P S.X₂ ∧ P S.X₃ ∧
      (∀ (n : ℕ) (x : Ext A (R.obj S.X₂) (n + 1)), x = 0) ∧
      (∀ (n : ℕ) (y : Ext B (Y.obj S.X₂) (n + 1)), y = 0))
    (n : ℕ) : ∀ X, P X → Function.Bijective (mapExactFunctorComparison Ψ c a X n) := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    intro X hX
    obtain ⟨S, e, hR, hY, h₂, h₃, hA, hB⟩ := hS X hX
    refine bijective_mapExactFunctorComparison_of_iso Ψ c a e _ ⟨?_, fun z ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨v, rfl⟩ := covariant_sequence_exact₁ _ hR z (hA n _) rfl
      rw [mapExactFunctorComparison_comp_extClass Ψ c a hR hY] at hz
      obtain ⟨w', hw'⟩ := covariant_sequence_exact₃ _ hY _ rfl hz
      obtain ⟨v', rfl⟩ := (ih S.X₂ h₂).2 w'
      have hv : v = v'.comp (mk₀ (R.map S.g)) (add_zero n) :=
        (ih S.X₃ h₃).1 (by
          rw [mapExactFunctorComparison_comp_mk₀]
          exact hw'.symm)
      rw [hv, comp_assoc_of_second_deg_zero]
      erw [hR.comp_extClass]
      rw [comp_zero]
    · obtain ⟨w, rfl⟩ := covariant_sequence_exact₁ _ hY z (hB n _) rfl
      obtain ⟨v, rfl⟩ := (ih S.X₃ h₃).2 w
      exact ⟨v.comp hR.extClass rfl, mapExactFunctorComparison_comp_extClass Ψ c a hR hY v⟩

end CategoryTheory.Abelian.Ext
