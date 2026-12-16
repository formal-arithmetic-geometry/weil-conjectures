/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import WeilConjectures.AlgebraicGeometry.Coherent
public import WeilConjectures.AlgebraicGeometry.IdealModuleProductStalk
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.Span
import WeilConjectures.AlgebraicGeometry.GeneralIdealPowerAffineSections
import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # A linear presentation of ideal-power numerators

## References

* Stacks Project, Tag 01PM
-/

@[expose] public section

universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry.Scheme

private theorem span_generator_powers_bound
    {R : Type u} [CommRing R] (t k : ℕ) (g : Fin t → R) :
    Ideal.span (Set.range g) ^ (t * k + 1) ≤
      Ideal.span (Set.range (fun i ↦ g i ^ k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hr : Set.range g = insert (g 0) (Set.range (fun i : Fin t ↦ g i.succ)) := by
      ext r
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, rfl⟩
        cases i using Fin.cases with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨i.succ, rfl⟩
    rw [hr, Ideal.span_insert]
    have hn : (t + 1) * k + 1 = k + (t * k + 1) := by rw [Nat.add_mul]; omega
    rw [hn]
    apply (Ideal.sup_pow_add_le_pow_sup_pow).trans
    apply sup_le
    · rw [Ideal.span_singleton_pow]
      exact Ideal.span_mono (by intro r hr; rcases hr with rfl; exact ⟨0, rfl⟩)
    · exact (ih (fun i : Fin t ↦ g i.succ)).trans
        (Ideal.span_mono (by rintro r ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩))

set_option backward.isDefEq.respectTransparency false in
/-- Compatible numerators give a surjective linear presentation of a power of the ideal.
(Stacks, Tags 01PM and 01PQ) -/
theorem ideal_power_numerator_presentation
    {X : Scheme.{u}} {I : X.Modules}
    (ι : I ⟶ SheafOfModules.unit X.ringCatSheaf) [Mono ι] [I.IsQuasicoherent]
    (F : X.Modules) (V : X.affineOpens) (t k : ℕ)
    (g : Fin t → Γ(X, V.val)) (x : Fin t → Γ(F, V.val))
    (hg : (LinearMap.range (ι.val.app (op V.val)).hom : Ideal Γ(X, V.val)) =
      Ideal.span (Set.range g))
    (hx : ∀ i j, g j ^ k • x i = g i ^ k • x j) :
    let n := t * k + 1
    ((idealSheafPower ι n).1).IsQuasicoherent ∧
    (LinearMap.range ((idealSheafPower ι n).2.val.app (op V.val)).hom :
      Ideal Γ(X, V.val)) ≤ Ideal.span (Set.range (fun i ↦ g i ^ k)) ∧
    ∃ (E : ModuleCat.{u} Γ(X, V.val))
      (p : E →ₗ[Γ(X, V.val)] Γ((idealSheafPower ι n).1, V.val))
      (q : E →ₗ[Γ(X, V.val)] Γ(F, V.val)),
      Function.Surjective p ∧ ∀ (i : Fin t) (z : E),
        g i ^ k • q z =
          (show Γ(X, V.val) from (idealSheafPower ι n).2.app V.val (p z)) • x i := by
  classical
  let n := t * k + 1
  obtain ⟨hP, hJ⟩ := general_ideal_power_affine_sections ι n
  have hrange : (LinearMap.range
      ((idealSheafPower ι n).2.val.app (op V.val)).hom : Ideal Γ(X, V.val)) ≤
      Ideal.span (Set.range (fun i ↦ g i ^ k)) := by
    rw [hJ V, hg]
    exact span_generator_powers_bound t k g
  let j : Γ((idealSheafPower ι n).1, V.val) →ₗ[Γ(X, V.val)] Γ(X, V.val) :=
    ((idealSheafPower ι n).2.val.app (op V.val)).hom
  let L : Submodule Γ(X, V.val) (Γ((idealSheafPower ι n).1, V.val) × Γ(F, V.val)) :=
    { carrier := {z | ∀ i, g i ^ k • z.2 = j z.1 • x i}
      zero_mem' := by simp
      add_mem' := by
        intro z w hz hw i
        simp only [Prod.fst_add, Prod.snd_add, smul_add, map_add, add_smul, hz i, hw i]
      smul_mem' := by
        intro r z hz i
        simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul,
          smul_comm (g i ^ k) r, hz i, smul_smul, smul_eq_mul] }
  let p := (LinearMap.fst Γ(X, V.val) Γ((idealSheafPower ι n).1, V.val)
    Γ(F, V.val)).comp L.subtype
  let q := (LinearMap.snd Γ(X, V.val) Γ((idealSheafPower ι n).1, V.val)
    Γ(F, V.val)).comp L.subtype
  have hp : Function.Surjective p := by
    intro b
    have hb : j b ∈ Ideal.span (Set.range (fun i ↦ g i ^ k)) := hrange ⟨b, rfl⟩
    have hex : ∀ r ∈ Ideal.span (Set.range (fun i ↦ g i ^ k)),
        ∃ m : Γ(F, V.val), ∀ i, g i ^ k • m = r • x i := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨l, rfl⟩ := hr
        exact ⟨x l, fun i ↦ hx l i⟩
      | zero => exact ⟨0, by simp⟩
      | add r s hr hs ihr ihs =>
        obtain ⟨m, hm⟩ := ihr
        obtain ⟨m', hm'⟩ := ihs
        exact ⟨m + m', by simp [smul_add, add_smul, hm, hm']⟩
      | smul r s hs ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨r • m, fun i ↦ ?_⟩
        rw [smul_comm, hm, smul_smul]
        rfl
    obtain ⟨m, hm⟩ := hex (j b) hb
    exact ⟨⟨(b, m), hm⟩, rfl⟩
  refine ⟨hP, hrange, ModuleCat.of Γ(X, V.val) L, p, q, hp, ?_⟩
  intro i z
  exact z.property i

end AlgebraicGeometry.Scheme
