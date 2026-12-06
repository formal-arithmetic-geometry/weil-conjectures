/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import WeilConjectures.Algebra.Homology.DerivedCategory.ProjectiveHom

/-!
# Projective models of short exact sequences with an endomorphism

Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence `S` of cochain complexes in an abelian
category with an endomorphism `φ`. Given bounded above complexes of projectives `L` and `K` with
morphisms `p₁ : L ⟶ X₁` and `κ : K⟦1⟧ ⟶ X₃` inducing isomorphisms in the derived category, there
are a morphism `γ : K ⟶ L`, an endomorphism of the degreewise split short exact sequence
`0 → L → Cone(γ) → K⟦1⟧ → 0` and a morphism of short exact sequences to `S` extending `p₁` and
`κ`, compatible with the endomorphisms in the derived category
(`CochainComplex.exists_endomorphism_mappingCone_model`).

## Implementation details

The morphism `Cone(γ) ⟶ X₂` is built from a degreewise lift of `κ` along `X₂ ⟶ X₃`, whose
coboundary factors through `X₁` and is then lifted along `p₁` up to homotopy; this determines
`γ`. The endomorphism of `Cone(γ)` is first taken induced by a homotopy between `γ ≫ a₁` and
`a₃ ≫ γ` for lifts `a₁`, `a₃` of the endomorphisms of `X₁`, `X₃`. It agrees with the endomorphism
of `X₂` up to a morphism factoring as `Cone(γ) ⟶ K⟦1⟧ ⟶ X₁ ⟶ X₂`, which is corrected by a lift
`K⟦1⟧ ⟶ L` of the middle morphism. Only lifts of morphisms of degree zero out of the bounded
above complexes of projectives `L`, `K`, `K⟦1⟧` and degreewise lifts along epimorphisms are
used.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Category Preadditive

namespace CochainComplex

open HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace HomComplex.Cochain

/-- A cochain with values in the target of a degreewise epimorphism `g`, out of a degreewise
projective complex, lifts along `g`. -/
lemma exists_comp_ofHom_eq_of_epi {P X Y : CochainComplex C ℤ} [∀ n, Projective (P.X n)]
    (g : X ⟶ Y) [∀ n, Epi (g.f n)] {n : ℤ} (y : Cochain P Y n) :
    ∃ x : Cochain P X n, x.comp (Cochain.ofHom g) (add_zero n) = y :=
  ⟨Cochain.mk fun p q hpq ↦ Projective.factorThru (y.v p q hpq) (g.f q), by
    ext p q hpq
    simp⟩

variable (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
include hS

/-- A cochain with values in the middle term of a short exact sequence of complexes whose
composition with the second map vanishes factors through the first map. -/
lemma exists_comp_ofHom_f_eq {P : CochainComplex C ℤ} {n : ℤ} (y : Cochain P S.X₂ n)
    (hy : y.comp (Cochain.ofHom S.g) (add_zero n) = 0) :
    ∃ x : Cochain P S.X₁ n, x.comp (Cochain.ofHom S.f) (add_zero n) = y := by
  have hS' (q : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS q
  have (q : ℤ) : Mono (S.map (HomologicalComplex.eval C _ q)).f := (hS' q).mono_f
  refine ⟨Cochain.mk fun p q hpq ↦ (hS' q).exact.lift (y.v p q hpq)
    (by simpa using Cochain.congr_v hy p q hpq), ?_⟩
  ext p q hpq
  simpa using (hS' q).exact.lift_f (y.v p q hpq) _

/-- Composition with the first map of a short exact sequence of complexes is injective on
cochains. -/
lemma comp_ofHom_f_injective {P : CochainComplex C ℤ} {n : ℤ} {x x' : Cochain P S.X₁ n}
    (h : x.comp (Cochain.ofHom S.f) (add_zero n) = x'.comp (Cochain.ofHom S.f) (add_zero n)) :
    x = x' := by
  have hS' (q : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS q
  have (q : ℤ) : Mono (S.f.f q) := (hS' q).mono_f
  ext p q hpq
  simpa [cancel_mono] using Cochain.congr_v h p q hpq

end HomComplex.Cochain

section ShiftCochain

variable (K : CochainComplex C ℤ)

/-- The identity of `K`, as a cochain of degree `-1` from `K` to `K⟦1⟧`. -/
noncomputable def shiftCochain : Cochain K (K⟦(1 : ℤ)⟧) (-1) :=
  (Cochain.ofHom (𝟙 K)).rightShift 1 (-1) (by omega)

@[simp]
lemma δ_shiftCochain : δ (-1) 0 (shiftCochain K) = 0 := by
  rw [shiftCochain, Cochain.δ_rightShift _ 1 (-1) 0 (by omega) 1 (by omega), δ_ofHom,
    Cochain.rightShift_zero, smul_zero]

lemma inl_comp_ofHom_triangle_mor₃ {L : CochainComplex C ℤ} (γ : K ⟶ L) :
    (mappingCone.inl γ).comp (Cochain.ofHom (mappingCone.triangle γ).mor₃) (add_zero _) =
      -shiftCochain K := by
  ext p q hpq
  simp [shiftCochain, Cochain.rightShift_v _ 1 (-1) _ p q hpq p (add_zero p)]

lemma ofHom_comp_shiftCochain (a : K ⟶ K) :
    (Cochain.ofHom a).comp (shiftCochain K) (zero_add _) =
      (shiftCochain K).comp (Cochain.ofHom (a⟦(1 : ℤ)⟧')) (add_zero _) := by
  ext p q hpq
  obtain rfl : p = q + 1 := by omega
  simp [shiftCochain, Cochain.rightShift_v _ 1 (-1) _ (q + 1) q hpq (q + 1) (add_zero _),
    shiftFunctorObjXIso, shiftFunctor_map_f']

/-- The cochain `-(shiftCochain K) ≫ κ` of degree `-1` attached to `κ : K⟦1⟧ ⟶ X` is a
cocycle. -/
lemma δ_neg_shiftCochain_comp {K X : CochainComplex C ℤ} (κ : K⟦(1 : ℤ)⟧ ⟶ X) :
    δ (-1) 0 (-(shiftCochain K).comp (Cochain.ofHom κ) (add_zero _)) = 0 := by
  simp

/-- The composition `q ≫ g` of a morphism out of `Cone(γ)` given by `desc` with a morphism
`g` is determined by `α ≫ g`. -/
lemma desc_comp_eq_triangle_mor₃_comp {K L X Y : CochainComplex C ℤ} (γ : K ⟶ L)
    (α : Cochain K X (-1)) (β : L ⟶ X) (eq : δ (-1) 0 α = Cochain.ofHom (γ ≫ β)) (g : X ⟶ Y)
    (κ : K⟦(1 : ℤ)⟧ ⟶ Y) (hβ : β ≫ g = 0)
    (hα : α.comp (Cochain.ofHom g) (add_zero _) =
      -(shiftCochain K).comp (Cochain.ofHom κ) (add_zero _)) :
    mappingCone.desc γ α β eq ≫ g = (mappingCone.triangle γ).mor₃ ≫ κ := by
  apply Cochain.ofHom_injective
  rw [mappingCone.ext_cochain_from_iff _ (-1) 0 (by omega)]
  constructor
  · rw [Cochain.ofHom_comp, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain,
      ← Cochain.comp_assoc_of_second_is_zero_cochain, mappingCone.inl_desc, hα,
      inl_comp_ofHom_triangle_mor₃, Cochain.neg_comp]
  · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, mappingCone.inr_desc_assoc,
      mappingCone.inr_triangleδ_assoc, hβ, zero_comp]

/-- The short complex `0 → L → Cone(γ) → K⟦1⟧ → 0` is short exact. -/
lemma shortExact_triangleRotateShortComplex {K L : CochainComplex C ℤ} (γ : K ⟶ L) :
    (mappingCone.triangleRotateShortComplex γ).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (mappingCone.triangleRotateShortComplexSplitting γ n).shortExact

end ShiftCochain

section Model

variable [HasDerivedCategory.{w} C]

open DerivedCategory

variable (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
include hS

/-- Construction of the morphism `Cone(γ) ⟶ X₂`: given bounded above complexes of projectives
`L`, `K` and morphisms `p₁ : L ⟶ X₁`, `κ : K⟦1⟧ ⟶ X₃` with `p₁` invertible in the derived
category, there are `γ : K ⟶ L`, a morphism `q₂ : Cone(γ) ⟶ X₂` compatible with `p₁` and `κ`,
a morphism `z : K ⟶ X₁` with `Q(γ ≫ p₁) = Q(z)` and a cochain `α₀ : K ⟶ X₂` of degree `-1`
lifting `-(shiftCochain K) ≫ κ` with coboundary `z ≫ f`. -/
lemma exists_mappingCone_hom {L K : CochainComplex C ℤ} (bK : ℤ) [K.IsStrictlyLE bK]
    [∀ n, Projective (K.X n)] (p₁ : L ⟶ S.X₁) [IsIso (Q.map p₁)] (κ : K⟦(1 : ℤ)⟧ ⟶ S.X₃) :
    ∃ (γ : K ⟶ L) (q₂ : mappingCone γ ⟶ S.X₂) (z : K ⟶ S.X₁) (α₀ : Cochain K S.X₂ (-1)),
      mappingCone.inr γ ≫ q₂ = p₁ ≫ S.f ∧ q₂ ≫ S.g = (mappingCone.triangle γ).mor₃ ≫ κ ∧
      Q.map (γ ≫ p₁) = Q.map z ∧
      α₀.comp (Cochain.ofHom S.g) (add_zero _) =
        -(shiftCochain K).comp (Cochain.ofHom κ) (add_zero _) ∧
      δ (-1) 0 α₀ = Cochain.ofHom (z ≫ S.f) := by
  have hS' (q : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS q
  have (q : ℤ) : Epi (S.g.f q) := (hS' q).epi_g
  obtain ⟨α₀, hα₀⟩ := Cochain.exists_comp_ofHom_eq_of_epi S.g
    (-(shiftCochain K).comp (Cochain.ofHom κ) (add_zero _))
  obtain ⟨z₀, hz₀⟩ := Cochain.exists_comp_ofHom_f_eq S hS (δ (-1) 0 α₀)
    (by rw [← δ_comp_ofHom, hα₀, δ_neg_shiftCochain_comp])
  have hδz₀ : δ 0 1 z₀ = 0 := Cochain.comp_ofHom_f_injective S hS
    (by rw [← δ_comp_ofHom, hz₀, δ_δ, Cochain.zero_comp])
  let z : K ⟶ S.X₁ := Cocycle.homOf (Cocycle.mk z₀ 1 (by omega) hδz₀)
  have hz : Cochain.ofHom z = z₀ := Cocycle.cochain_ofHom_homOf_eq_coe _
  obtain ⟨γ, hγ⟩ := DerivedCategory.Q_map_surjective_of_projective K L bK
    (Q.map z ≫ inv (Q.map p₁))
  have hγp : Q.map (γ ≫ p₁) = Q.map z := by simp [hγ]
  obtain ⟨H⟩ := (DerivedCategory.Q_map_eq_Q_map_iff_of_projective bK _ _).1 hγp
  obtain ⟨w, hw⟩ := Cochain.equivHomotopy _ _ H
  have hδw : δ (-1) 0 w = Cochain.ofHom (γ ≫ p₁) - Cochain.ofHom z := by
    rw [hw]
    abel
  have eq : δ (-1) 0 (α₀ + w.comp (Cochain.ofHom S.f) (add_zero _)) =
      Cochain.ofHom (γ ≫ p₁ ≫ S.f) := by
    rw [δ_add, δ_comp_ofHom, ← hz₀, hδw, ← hz, Cochain.sub_comp, ← Cochain.ofHom_comp,
      ← Cochain.ofHom_comp, Category.assoc]
    abel
  refine ⟨γ, mappingCone.desc γ _ (p₁ ≫ S.f) eq, z, α₀, mappingCone.inr_desc _ _ _ _,
    desc_comp_eq_triangle_mor₃_comp γ _ _ eq S.g κ (by simp) ?_, hγp, hα₀, ?_⟩
  · rw [Cochain.add_comp, hα₀, Cochain.comp_assoc_of_second_is_zero_cochain,
      ← Cochain.ofHom_comp, S.zero, Cochain.ofHom_zero, Cochain.comp_zero, add_zero]
  · rw [← hz₀, ← hz, Cochain.ofHom_comp]

/-- Compatibility of the endomorphisms in degree one: for `z` and `α₀` as in
`CochainComplex.exists_mappingCone_hom` and an endomorphism `a₃` of `K` such that `a₃⟦1⟧ ≫ κ`
is homotopic to `κ ≫ φ₃` through `u`, the morphisms `a₃ ≫ z` and `z ≫ φ₁` agree in the
derived category. -/
lemma Q_map_comp_eq_Q_map_comp_τ₁ (φ : S ⟶ S) {K : CochainComplex C ℤ}
    [∀ n, Projective (K.X n)] (κ : K⟦(1 : ℤ)⟧ ⟶ S.X₃) (z : K ⟶ S.X₁) (α₀ : Cochain K S.X₂ (-1))
    (hα₀ : α₀.comp (Cochain.ofHom S.g) (add_zero _) =
      -(shiftCochain K).comp (Cochain.ofHom κ) (add_zero _))
    (hδα₀ : δ (-1) 0 α₀ = Cochain.ofHom (z ≫ S.f)) (a₃ : K ⟶ K)
    (u : Cochain (K⟦(1 : ℤ)⟧) S.X₃ (-1))
    (hu : Cochain.ofHom (a₃⟦(1 : ℤ)⟧' ≫ κ) = δ (-1) 0 u + Cochain.ofHom (κ ≫ φ.τ₃)) :
    Q.map (a₃ ≫ z) = Q.map (z ≫ φ.τ₁) := by
  let β : Cochain K S.X₂ (-1) :=
    (Cochain.ofHom a₃).comp α₀ (zero_add _) - α₀.comp (Cochain.ofHom φ.τ₂) (add_zero _)
  have hδu : δ (-1) 0 u = Cochain.ofHom (a₃⟦(1 : ℤ)⟧' ≫ κ) - Cochain.ofHom (κ ≫ φ.τ₃) := by
    rw [hu]
    abel
  have e₁ : α₀.comp (Cochain.ofHom (S.g ≫ φ.τ₃)) (add_zero _) =
      -(shiftCochain K).comp (Cochain.ofHom (κ ≫ φ.τ₃)) (add_zero _) := by
    rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_third_is_zero_cochain, hα₀,
      Cochain.neg_comp, Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp]
  have e₂ : ((Cochain.ofHom a₃).comp α₀ (zero_add _)).comp (Cochain.ofHom S.g) (add_zero _) =
      -(shiftCochain K).comp (Cochain.ofHom (a₃⟦(1 : ℤ)⟧' ≫ κ)) (add_zero _) := by
    rw [Cochain.comp_assoc_of_third_is_zero_cochain, hα₀, Cochain.comp_neg,
      ← Cochain.comp_assoc_of_first_is_zero_cochain, ofHom_comp_shiftCochain,
      Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp]
  have hβ : β.comp (Cochain.ofHom S.g) (add_zero _) =
      δ (-2) (-1) (-(shiftCochain K).comp u (by omega)) := by
    rw [δ_neg, δ_comp _ _ (by omega) 0 0 (-1) (by omega) (by omega) (by omega),
      δ_shiftCochain, Cochain.zero_comp, smul_zero, add_zero, hδu, Cochain.comp_sub]
    rw [Cochain.sub_comp, e₂, Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp,
      φ.comm₂₃, e₁]
    abel
  have (q : ℤ) : Epi (S.g.f q) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS q).epi_g
  obtain ⟨v, hv⟩ := Cochain.exists_comp_ofHom_eq_of_epi S.g
    (-(shiftCochain K).comp u (show (-1 : ℤ) + -1 = -2 by omega))
  obtain ⟨m, hm⟩ := Cochain.exists_comp_ofHom_f_eq S hS (β - δ (-2) (-1) v)
    (by rw [Cochain.sub_comp, hβ, ← δ_comp_ofHom, hv, sub_self])
  have hδm : δ (-1) 0 m = Cochain.ofHom (a₃ ≫ z) - Cochain.ofHom (z ≫ φ.τ₁) := by
    apply Cochain.comp_ofHom_f_injective S hS
    rw [← δ_comp_ofHom, hm, δ_sub, δ_δ, sub_zero]
    simp only [β, δ_sub, δ_ofHom_comp, δ_comp_ofHom, hδα₀, Cochain.sub_comp,
      ← Cochain.ofHom_comp, Category.assoc, φ.comm₁₂]
  have H : Homotopy (a₃ ≫ z) (z ≫ φ.τ₁) :=
    (Cochain.equivHomotopy _ _).symm ⟨m, by rw [hδm]; abel⟩
  exact DerivedCategory.Q_map_eq_of_homotopy C H

/-- Correction of the endomorphism of `Cone(γ)`: for an endomorphism `ψ` of `Cone(γ)` inducing
`a₁` on `L` and `a₃⟦1⟧` on `K⟦1⟧`, with `a₁ ≫ p₁` homotopic to `p₁ ≫ φ₁` and `a₃⟦1⟧ ≫ κ`
homotopic to `κ ≫ φ₃`, the difference `ψ ≫ q₂ - q₂ ≫ φ₂` agrees in the derived category with a
morphism factoring as `Cone(γ) ⟶ K⟦1⟧ ⟶ L ⟶ X₁ ⟶ X₂`. -/
lemma exists_Q_map_sub_eq (φ : S ⟶ S) {L K : CochainComplex C ℤ} (bK : ℤ)
    [K.IsStrictlyLE bK] [∀ n, Projective (K.X n)] (p₁ : L ⟶ S.X₁) [IsIso (Q.map p₁)]
    (κ : K⟦(1 : ℤ)⟧ ⟶ S.X₃) (γ : K ⟶ L) (q₂ : mappingCone γ ⟶ S.X₂)
    (hq₁ : mappingCone.inr γ ≫ q₂ = p₁ ≫ S.f)
    (hq₃ : q₂ ≫ S.g = (mappingCone.triangle γ).mor₃ ≫ κ) (a₁ : L ⟶ L) (a₃ : K ⟶ K)
    (ψ : mappingCone γ ⟶ mappingCone γ) (hc₂ : mappingCone.inr γ ≫ ψ = a₁ ≫ mappingCone.inr γ)
    (hc₃ : ψ ≫ (mappingCone.triangle γ).mor₃ = (mappingCone.triangle γ).mor₃ ≫ a₃⟦(1 : ℤ)⟧')
    (h₁ : Cochain L S.X₁ (-1))
    (hh₁ : Cochain.ofHom (a₁ ≫ p₁) = δ (-1) 0 h₁ + Cochain.ofHom (p₁ ≫ φ.τ₁))
    (u : Cochain (K⟦(1 : ℤ)⟧) S.X₃ (-1))
    (hu : Cochain.ofHom (a₃⟦(1 : ℤ)⟧' ≫ κ) = δ (-1) 0 u + Cochain.ofHom (κ ≫ φ.τ₃)) :
    ∃ E : K⟦(1 : ℤ)⟧ ⟶ L, Q.map (ψ ≫ q₂ - q₂ ≫ φ.τ₂) =
      Q.map ((mappingCone.triangle γ).mor₃ ≫ E ≫ p₁ ≫ S.f) := by
  have hS' (q : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS q
  have (q : ℤ) : Epi (S.g.f q) := (hS' q).epi_g
  have : ∀ n, Projective ((K⟦(1 : ℤ)⟧).X n) := fun n ↦ inferInstanceAs (Projective (K.X (n + 1)))
  have : (K⟦(1 : ℤ)⟧).IsStrictlyLE (bK - 1) := K.isStrictlyLE_shift bK 1 (bK - 1) (by omega)
  have hδh₁ : δ (-1) 0 h₁ = Cochain.ofHom (a₁ ≫ p₁) - Cochain.ofHom (p₁ ≫ φ.τ₁) := by
    rw [hh₁]
    abel
  have hδu : δ (-1) 0 u = Cochain.ofHom (a₃⟦(1 : ℤ)⟧' ≫ κ) - Cochain.ofHom (κ ≫ φ.τ₃) := by
    rw [hu]
    abel
  obtain ⟨u', hu'⟩ := Cochain.exists_comp_ofHom_eq_of_epi S.g u
  let c₁ : Cochain (mappingCone γ) S.X₂ (-1) :=
    (mappingCone.snd γ).comp (h₁.comp (Cochain.ofHom S.f) (add_zero _)) (zero_add _)
  let c₃ : Cochain (mappingCone γ) S.X₂ (-1) :=
    (Cochain.ofHom (mappingCone.triangle γ).mor₃).comp u' (zero_add _)
  let D'' : Cochain (mappingCone γ) S.X₂ 0 :=
    Cochain.ofHom (ψ ≫ q₂ - q₂ ≫ φ.τ₂) - δ (-1) 0 c₁ - δ (-1) 0 c₃
  have hDg : (ψ ≫ q₂ - q₂ ≫ φ.τ₂) ≫ S.g =
      (mappingCone.triangle γ).mor₃ ≫ (a₃⟦(1 : ℤ)⟧' ≫ κ - κ ≫ φ.τ₃) := by
    simp only [sub_comp, comp_sub, Category.assoc, hq₃, φ.comm₂₃, reassoc_of% hq₃,
      reassoc_of% hc₃]
  have hD''g : D''.comp (Cochain.ofHom S.g) (add_zero _) = 0 := by
    have hc₁g : c₁.comp (Cochain.ofHom S.g) (add_zero _) = 0 := by
      simp only [c₁, Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp, S.zero,
        Cochain.ofHom_zero, Cochain.comp_zero]
    have hc₃g : c₃.comp (Cochain.ofHom S.g) (add_zero _) =
        (Cochain.ofHom (mappingCone.triangle γ).mor₃).comp u (zero_add _) := by
      rw [Cochain.comp_assoc_of_third_is_zero_cochain, hu']
    rw [Cochain.sub_comp, Cochain.sub_comp, ← δ_comp_ofHom, ← δ_comp_ofHom, hc₁g, hc₃g, δ_zero,
      δ_ofHom_comp, hδu, ← Cochain.ofHom_comp, hDg, Cochain.ofHom_comp, Cochain.ofHom_sub,
      sub_zero, sub_self]
  have hD''inr : (Cochain.ofHom (mappingCone.inr γ)).comp D'' (zero_add _) = 0 := by
    have h : mappingCone.inr γ ≫ (ψ ≫ q₂ - q₂ ≫ φ.τ₂) = (a₁ ≫ p₁ - p₁ ≫ φ.τ₁) ≫ S.f := by
      simp only [comp_sub, reassoc_of% hc₂, reassoc_of% hq₁, sub_comp, Category.assoc,
        φ.comm₁₂, hq₁]
    have e₁ : (Cochain.ofHom (mappingCone.inr γ)).comp (Cochain.ofHom (ψ ≫ q₂ - q₂ ≫ φ.τ₂))
        (zero_add _) = (δ (-1) 0 h₁).comp (Cochain.ofHom S.f) (add_zero _) := by
      rw [← Cochain.ofHom_comp, h, Cochain.ofHom_comp, Cochain.ofHom_sub, hδh₁]
    have e₂ : (Cochain.ofHom (mappingCone.inr γ)).comp c₁ (zero_add _) =
        h₁.comp (Cochain.ofHom S.f) (add_zero _) := by
      rw [← Cochain.comp_assoc_of_first_is_zero_cochain, mappingCone.inr_snd, Cochain.id_comp]
    have e₃ : (Cochain.ofHom (mappingCone.inr γ)).comp c₃ (zero_add _) = 0 := by
      rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
        mappingCone.inr_triangleδ, Cochain.ofHom_zero, Cochain.zero_comp]
    simp only [D'']
    rw [Cochain.comp_sub, Cochain.comp_sub, ← δ_ofHom_comp, ← δ_ofHom_comp, e₁, e₂, e₃,
      δ_comp_ofHom, δ_zero, sub_self, sub_zero]
  obtain ⟨e₀, he₀⟩ := Cochain.exists_comp_ofHom_f_eq S hS D'' hD''g
  have hδe₀ : δ 0 1 e₀ = 0 := Cochain.comp_ofHom_f_injective S hS (by
    rw [← δ_comp_ofHom, he₀, Cochain.zero_comp]
    simp only [D'', δ_sub, δ_ofHom, δ_δ, sub_zero])
  let e : mappingCone γ ⟶ S.X₁ := Cocycle.homOf (Cocycle.mk e₀ 1 (by omega) hδe₀)
  have he : Cochain.ofHom e = e₀ := Cocycle.cochain_ofHom_homOf_eq_coe _
  have hinre : mappingCone.inr γ ≫ e = 0 := by
    apply Cochain.ofHom_injective
    rw [Cochain.ofHom_zero, Cochain.ofHom_comp, he]
    apply Cochain.comp_ofHom_f_injective S hS
    rw [Cochain.comp_assoc_of_third_is_zero_cochain, he₀, hD''inr, Cochain.zero_comp]
  have hS'' := shortExact_triangleRotateShortComplex γ
  have := hS''.epi_g
  obtain ⟨e', he'⟩ := hS''.exact.desc' e hinre
  obtain ⟨E, hE⟩ := DerivedCategory.Q_map_surjective_of_projective (K⟦(1 : ℤ)⟧) L (bK - 1)
    (Q.map e' ≫ inv (Q.map p₁))
  refine ⟨E, ?_⟩
  have H : Homotopy (ψ ≫ q₂ - q₂ ≫ φ.τ₂) (e ≫ S.f) := (Cochain.equivHomotopy _ _).symm
    ⟨c₁ + c₃, by
      rw [Cochain.ofHom_comp, he, he₀, δ_add]
      simp only [D'']
      abel⟩
  rw [DerivedCategory.Q_map_eq_of_homotopy C H, ← he']
  simp only [mappingCone.triangleRotateShortComplex_g, Pretriangulated.Triangle.rotate_mor₂,
    Q.map_comp, hE, Category.assoc,
    IsIso.inv_hom_id_assoc]

/-- **Projective model of a short exact sequence with an endomorphism**: let
`0 → X₁ → X₂ → X₃ → 0` be a short exact sequence `S` of cochain complexes with an endomorphism
`φ`, and let `p₁ : L ⟶ X₁` and `κ : K⟦1⟧ ⟶ X₃` be morphisms out of bounded above complexes of
projectives inducing isomorphisms in the derived category. Then there are `γ : K ⟶ L`, an
endomorphism `ψ` of the short exact sequence `0 → L → Cone(γ) → K⟦1⟧ → 0` and a morphism `q`
from it to `S` extending `p₁` and `κ` such that `ψ ≫ q` and `q ≫ φ` agree in the derived
category in each degree. -/
theorem exists_endomorphism_mappingCone_model (φ : S ⟶ S) {L K : CochainComplex C ℤ}
    (bL bK : ℤ) [L.IsStrictlyLE bL] [K.IsStrictlyLE bK] [∀ n, Projective (L.X n)]
    [∀ n, Projective (K.X n)] (p₁ : L ⟶ S.X₁) [IsIso (Q.map p₁)] (κ : K⟦(1 : ℤ)⟧ ⟶ S.X₃)
    [IsIso (Q.map κ)] :
    ∃ (γ : K ⟶ L) (ψ : mappingCone.triangleRotateShortComplex γ ⟶
        mappingCone.triangleRotateShortComplex γ)
      (q : mappingCone.triangleRotateShortComplex γ ⟶ S),
      q.τ₁ = p₁ ∧ q.τ₃ = κ ∧ Q.map (ψ.τ₁ ≫ q.τ₁) = Q.map (q.τ₁ ≫ φ.τ₁) ∧
        Q.map (ψ.τ₂ ≫ q.τ₂) = Q.map (q.τ₂ ≫ φ.τ₂) ∧
        Q.map (ψ.τ₃ ≫ q.τ₃) = Q.map (q.τ₃ ≫ φ.τ₃) := by
  have : ∀ n, Projective ((K⟦(1 : ℤ)⟧).X n) := fun n ↦ inferInstanceAs (Projective (K.X (n + 1)))
  have : (K⟦(1 : ℤ)⟧).IsStrictlyLE (bK - 1) := K.isStrictlyLE_shift bK 1 (bK - 1) (by omega)
  obtain ⟨γ, q₂, z, α₀, hq₁, hq₃, hγ, hα₀, hδα₀⟩ := exists_mappingCone_hom S hS bK p₁ κ
  obtain ⟨a₁, ha₁⟩ := DerivedCategory.Q_map_surjective_of_projective L L bL
    (Q.map p₁ ≫ Q.map φ.τ₁ ≫ inv (Q.map p₁))
  have hQa₁ : Q.map (a₁ ≫ p₁) = Q.map (p₁ ≫ φ.τ₁) := by simp [ha₁]
  obtain ⟨b, hb⟩ := DerivedCategory.Q_map_surjective_of_projective (K⟦(1 : ℤ)⟧) (K⟦(1 : ℤ)⟧)
    (bK - 1) (Q.map κ ≫ Q.map φ.τ₃ ≫ inv (Q.map κ))
  obtain ⟨a₃, rfl⟩ := (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).map_surjective b
  have hQa₃ : Q.map (a₃⟦(1 : ℤ)⟧' ≫ κ) = Q.map (κ ≫ φ.τ₃) := by simp [hb]
  obtain ⟨h₁⟩ := (DerivedCategory.Q_map_eq_Q_map_iff_of_projective bL _ _).1 hQa₁
  obtain ⟨h₁', hh₁'⟩ := Cochain.equivHomotopy _ _ h₁
  obtain ⟨u⟩ := (DerivedCategory.Q_map_eq_Q_map_iff_of_projective (bK - 1) _ _).1 hQa₃
  obtain ⟨u', hu'⟩ := Cochain.equivHomotopy _ _ u
  have hz := Q_map_comp_eq_Q_map_comp_τ₁ S hS φ κ z α₀ hα₀ hδα₀ a₃ u' hu'
  have hH : Q.map (γ ≫ a₁) = Q.map (a₃ ≫ γ) := by
    rw [← cancel_mono (Q.map p₁)]
    calc Q.map (γ ≫ a₁) ≫ Q.map p₁ = Q.map γ ≫ Q.map (a₁ ≫ p₁) := by
          rw [Q.map_comp, Q.map_comp, Category.assoc]
      _ = Q.map (γ ≫ p₁) ≫ Q.map φ.τ₁ := by
          rw [hQa₁, Q.map_comp, Q.map_comp, Category.assoc]
      _ = Q.map (a₃ ≫ z) := by rw [hγ, hz, Q.map_comp]
      _ = Q.map (a₃ ≫ γ) ≫ Q.map p₁ := by
          rw [Q.map_comp, ← hγ, Q.map_comp, Q.map_comp, Category.assoc]
  obtain ⟨H⟩ := (DerivedCategory.Q_map_eq_Q_map_iff_of_projective bK _ _).1 hH
  obtain ⟨E, hE⟩ := exists_Q_map_sub_eq S hS φ bK p₁ κ γ q₂ hq₁ hq₃ a₁ a₃
    (mappingCone.mapOfHomotopy H) (mappingCone.triangleMapOfHomotopy_comm₂ H)
    (mappingCone.triangleMapOfHomotopy_comm₃ H) h₁' hh₁' u' hu'
  let ψ₂ : mappingCone γ ⟶ mappingCone γ :=
    mappingCone.mapOfHomotopy H -
      ((mappingCone.triangle γ).mor₃ ≫ E ≫ mappingCone.inr γ : mappingCone γ ⟶ mappingCone γ)
  let ψ : mappingCone.triangleRotateShortComplex γ ⟶ mappingCone.triangleRotateShortComplex γ :=
    { τ₁ := a₁
      τ₂ := ψ₂
      τ₃ := a₃⟦(1 : ℤ)⟧'
      comm₁₂ := by
        simp [ψ₂, mappingCone.triangleMapOfHomotopy_comm₂ H]
      comm₂₃ := by
        simp [ψ₂, mappingCone.triangleMapOfHomotopy_comm₃ H] }
  let q : mappingCone.triangleRotateShortComplex γ ⟶ S :=
    { τ₁ := p₁
      τ₂ := q₂
      τ₃ := κ
      comm₁₂ := hq₁.symm
      comm₂₃ := hq₃ }
  refine ⟨γ, ψ, q, rfl, rfl, hQa₁, ?_, hQa₃⟩
  have h₂ : ψ₂ ≫ q₂ = (mappingCone.mapOfHomotopy H ≫ q₂ - q₂ ≫ φ.τ₂) + q₂ ≫ φ.τ₂ -
      ((mappingCone.triangle γ).mor₃ ≫ E ≫ p₁ ≫ S.f : mappingCone γ ⟶ S.X₂) := by
    simp only [ψ₂, sub_comp, Category.assoc, hq₁, sub_add_cancel]
  change Q.map (ψ₂ ≫ q₂) = Q.map (q₂ ≫ φ.τ₂)
  rw [h₂, Q.map_sub, Q.map_add, hE, add_sub_cancel_left]

end Model

end CochainComplex
