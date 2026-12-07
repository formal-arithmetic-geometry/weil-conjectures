/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Homology.DerivedCategory.FilteredProjectiveModel
public import WeilConjectures.CategoryTheory.DerivedCategory.TraceProjective

/-!
# Filtered additivity of the trace for perfect pieces

Let `R` be a commutative ring and `0 → X₁ → X₂ → X₃ → 0` a short exact sequence of complexes of
`R`-modules whose outer terms are perfect in `D(R)`, with an endomorphism `(v₁, v₂, v₃)`. Then
`tr (v₂ ∣ X₂) = tr (v₁ ∣ X₁) + tr (v₃ ∣ X₃)` for the categorical traces in `D(R)`.

## Main results

- `DerivedCategory.trace_eq_trace_add_trace_of_shortExact_of_isPerfect`: filtered additivity of
  the trace for a short exact sequence of arbitrary complexes with perfect outer terms.

## Implementation details

The complexes are not assumed bounded or degreewise finite. The short exact sequence and its
endomorphism are replaced by a degreewise split short exact sequence of bounded complexes of
finitely generated projective modules with an endomorphism, quasi-isomorphic to the given ones
compatibly with the endomorphisms up to homotopy, and the traces of the projective model are
computed by padding with complexes with zero differential and zero endomorphism, which makes the
terms free.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]
  [Abelian.HasFunctorialFlatResolution (ModuleCat.{u} R)]

/-- Filtered additivity of the trace for perfect pieces: let `0 → X₁ → X₂ → X₃ → 0` be a short
exact sequence `S` of complexes of `R`-modules whose outer terms are perfect in `D(R)`, and let
`φ = (v₁, v₂, v₃)` be an endomorphism of `S`. Then the categorical traces in `D(R)` satisfy
`tr (v₂ ∣ X₂) = tr (v₁ ∣ X₁) + tr (v₃ ∣ X₃)`. -/
theorem trace_eq_trace_add_trace_of_shortExact_of_isPerfect
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)) (hS : S.ShortExact) (φ : S ⟶ S)
    (h₁ : (Q.obj S.X₁).IsPerfect) (h₃ : (Q.obj S.X₃).IsPerfect)
    (K₁ K₂ K₃ : DerivedCategory (ModuleCat.{u} R)) [HasRightDual K₁] [HasRightDual K₂]
    [HasRightDual K₃] (w₁ : K₁ ⟶ K₁) (w₂ : K₂ ⟶ K₂) (w₃ : K₃ ⟶ K₃)
    (e₁ : K₁ ≅ Q.obj S.X₁) (e₂ : K₂ ≅ Q.obj S.X₂) (e₃ : K₃ ≅ Q.obj S.X₃)
    (hw₁ : w₁ ≫ e₁.hom = e₁.hom ≫ Q.map φ.τ₁) (hw₂ : w₂ ≫ e₂.hom = e₂.hom ≫ Q.map φ.τ₂)
    (hw₃ : w₃ ≫ e₃.hom = e₃.hom ≫ Q.map φ.τ₃) :
    letI := braidedCategory' (ModuleCat.{u} R)
    MonoidalCategory.trace w₂ = MonoidalCategory.trace w₁ + MonoidalCategory.trace w₃ := by
  let := braidedCategory' (ModuleCat.{u} R)
  obtain ⟨L, aL, bL, _, _, hL, ⟨eL⟩⟩ := h₁
  obtain ⟨T, aT, bT, _, _, hT, ⟨eT⟩⟩ := h₃
  have : ∀ n, Projective (L.X n) := fun n ↦
    have := (hL n).1
    ModuleCat.projective_of_categoryTheory_projective _
  have : ∀ n, Projective (T.X n) := fun n ↦
    have := (hT n).1
    ModuleCat.projective_of_categoryTheory_projective _
  let K : CochainComplex (ModuleCat.{u} R) ℤ := T⟦(-1 : ℤ)⟧
  have : K.IsStrictlyLE (bT + 1) := T.isStrictlyLE_shift bT (-1) (bT + 1) (by omega)
  have : K.IsStrictlyGE (aT + 1) := T.isStrictlyGE_shift aT (-1) (aT + 1) (by omega)
  have : ∀ n, Projective (K.X n) := fun n ↦ inferInstanceAs (Projective (T.X (n + -1)))
  have : ∀ n, Projective ((K⟦(1 : ℤ)⟧).X n) := fun n ↦ inferInstanceAs (Projective (K.X (n + 1)))
  have : (K⟦(1 : ℤ)⟧).IsStrictlyLE bT := K.isStrictlyLE_shift (bT + 1) 1 bT (by omega)
  obtain ⟨p₁, hp₁⟩ := Q_map_surjective_of_projective L S.X₁ bL eL.inv
  have : IsIso (Q.map p₁) := by rw [hp₁]; infer_instance
  obtain ⟨κ, hκ⟩ := Q_map_surjective_of_projective (K⟦(1 : ℤ)⟧) S.X₃ bT
    (Q.map ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by omega)).hom.app T) ≫ eT.inv)
  have : IsIso (Q.map κ) := by rw [hκ]; infer_instance
  obtain ⟨γ, ψ, q, hq₁, hq₃, h₁, h₂, h₃⟩ :=
    CochainComplex.exists_endomorphism_mappingCone_model S hS φ bL (bT + 1) p₁ κ
  have hS' := CochainComplex.mappingCone.shortExact_triangleRotateShortComplex γ
  have : IsIso (Q.map q.τ₁) := by rw [hq₁]; infer_instance
  have : IsIso (Q.map q.τ₃) := by rw [hq₃]; infer_instance
  have : IsIso (Q.map q.τ₂) := Pretriangulated.isIso₂_of_isIso₁₃ (triangleOfSES.map hS' hS q)
    (triangleOfSES_distinguished hS') (triangleOfSES_distinguished hS)
    (inferInstanceAs (IsIso (Q.map q.τ₁))) (inferInstanceAs (IsIso (Q.map q.τ₃)))
  have compat {X Y : CochainComplex (ModuleCat.{u} R) ℤ} {K' : DerivedCategory (ModuleCat.{u} R)}
      (w : K' ⟶ K') (e : K' ≅ Q.obj X) (a : X ⟶ X) (b : Y ⟶ Y) (c : Y ⟶ X) [IsIso (Q.map c)]
      (hw : w ≫ e.hom = e.hom ≫ Q.map a) (hc : Q.map (b ≫ c) = Q.map (c ≫ a)) :
      w ≫ (e ≪≫ (asIso (Q.map c)).symm).hom = (e ≪≫ (asIso (Q.map c)).symm).hom ≫ Q.map b := by
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, ← Category.assoc, hw]
    rw [Category.assoc, Category.assoc]
    congr 1
    rw [← cancel_mono (Q.map c), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, ← Q.map_comp, hc, Q.map_comp, IsIso.inv_hom_id_assoc]
  have hzero : ∀ i ∉ Finset.Icc (min aT aL) (max bT bL),
      IsZero ((CochainComplex.mappingCone.triangleRotateShortComplex γ).X₂.X i) := fun i hi ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    refine (CochainComplex.mappingCone.isZero_X_iff γ i).2 ⟨?_, ?_⟩
    · rcases hi with hi | hi
      · exact K.isZero_of_isStrictlyGE (aT + 1) _ (by omega)
      · exact K.isZero_of_isStrictlyLE (bT + 1) _ (by omega)
    · rcases hi with hi | hi
      · exact L.isZero_of_isStrictlyGE aL _ (by omega)
      · exact L.isZero_of_isStrictlyLE bL _ (by omega)
  exact trace_eq_trace_add_trace_of_shortExact_of_projective _ hS' ψ _ hzero
    (fun i ↦ (hL i).1) (fun i ↦ (hL i).2) (fun i ↦ (hT (i + 1 + -1)).1)
    (fun i ↦ (hT (i + 1 + -1)).2) K₁ K₂ K₃ w₁ w₂ w₃ _ _ _
    (compat w₁ e₁ φ.τ₁ ψ.τ₁ q.τ₁ hw₁ h₁) (compat w₂ e₂ φ.τ₂ ψ.τ₂ q.τ₂ hw₂ h₂)
    (compat w₃ e₃ φ.τ₃ ψ.τ₃ q.τ₃ hw₃ h₃)

end DerivedCategory
