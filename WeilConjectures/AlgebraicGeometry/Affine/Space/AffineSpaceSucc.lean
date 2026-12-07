/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Splitting off the last coordinate of affine space

For a scheme `S` we construct the isomorphism `𝔸ⁿ⁺¹_S ≅ 𝔸¹_{𝔸ⁿ_S}` over `𝔸ⁿ_S` which sends a
point to its first `n` coordinates in the base and its last coordinate in the fibre.

## Main definitions

* `AlgebraicGeometry.AffineSpace.succIso`: the isomorphism `𝔸ⁿ⁺¹_S ≅ 𝔸¹_{𝔸ⁿ_S}`.

## Implementation details

This is general material on `Mathlib.AlgebraicGeometry.AffineSpace`. It lives in its own file
rather than in the mirror file `WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace`, which
has about ten thousand downstream modules.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineSpace

variable (n : ℕ) (S : Scheme.{u})

/-- The morphism `𝔸ⁿ⁺¹_S ⟶ 𝔸¹_{𝔸ⁿ_S}` given by the first `n` coordinates in the base and the
last coordinate in the fibre. -/
noncomputable def succHom :
    𝔸(ULift.{u} (Fin (n + 1)); S) ⟶ 𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) :=
  homOfVector (reindex (fun i : ULift.{u} (Fin n) ↦ ULift.up i.down.castSucc) S)
    fun _ ↦ coord S ⟨Fin.last n⟩

/-- The inverse `𝔸¹_{𝔸ⁿ_S} ⟶ 𝔸ⁿ⁺¹_S` of `succHom`. -/
noncomputable def succInv :
    𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S) :=
  homOfVector (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) ↘ _ ≫
      𝔸(ULift.{u} (Fin n); S) ↘ S) fun i ↦ Fin.lastCases
      (coord 𝔸(ULift.{u} (Fin n); S) (ULift.up 0 : ULift.{u} (Fin 1)))
      (fun j : Fin n ↦ (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) ↘ _).appTop
        (coord S (ULift.up j))) i.down

@[reassoc (attr := simp)]
lemma succHom_over :
    succHom n S ≫ 𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) ↘ _ =
      reindex (fun i : ULift.{u} (Fin n) ↦ ULift.up i.down.castSucc) S :=
  homOfVector_over _ _

@[reassoc (attr := simp)]
lemma succHom_succInv : succHom n S ≫ succInv n S = 𝟙 _ := by
  refine hom_ext ?_ fun ⟨i⟩ ↦ ?_
  · rw [Category.assoc, succInv, homOfVector_over, succHom_over_assoc, reindex_over,
      Category.id_comp]
  · rw [succInv, comp_homOfVector, homOfVector_appTop_coord]
    induction i using Fin.lastCases with
    | last => simp [succHom]
    | cast j =>
      simp only [Function.comp_apply, Fin.lastCases_castSucc]
      rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop, succHom_over,
        reindex_appTop_coord]
      simp

@[reassoc (attr := simp)]
lemma succInv_succHom : succInv n S ≫ succHom n S = 𝟙 _ := by
  refine hom_ext ?_ fun ⟨i⟩ ↦ ?_
  · refine hom_ext ?_ fun ⟨j⟩ ↦ ?_
    · rw [Category.assoc, Category.assoc, succHom_over_assoc, reindex_over, succInv,
        homOfVector_over, Category.id_comp]
    · rw [Category.assoc, succHom_over, reindex, comp_homOfVector, homOfVector_appTop_coord]
      simp [succInv]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [succHom, comp_homOfVector, homOfVector_appTop_coord]
    simp [succInv]

/-- The isomorphism `𝔸ⁿ⁺¹_S ≅ 𝔸¹_{𝔸ⁿ_S}` over `𝔸ⁿ_S` splitting off the last coordinate. -/
@[simps]
noncomputable def succIso :
    𝔸(ULift.{u} (Fin (n + 1)); S) ≅ 𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) where
  hom := succHom n S
  inv := succInv n S
  hom_inv_id := succHom_succInv n S
  inv_hom_id := succInv_succHom n S

instance : IsIso (succHom n S) := (succIso n S).isIso_hom

end AlgebraicGeometry.AffineSpace
