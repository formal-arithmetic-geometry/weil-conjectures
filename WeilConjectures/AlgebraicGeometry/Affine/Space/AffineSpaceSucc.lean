/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Splitting off the last coordinate of affine space

For a scheme `S` we construct the isomorphism `𝔸ⁿ⁺¹_S ≅ 𝔸¹_{𝔸ⁿ_S}` over `S` which sends a
point to its first `n` coordinates in the base and its last coordinate in the fibre.

## Main definitions

* `AlgebraicGeometry.AffineSpace.succIso`: the isomorphism `𝔸ⁿ⁺¹_S ≅ 𝔸¹_{𝔸ⁿ_S}`.

## Implementation details

`succIso` is `AffineSpace.reindexIso` along `Fin n ⊕ Fin 1 ≃ Fin (n + 1)` followed by
`AffineSpace.sumIso`. It lives in its own file rather than in the mirror file
`WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace`, which has about ten thousand downstream
modules.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineSpace

variable (n : ℕ) (S : Scheme.{u})

/-- The isomorphism `𝔸ⁿ⁺¹_S ≅ 𝔸¹_{𝔸ⁿ_S}` over `S` splitting off the last coordinate. -/
noncomputable def succIso :
    𝔸(ULift.{u} (Fin (n + 1)); S) ≅ 𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) :=
  reindexIso S ((Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
    (finSumFinEquiv.trans Equiv.ulift.symm)) ≪≫ sumIso S

/-- `succIso` is compatible with the projections to `S`. -/
@[reassoc (attr := simp)]
lemma succIso_hom_over_over :
    (succIso n S).hom ≫ 𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) ↘ _ ≫
      𝔸(ULift.{u} (Fin n); S) ↘ S = 𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S := by
  rw [succIso, Iso.trans_hom, Category.assoc, sumIso_hom_over_over, reindexIso_hom,
    reindex_over]

end AlgebraicGeometry.AffineSpace
