/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Perfect
public import WeilConjectures.CategoryTheory.DerivedCategory.TraceLaws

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
  sorry

end DerivedCategory
