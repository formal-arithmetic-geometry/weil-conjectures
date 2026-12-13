/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineDiagonal
public import WeilConjectures.Compactification.AffineCharts

/-!
# The automorphism of the projective line exchanging `0` and `∞`

On the model `ℙ¹_S = ℙ(Option (ULift (Fin 1)); S)` of the projective line, renaming the two
homogeneous coordinates `T_∞ = T_none` and `T₀ = T_(some 0)` along the transposition gives an
involution `σ : ℙ¹_S ⟶ ℙ¹_S` over `S` (`AlgebraicGeometry.ProjectiveSpace.lineSwap`). It is
compatible with base change (`AlgebraicGeometry.ProjectiveSpace.map_comp_lineSwap`).

On `ℙ¹_P ≅ P ×_S P`, `P = ℙ¹_S`, the automorphism `σ × σ`
(`AlgebraicGeometry.ProjectiveSpace.diagonalLineSwap`) fixes the diagonal
(`AlgebraicGeometry.ProjectiveSpace.diagonal_diagonalLineSwap`), and the base change `map σ` of
`σ` along `ℙ¹_P ⟶ P` is `σ × σ` preceded by the fibrewise swap
(`AlgebraicGeometry.ProjectiveSpace.map_lineSwap`).

## Main definitions

- `AlgebraicGeometry.ProjectiveSpace.lineSwap`: the involution `σ` of `ℙ¹_S`.
- `AlgebraicGeometry.ProjectiveSpace.diagonalLineSwap`: the automorphism `σ × σ` of `ℙ¹_P`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.ProjectiveSpace

/-- Renaming the homogeneous coordinates is compatible with base change. -/
@[reassoc]
lemma map_comp_rename {σ τ : Type u} {S S' : Scheme.{u}} (g : S' ⟶ S) (E : σ ≃ τ) :
    map τ g ≫ rename S E = rename S' E ≫ map σ g := by
  ext1 <;> simp

variable (S : Scheme.{u})

/-- The involution `σ : [T_∞ : T₀] ↦ [T₀ : T_∞]` of the projective line `ℙ¹_S`, renaming the
homogeneous coordinates `T_none` and `T_(some 0)` along the transposition. It exchanges the
standard chart `D₊(T_∞)` and the chart at infinity `D₊(T₀)`. -/
def lineSwap : ℙ(Option (ULift.{u} (Fin 1)); S) ⟶ ℙ(Option (ULift.{u} (Fin 1)); S) :=
  rename S (Equiv.swap none (some ⟨0⟩))

@[reassoc (attr := simp)]
lemma lineSwap_lineSwap : lineSwap S ≫ lineSwap S = 𝟙 _ := by
  have h := rename_symm_comp S (Equiv.swap (none : Option (ULift.{u} (Fin 1))) (some ⟨0⟩))
  rwa [Equiv.symm_swap] at h

instance : IsIso (lineSwap S) :=
  ⟨lineSwap S, lineSwap_lineSwap S, lineSwap_lineSwap S⟩

@[reassoc (attr := simp)]
lemma lineSwap_over :
    lineSwap S ≫ ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S = ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S :=
  rename_over S _

variable {S} in
/-- The swap of the projective line is compatible with base change. -/
@[reassoc]
lemma map_comp_lineSwap {S' : Scheme.{u}} (g : S' ⟶ S) :
    map (Option (ULift.{u} (Fin 1))) g ≫ lineSwap S =
      lineSwap S' ≫ map (Option (ULift.{u} (Fin 1))) g :=
  map_comp_rename g _

/-- The automorphism `σ × σ` of `ℙ¹_P ≅ P ×_S P`, `P = ℙ¹_S`, swapping both factors: it is `σ`
on the base `P` (through the structure morphism `ℙ¹_P ⟶ P`) and on the second factor (through
`map (P ↘ S)`). -/
def diagonalLineSwap :
    ℙ(Option (ULift.{u} (Fin 1)); ℙ(Option (ULift.{u} (Fin 1)); S)) ⟶
      ℙ(Option (ULift.{u} (Fin 1)); ℙ(Option (ULift.{u} (Fin 1)); S)) :=
  (isPullback_map (Option (ULift.{u} (Fin 1))) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).lift
    (map _ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) ≫ lineSwap S)
    (ℙ(Option (ULift.{u} (Fin 1)); ℙ(Option (ULift.{u} (Fin 1)); S)) ↘
      ℙ(Option (ULift.{u} (Fin 1)); S) ≫ lineSwap S)
    (by simp)

@[reassoc (attr := simp)]
lemma diagonalLineSwap_map :
    diagonalLineSwap S ≫ map _ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) =
      map _ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) ≫ lineSwap S :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma diagonalLineSwap_over :
    diagonalLineSwap S ≫ ℙ(Option (ULift.{u} (Fin 1)); ℙ(Option (ULift.{u} (Fin 1)); S)) ↘
        ℙ(Option (ULift.{u} (Fin 1)); S) =
      ℙ(Option (ULift.{u} (Fin 1)); ℙ(Option (ULift.{u} (Fin 1)); S)) ↘
        ℙ(Option (ULift.{u} (Fin 1)); S) ≫ lineSwap S :=
  IsPullback.lift_snd _ _ _ _

@[reassoc (attr := simp)]
lemma diagonalLineSwap_diagonalLineSwap : diagonalLineSwap S ≫ diagonalLineSwap S = 𝟙 _ :=
  hom_ext_map _ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (by simp) (by simp)

instance : IsIso (diagonalLineSwap S) :=
  ⟨diagonalLineSwap S, diagonalLineSwap_diagonalLineSwap S,
    diagonalLineSwap_diagonalLineSwap S⟩

/-- The automorphism `σ × σ` fixes the diagonal. -/
@[reassoc]
lemma diagonal_diagonalLineSwap :
    diagonal (Option (ULift.{u} (Fin 1))) S ≫ diagonalLineSwap S =
      lineSwap S ≫ diagonal (Option (ULift.{u} (Fin 1))) S :=
  hom_ext_map _ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (by simp) (by simp)

/-- The diagonal is its own base change along `σ × σ`. -/
lemma isPullback_diagonal_diagonalLineSwap :
    IsPullback (lineSwap S) (diagonal (Option (ULift.{u} (Fin 1))) S)
      (diagonal (Option (ULift.{u} (Fin 1))) S) (diagonalLineSwap S) :=
  IsPullback.of_horiz_isIso ⟨(diagonal_diagonalLineSwap S).symm⟩

/-- The base change `map σ` of the swap along `ℙ¹_P ⟶ P` is the fibrewise swap followed by
`σ × σ`. -/
lemma map_lineSwap :
    map (Option (ULift.{u} (Fin 1))) (lineSwap S) =
      lineSwap ℙ(Option (ULift.{u} (Fin 1)); S) ≫ diagonalLineSwap S := by
  refine hom_ext_map _ (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) (by simp) ?_
  rw [← map_comp, lineSwap_over, Category.assoc, diagonalLineSwap_map,
    ← map_comp_lineSwap_assoc, lineSwap_lineSwap, Category.comp_id]

end AlgebraicGeometry.ProjectiveSpace
