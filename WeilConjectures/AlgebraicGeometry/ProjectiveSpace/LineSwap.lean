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

The swap exchanges the two standard charts of `ℙ¹_S`: the chart at infinity `z ↦ [z : 1]` is the
standard chart `t ↦ [1 : t]` followed by `σ`
(`AlgebraicGeometry.ProjectiveSpace.lineInfinityChart_eq`). This is checked on the integral
model, where `σ` acts on the standard affine charts of `Proj ℤ[T_∞, T₀]` through the renaming
of the variables (`AlgebraicGeometry.Proj.exists_awayι_comp_renameMap`).

## Main definitions

- `AlgebraicGeometry.ProjectiveSpace.lineSwap`: the involution `σ` of `ℙ¹_S`.
- `AlgebraicGeometry.ProjectiveSpace.diagonalLineSwap`: the automorphism `σ × σ` of `ℙ¹_P`.

## Main statements

- `AlgebraicGeometry.ProjectiveSpace.map_lineSwap`: `map σ` is the fibrewise swap followed by
  `σ × σ`.
- `AlgebraicGeometry.ProjectiveSpace.lineInfinityChart_eq`,
  `AlgebraicGeometry.ProjectiveSpace.toRelativeProjectiveSpace_eq`: the two charts of `ℙ¹_S`
  differ by `σ`.

## Implementation details

`AlgebraicGeometry.AffineSpace.reindex_toSpecMvPoly` belongs in
`WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace`, and
`AlgebraicGeometry.Proj.exists_awayι_comp_renameMap` next to `AlgebraicGeometry.Proj.renameMap`
in `WeilConjectures.Compactification.AffineCharts`; they are kept here to avoid rebuilding the
many files importing those.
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

section Charts

open MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

namespace AffineSpace

/-- Reindexing the coordinates of `𝔸(n; S)` is `Spec` of the renaming of the variables of the
integral model. -/
@[reassoc]
lemma reindex_toSpecMvPoly {n m : Type u} (i : m → n) (S : Scheme.{u}) :
    reindex i S ≫ toSpecMvPoly m S =
      toSpecMvPoly n S ≫ Spec.map (CommRingCat.ofHom (rename i).toRingHom) := by
  apply (toSpecMvPolyIntEquiv m).injective
  funext j
  rw [toSpecMvPolyIntEquiv_comp, toSpecMvPolyIntEquiv_comp_SpecMap, ← coord, reindex_appTop_coord]
  simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
  rfl

end AffineSpace

namespace Proj

variable {σ τ : Type u}

/-- The renaming map of projective spectra on the standard affine charts: if the renaming `E`
sends `Tᵢ` to `t`, then `D₊(t)` is mapped to `D₊(Tᵢ)` by `Spec` of a ring map sending
`Tⱼ / Tᵢ` to `E(Tⱼ) / t`. -/
lemma exists_awayι_comp_renameMap (E : σ ≃ τ) (i : σ) (t : MvPolynomial τ (ULift.{u} ℤ))
    (ht : t ∈ homogeneousSubmodule τ (ULift.{u} ℤ) 1) (h : renameGradedHom E (X i) = t) :
    ∃ φ : Away (homogeneousSubmodule σ (ULift.{u} ℤ)) (X i) →+*
        Away (homogeneousSubmodule τ (ULift.{u} ℤ)) t,
      (∀ j, φ (Away.mk _ (X_mem_homogeneousSubmodule_one _ i) 1 (X j)
          (by simpa using X_mem_homogeneousSubmodule_one (ULift.{u} ℤ) j)) =
        Away.mk _ ht 1 (X (E j))
          (by simpa using X_mem_homogeneousSubmodule_one (ULift.{u} ℤ) (E j))) ∧
      awayι _ t ht Nat.one_pos ≫ renameMap E =
        Spec.map (CommRingCat.ofHom φ) ≫
          awayι _ (X i) (X_mem_homogeneousSubmodule_one _ i) Nat.one_pos := by
  subst h
  refine ⟨Away.map (renameGradedHom E) (X i), fun j ↦ ?_, ?_⟩
  · rw [Away.map_mk]
    apply HomogeneousLocalization.val_injective
    simp [Away.val_mk]
  · rw [renameMap]
    exact awayι_comp_map (renameGradedHom E) _ Nat.one_pos (X i)
      (X_mem_homogeneousSubmodule_one _ i)

end Proj

end AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpace

variable (B : Scheme.{u})

/-- **The chart at infinity is the swapped standard chart.** The chart at infinity
`z ↦ [z : 1]` onto `D₊(T₀)` (`AlgebraicGeometry.ProjectiveSpace.lineInfinityChart`) is the
standard chart `t ↦ [1 : t]` onto `D₊(T_∞)`
(`AlgebraicGeometry.AffineSpace.toRelativeProjectiveSpace`)
followed by the swap `σ` of the two homogeneous coordinates. -/
lemma lineInfinityChart_eq :
    lineInfinityChart B =
      AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) B ≫ lineSwap B := by
  refine hom_ext _ B (by simp [lineSwap]) ?_
  -- the chart at infinity, read on the integral model through the chart `D₊(T₀) ≅ 𝔸¹`
  let e := @homogeneousLocalizationAwayXEquiv (ULift.{u} ℤ) _ _ (Classical.decEq _)
    (some (⟨0⟩ : ULift.{u} (Fin 1)))
  let U := Proj.basicOpen (homogeneousSubmodule (Option (ULift.{u} (Fin 1))) (ULift.{u} ℤ))
    (X (some (⟨0⟩ : ULift.{u} (Fin 1))))
  have hsq := standardOpenIso_hom_toSpecMvPoly (Option (ULift.{u} (Fin 1))) B (some ⟨0⟩)
  have h₁ : (standardOpenIso (Option (ULift.{u} (Fin 1))) B (some ⟨0⟩)).inv ≫
      (toProjInt _ B).resLE U (standardOpen _ B (some ⟨0⟩)) le_rfl =
      AffineSpace.toSpecMvPoly _ B ≫
        (projIntBasicOpenIso (Option (ULift.{u} (Fin 1))) (some ⟨0⟩)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hsq]
  have h₂ : (lineInfinityOpen B).ι ≫ toProjInt _ B =
      (toProjInt _ B).resLE U (standardOpen _ B (some ⟨0⟩)) le_rfl ≫ U.ι :=
    (Scheme.Hom.resLE_comp_ι _ _).symm
  have h₃ : (projIntBasicOpenIso (Option (ULift.{u} (Fin 1))) (some ⟨0⟩)).inv ≫ U.ι =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        Proj.awayι _ _ (X_mem_homogeneousSubmodule_one _ _) Nat.one_pos := by
    have hS : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext x
      simp
    rw [Iso.inv_comp_eq, projIntBasicOpenIso_hom, Category.assoc, reassoc_of% hS,
      ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  -- the swapped standard chart, read on the integral model
  obtain ⟨φ, hφ, hmap⟩ := Proj.exists_awayι_comp_renameMap
    (Equiv.swap (none : Option (ULift.{u} (Fin 1))) (some ⟨0⟩)) (some ⟨0⟩) (X none)
    (MvPolynomial.isHomogeneous_X_none) (by simp)
  rw [lineInfinityChart, Category.assoc, Category.assoc, h₂,
    reassoc_of% h₁, Category.assoc, lineSwap, rename_toProjInt,
    AffineSpace.toRelativeProjectiveSpace_toProjInt_assoc, AffineSpace.toProjectiveSpaceInt,
    Category.assoc, hmap, AffineSpace.reindex_toSpecMvPoly_assoc, h₃]
  -- both send `T_∞ / T₀` to the coordinate
  congr 1
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  rw [← cancel_epi e.symm.toRingEquiv.toCommRingCatIso.hom]
  refine AffineSpace.of_mvPolynomial_int_ext fun j ↦ ?_
  obtain rfl : j = ⟨none, by simp⟩ := Subsingleton.elim _ _
  simp [e, hφ]

/-- The standard chart `t ↦ [1 : t]` onto `D₊(T_∞)` is the chart at infinity `z ↦ [z : 1]`
followed by the swap of the two homogeneous coordinates. -/
lemma toRelativeProjectiveSpace_eq :
    AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) B =
      lineInfinityChart B ≫ lineSwap B := by
  rw [lineInfinityChart_eq, Category.assoc, lineSwap_lineSwap, Category.comp_id]

end AlgebraicGeometry.ProjectiveSpace

end Charts
