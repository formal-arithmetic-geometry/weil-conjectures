/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTowerClass
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalChernClass
public import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import WeilConjectures.AlgebraicGeometry.Picard.UniversalAdjointSection

/-!
# The two line bundles of the diagonal of the projective line agree

Let `P = ℙ¹_S` and `W = P ×_S P` with diagonal `Δ : P ⟶ W`. The line bundle `𝒪_W(Δ)` can be
transported to `W` from two models: from `ProjectiveLine S ×_S ProjectiveLine S` along the
isomorphism `projectiveLineFibreSquareIso` induced by a presentation of `P`, and from `ℙ¹_P`
along the chart `projectiveLineFibreSquareChart`. Both isomorphisms carry `Δ` to the respective
diagonal, so both transports give the class of the dual of the ideal sheaf of `Δ`.

## Main statements

* `AlgebraicGeometry.Scheme.Pic.map_ofIsInvertible_dual_ker`: the pullback of the line bundle
  of a Cartier divisor along an isomorphism is the line bundle of the transported divisor.
* `ofIsInvertible_pullback_diagonalLine_eq_map_projectiveLineDiagonalPic`
  (in `AlgebraicGeometry.ProEtale.SpTowerCalculus`): the two transports of `𝒪(Δ)` to `W`
  agree in `Pic W`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

open Scheme

/-- If `j ≫ φ = e ≫ i` with `φ` and `e` isomorphisms and `i` quasi-compact, then the kernel of
`j` is the pullback of the kernel of `i` along `φ`. -/
theorem Scheme.Hom.comap_ker_of_comp_eq_comp {W V Z Z' : Scheme.{u}} (φ : W ⟶ V) [IsIso φ]
    (i : Z ⟶ V) [QuasiCompact i] (j : Z' ⟶ W) (e : Z' ⟶ Z) [IsIso e] (h : j ≫ φ = e ≫ i) :
    i.ker.comap φ = j.ker :=
  (Scheme.Hom.ker_of_isPullback i φ (IsPullback.of_horiz_isIso ⟨h.symm⟩)).symm

/-- If `j ≫ φ = e ≫ i` with `φ` and `e` isomorphisms, `i` quasi-compact with invertible ideal
sheaf, then the ideal sheaf of `j` is invertible. -/
theorem Scheme.Hom.isInvertible_ker_of_comp_eq_comp {W V Z Z' : Scheme.{u}} (φ : W ⟶ V)
    [IsIso φ] (i : Z ⟶ V) [QuasiCompact i] (j : Z' ⟶ W) (e : Z' ⟶ Z) [IsIso e]
    (h : j ≫ φ = e ≫ i) (hi : i.ker.IsInvertible) : j.ker.IsInvertible :=
  Scheme.Hom.comap_ker_of_comp_eq_comp φ i j e h ▸ hi.comap_of_flat φ

/-- **Transport of the line bundle of a divisor along an isomorphism.** If `j ≫ φ = e ≫ i` with
`φ` and `e` isomorphisms and `i` quasi-compact with invertible ideal sheaf, then pulling back
the class of the dual of the ideal of `i` along `φ` gives the class of the dual of the ideal of
`j`. -/
theorem Scheme.Pic.map_ofIsInvertible_dual_ker {W V Z Z' : Scheme.{u}} (φ : W ⟶ V) [IsIso φ]
    (i : Z ⟶ V) [QuasiCompact i] (j : Z' ⟶ W) (e : Z' ⟶ Z) [IsIso e] (h : j ≫ φ = e ≫ i)
    (hi : i.ker.IsInvertible) (hj : j.ker.IsInvertible) :
    letI := hi.isInvertible_dual_toModules
    letI := hj.isInvertible_dual_toModules
    Pic.map φ (Pic.ofIsInvertible (Modules.dual i.ker.toModules)) =
      Pic.ofIsInvertible (Modules.dual j.ker.toModules) := by
  have := hi.isInvertible_dual_toModules
  have := hj.isInvertible_dual_toModules
  have hker := Scheme.Hom.comap_ker_of_comp_eq_comp φ i j e h
  obtain ⟨iso⟩ := hi.nonempty_pullback_dual_toModules_iso φ (hker ▸ hj)
  rw [Pic.map_ofIsInvertible]
  exact (Pic.eq_ofIsInvertible_iff _ _).2 ⟨Pic.ofIsInvertibleIso _ ≪≫ iso ≪≫
    eqToIso (congrArg (fun J : W.IdealSheafData ↦ Modules.dual J.toModules) hker)⟩

namespace ProEtale.SpTowerCalculus

open SpTowerClasses

variable (S : Scheme.{u})

set_option hygiene false in
/-- The projective line `P = ℙ¹_S`. -/
local notation "𝐏" => ℙ(Option (ULift.{u} (Fin 1)); S)

set_option hygiene false in
/-- The compactification `(𝟙, ℙ¹_S ⟶ S)` of the projective line. -/
local notation "𝐜" => projectiveLineCompactification S

attribute [local instance] diagonalLine_invertible in
/-- **The two transports of `𝒪(Δ)` agree.** On `W = P ×_S P`, the pullback of the line bundle of
the diagonal of `ProjectiveLine S` along `projectiveLineFibreSquareIso` and the pullback of the
line bundle of the diagonal of `ℙ¹_P` along `projectiveLineFibreSquareChart` have the same class:
both are the class of `𝒪_W(Δ)`. -/
theorem ofIsInvertible_pullback_diagonalLine_eq_map_projectiveLineDiagonalPic
    (ψ : 𝐏 ≅ ProjectiveLine S) (hψ : ψ.hom ≫ (ProjectiveLine S ↘ S) = 𝐏 ↘ S) :
    Scheme.Pic.ofIsInvertible
        ((Scheme.Modules.pullback (projectiveLineFibreSquareIso S ψ hψ).hom).obj
          (diagonalLine S)) =
      Pic.map (projectiveLineFibreSquareChart S).hom (projectiveLineDiagonalPic S) := by
  have hΔ : (𝐜).selfGraph.ker.IsInvertible :=
    Scheme.Hom.isInvertible_ker_of_comp_eq_comp _ _ _ ψ.hom
      (selfGraph_comp_projectiveLineFibreSquareIso_hom S ψ hψ) (diagonalImmersion_cartier S)
  rw [← Pic.map_ofIsInvertible]
  exact (Pic.map_ofIsInvertible_dual_ker _ _ _ ψ.hom
    (selfGraph_comp_projectiveLineFibreSquareIso_hom S ψ hψ) (diagonalImmersion_cartier S)
      hΔ).trans
    (Pic.map_ofIsInvertible_dual_ker _ _ _ (𝟙 _)
      ((selfGraph_comp_projectiveLineFibreSquareChart_hom S).trans (Category.id_comp _).symm)
      (Scheme.Hom.isInvertible_ker_of_isRegularImmersion _) hΔ).symm

end ProEtale.SpTowerCalculus

end AlgebraicGeometry
