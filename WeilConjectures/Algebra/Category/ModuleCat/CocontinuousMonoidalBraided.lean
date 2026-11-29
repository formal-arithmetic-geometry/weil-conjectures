/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Cocontinuous monoidal functors out of modules are braided

Let `R` be a commutative ring. A natural transformation out of a cocontinuous functor on
`R`-modules is determined by its component at the free module of rank one
(`ModuleCat.natTrans_ext_of_rankOne`). Consequently, a monoidal functor `F` from `R`-modules to a
braided monoidal category is compatible with the braidings as soon as it preserves colimits (`ModuleCat.map_braiding_hom_δ_of_preservesColimits`):
both sides of the braided axiom are natural in both variables, and at `R ⊗ R` the braidings are
identities.
-/

@[expose] public section

universe u v w

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal

namespace ModuleCat

variable {R : Type u} [CommRing R] {D : Type v} [Category.{w} D]

/-- A natural transformation out of a cocontinuous functor on `R`-modules is determined by its
component at the free module of rank one. -/
theorem natTrans_ext_of_rankOne {F G : ModuleCat.{u} R ⥤ D}
    [PreservesColimitsOfSize.{u, u} F] {α β : F ⟶ G}
    (h : α.app (ModuleCat.of R R) = β.app (ModuleCat.of R R)) : α = β := by
  have hfree (I : Type u) : α.app ((free R).obj I) = β.app ((free R).obj I) := by
    let c : Cofan (fun _ : I ↦ ModuleCat.of R R) :=
      Cofan.mk ((free R).obj I) (fun i ↦ ModuleCat.ofHom
        ((LinearMap.ringLmapEquivSelf R ℤ ((free R).obj I)).symm (freeMk i)))
    have hc : IsColimit c := by
      refine Cofan.IsColimit.mk _
        (fun s ↦ freeDesc (↾fun i ↦ s.inj i 1)) ?_ ?_
      · intro s i
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp [c]
      · intro s m hm
        apply free_hom_ext
        intro i
        have hi := congrArg (fun f : ModuleCat.of R R ⟶ s.pt ↦ f 1) (hm i)
        simpa [c, ModuleCat.comp_apply] using hi
    let K := Discrete.functor (fun _ : I ↦ ModuleCat.of R R)
    have hFc : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
    refine hFc.hom_ext fun j ↦ ?_
    simp only [Functor.mapCocone_ι_app]
    obtain ⟨j⟩ := j
    change F.map (c.inj j) ≫ α.app _ = F.map (c.inj j) ≫ β.app _
    rw [α.naturality, β.naturality]
    exact congrArg (· ≫ G.map (c.inj j)) h
  ext M
  let g : (free R).obj M ⟶ M := freeDesc (↾fun m ↦ m)
  have : Epi g := by
    rw [ModuleCat.epi_iff_surjective]
    intro m
    exact ⟨freeMk m, freeDesc_apply _ _⟩
  have : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink.{0, u, 0, u} F
  have : Epi (F.map g) := inferInstance
  rw [← cancel_epi (F.map g), α.naturality, β.naturality, hfree]

variable [MonoidalCategory D] [BraidedCategory D]

/-- **Cocontinuous monoidal functors out of modules are braided**: a monoidal functor `F` from
`R`-modules to a braided monoidal category satisfies
`F β_{X, Y} ≫ δ_{Y, X} = δ_{X, Y} ≫ β_{F X, F Y}` as soon as it preserves colimits. -/
theorem map_braiding_hom_δ_of_preservesColimits (F : ModuleCat.{u} R ⥤ D) [F.Monoidal]
    [PreservesColimitsOfSize.{u, u} F] (X Y : ModuleCat.{u} R) :
    F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom := by
  -- both sides as natural transformations in `X`, for fixed `Y`
  let lhs (Y : ModuleCat.{u} R) : tensorRight Y ⋙ F ⟶ F ⋙ tensorLeft (F.obj Y) :=
    { app X := F.map (β_ X Y).hom ≫ δ F Y X
      naturality X X' f := by
        dsimp
        rw [Category.assoc, δ_natural_right, ← F.map_comp_assoc, ← F.map_comp_assoc,
          BraidedCategory.braiding_naturality_left] }
  let rhs (Y : ModuleCat.{u} R) : tensorRight Y ⋙ F ⟶ F ⋙ tensorLeft (F.obj Y) :=
    { app X := δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom
      naturality X X' f := by
        dsimp
        rw [← δ_natural_left_assoc, BraidedCategory.braiding_naturality_left, Category.assoc] }
  -- the same in `Y`, for `X = R`
  let lhs' : tensorLeft (𝟙_ (ModuleCat.{u} R)) ⋙ F ⟶ F ⋙ tensorRight (F.obj (𝟙_ _)) :=
    { app Y := F.map (β_ (𝟙_ _) Y).hom ≫ δ F Y (𝟙_ _)
      naturality Y Y' f := by
        dsimp
        rw [Category.assoc, δ_natural_left, ← F.map_comp_assoc, ← F.map_comp_assoc,
          BraidedCategory.braiding_naturality_right] }
  let rhs' : tensorLeft (𝟙_ (ModuleCat.{u} R)) ⋙ F ⟶ F ⋙ tensorRight (F.obj (𝟙_ _)) :=
    { app Y := δ F (𝟙_ _) Y ≫ (β_ (F.obj (𝟙_ _)) (F.obj Y)).hom
      naturality Y Y' f := by
        dsimp
        rw [← δ_natural_right_assoc, BraidedCategory.braiding_naturality_right, Category.assoc] }
  -- at `R ⊗ R` both braidings are identities
  have hβ₁ : (β_ (𝟙_ (ModuleCat.{u} R)) (𝟙_ _)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have hβ₂ : (β_ (F.obj (𝟙_ (ModuleCat.{u} R))) (F.obj (𝟙_ _))).hom = 𝟙 _ := by
    rw [← cancel_mono (η F ⊗ₘ η F), ← BraidedCategory.braiding_naturality,
      braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  have h₀ : lhs'.app (𝟙_ _) = rhs'.app (𝟙_ _) := by
    change F.map (β_ _ _).hom ≫ _ = _ ≫ (β_ _ _).hom
    rw [hβ₁, hβ₂, F.map_id, Category.id_comp, Category.comp_id]
  have : PreservesColimitsOfSize.{u, u} (tensorLeft (𝟙_ (ModuleCat.{u} R)) ⋙ F) :=
    inferInstance
  have h₁ : lhs' = rhs' := natTrans_ext_of_rankOne h₀
  have h₂ (Y : ModuleCat.{u} R) : lhs Y = rhs Y := by
    have : PreservesColimitsOfSize.{u, u} (tensorRight Y) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)
    have : PreservesColimitsOfSize.{u, u} (tensorRight Y ⋙ F) := inferInstance
    exact natTrans_ext_of_rankOne (NatTrans.congr_app h₁ Y)
  exact NatTrans.congr_app (h₂ Y) X

end ModuleCat
