/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Natural families of universal arrows and counits

Let `adj : F ⊣ G`. A natural transformation `ε : G ⋙ F ⟶ 𝟭` whose components are universal
arrows, that is `β ↦ F.map β ≫ ε_Y` is a bijection `(M ⟶ G Y) ≃ (F M ⟶ Y)` for all `M` and `Y`,
is the counit of `adj` up to an automorphism of `G`.

## Main results

- `CategoryTheory.Adjunction.exists_iso_counit_eq_of_bijective`.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A natural transformation `ε : G ⋙ F ⟶ 𝟭 D` whose components are universal arrows, that is
`β ↦ F.map β ≫ ε_Y` is bijective on `M ⟶ G Y`, is the counit of `adj : F ⊣ G` up to an
automorphism `θ` of `G`. -/
theorem exists_iso_counit_eq_of_bijective {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (ε : G ⋙ F ⟶ 𝟭 D)
    (h : ∀ (M : C) (Y : D), Function.Bijective fun β : M ⟶ G.obj Y ↦ F.map β ≫ ε.app Y) :
    ∃ θ : G ≅ G, ∀ Y : D, ε.app Y = F.map (θ.hom.app Y) ≫ adj.counit.app Y := by
  let θ : G ⟶ G :=
    { app Y := adj.homEquiv _ _ (ε.app Y)
      naturality {Y Y'} f := by
        have := ε.naturality f
        dsimp at this
        rw [← adj.homEquiv_naturality_right, ← this, adj.homEquiv_naturality_left] }
  have hθ (Y : D) : F.map (θ.app Y) ≫ adj.counit.app Y = ε.app Y :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  have hcomp (M : C) (Y : D) (β : M ⟶ G.obj Y) :
      (adj.homEquiv _ _).symm (β ≫ θ.app Y) = F.map β ≫ ε.app Y := by
    rw [adj.homEquiv_naturality_left_symm]
    exact congrArg (F.map β ≫ ·) ((adj.homEquiv _ _).symm_apply_apply _)
  have (Y : D) : IsIso (θ.app Y) := by
    have hb (M : C) : Function.Bijective fun β : M ⟶ G.obj Y ↦ β ≫ θ.app Y := by
      have e : (fun β : M ⟶ G.obj Y ↦ β ≫ θ.app Y) =
          (adj.homEquiv _ _) ∘ fun β : M ⟶ G.obj Y ↦ F.map β ≫ ε.app Y := by
        funext β
        rw [Function.comp_apply, ← hcomp]
        exact ((adj.homEquiv _ _).apply_symm_apply _).symm
      rw [e]
      exact (adj.homEquiv _ _).bijective.comp (h M Y)
    obtain ⟨s, hs⟩ := (hb (G.obj Y)).2 (𝟙 _)
    refine ⟨s, (hb (G.obj Y)).1 ?_, hs⟩
    simp only [Category.assoc, hs, Category.comp_id, Category.id_comp]
  have := NatIso.isIso_of_isIso_app θ
  exact ⟨asIso θ, fun Y ↦ (hθ Y).symm⟩

end CategoryTheory.Adjunction
