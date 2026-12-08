/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Triangle composites read through an adjunction

Let `adj : F' ⊣ G'` be an adjunction, and let `φ : F ⋙ eB ≅ eA ⋙ F'` and
`ψ : G ⋙ eA ≅ eB ⋙ G'` identify functors `F` and `G` with `F'` and `G'` after functors `eA` and
`eB`. A morphism `η : M ⟶ G (F M)` carried by `eA` to the unit of `adj`, and a morphism
`ε : F (G K) ⟶ K` carried by `eB` to the counit of `adj`, have triangle composites carried to
identities. No naturality of `η` or `ε` is needed.

## Main statements

* `CategoryTheory.Adjunction.map_comp_map_eq_id_of_unit_counit`: `eA (η_{G K} ≫ G ε_K) = 𝟙`.
* `CategoryTheory.Adjunction.map_map_comp_eq_id_of_unit_counit`: `eB (F η_M ≫ ε_{F M}) = 𝟙`.

## Implementation details

The typical instance: `eA` and `eB` evaluate towers of sheaves at a level `n`, and `adj` is the
finite adjunction at that level.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
  {F : A ⥤ B} {G : B ⥤ A} {eA : A ⥤ A'} {eB : B ⥤ B'} {F' : A' ⥤ B'} {G' : B' ⥤ A'}
  (adj : F' ⊣ G') (φ : F ⋙ eB ≅ eA ⋙ F') (ψ : G ⋙ eA ≅ eB ⋙ G')

/-- Let `adj : F' ⊣ G'` and let `φ : F ⋙ eB ≅ eA ⋙ F'` and `ψ : G ⋙ eA ≅ eB ⋙ G'` identify
`F` and `G` with `F'` and `G'` after `eA` and `eB`. If `η : G K ⟶ G (F (G K))` and
`ε : F (G K) ⟶ K` are carried to the unit and the counit of `adj`, then the triangle
composite `η ≫ G ε` is carried to the identity. -/
theorem map_comp_map_eq_id_of_unit_counit {K : B} (η : G.obj K ⟶ G.obj (F.obj (G.obj K)))
    (ε : F.obj (G.obj K) ⟶ K)
    (hη : eA.map η ≫ ψ.hom.app (F.obj (G.obj K)) ≫ G'.map (φ.hom.app (G.obj K)) =
      adj.unit.app (eA.obj (G.obj K)))
    (hε : F'.map (ψ.inv.app K) ≫ φ.inv.app (G.obj K) ≫ eB.map ε =
      adj.counit.app (eB.obj K)) :
    eA.map (η ≫ G.map ε) = 𝟙 _ := by
  have hη' : eA.map η = adj.unit.app (eA.obj (G.obj K)) ≫ G'.map (φ.inv.app (G.obj K)) ≫
      ψ.inv.app (F.obj (G.obj K)) := by
    rw [← hη]
    simp [← G'.map_comp_assoc]
  have hε' : φ.inv.app (G.obj K) ≫ eB.map ε =
      F'.map (ψ.hom.app K) ≫ adj.counit.app (eB.obj K) := by
    rw [← hε, ← F'.map_comp_assoc]
    simp
  have hψ : eA.map (G.map ε) =
      ψ.hom.app (F.obj (G.obj K)) ≫ G'.map (eB.map ε) ≫ ψ.inv.app K := by
    have := ψ.hom.naturality ε
    simp only [Functor.comp_map] at this
    rw [← reassoc_of% this]
    simp
  rw [eA.map_comp, hη', hψ]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← G'.map_comp_assoc, hε', G'.map_comp_assoc]
  have hn := adj.unit.naturality (ψ.hom.app K)
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [← reassoc_of% hn, right_triangle_components_assoc]
  simp

/-- Let `adj : F' ⊣ G'` and let `φ : F ⋙ eB ≅ eA ⋙ F'` and `ψ : G ⋙ eA ≅ eB ⋙ G'` identify
`F` and `G` with `F'` and `G'` after `eA` and `eB`. If `η : M ⟶ G (F M)` and
`ε : F (G (F M)) ⟶ F M` are carried to the unit and the counit of `adj`, then the triangle
composite `F η ≫ ε` is carried to the identity. -/
theorem map_map_comp_eq_id_of_unit_counit {M : A} (η : M ⟶ G.obj (F.obj M))
    (ε : F.obj (G.obj (F.obj M)) ⟶ F.obj M)
    (hη : eA.map η ≫ ψ.hom.app (F.obj M) ≫ G'.map (φ.hom.app M) = adj.unit.app (eA.obj M))
    (hε : F'.map (ψ.inv.app (F.obj M)) ≫ φ.inv.app (G.obj (F.obj M)) ≫ eB.map ε =
      adj.counit.app (eB.obj (F.obj M))) :
    eB.map (F.map η ≫ ε) = 𝟙 _ := by
  have hη' : eA.map η = adj.unit.app (eA.obj M) ≫ G'.map (φ.inv.app M) ≫
      ψ.inv.app (F.obj M) := by
    rw [← hη]
    simp [← G'.map_comp_assoc]
  have hε' : eB.map ε = φ.hom.app (G.obj (F.obj M)) ≫ F'.map (ψ.hom.app (F.obj M)) ≫
      adj.counit.app (eB.obj (F.obj M)) := by
    rw [← hε, ← F'.map_comp_assoc]
    simp
  have hφ : eB.map (F.map η) =
      φ.hom.app M ≫ F'.map (eA.map η) ≫ φ.inv.app (G.obj (F.obj M)) := by
    have := φ.hom.naturality η
    simp only [Functor.comp_map] at this
    rw [← reassoc_of% this]
    simp
  rw [eB.map_comp, hφ, hε', hη']
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, F'.map_comp]
  rw [← F'.map_comp_assoc (ψ.inv.app (F.obj M)), Iso.inv_hom_id_app, F'.map_id,
    Category.id_comp]
  have hn : F'.map (G'.map (φ.inv.app M)) ≫ adj.counit.app (eB.obj (F.obj M)) =
      adj.counit.app (F'.obj (eA.obj M)) ≫ φ.inv.app M :=
    adj.counit.naturality (φ.inv.app M)
  rw [hn, left_triangle_components_assoc]
  simp

end CategoryTheory.Adjunction
