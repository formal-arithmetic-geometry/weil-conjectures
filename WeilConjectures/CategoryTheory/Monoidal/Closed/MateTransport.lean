/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Transport of a mate along a lax monoidal functor

Let `L : P ⥤ S` be a lax monoidal functor and `z : 𝟙 ⟶ L E` the transport along `L` of a
morphism `m : 𝟙 ⟶ X` through `χ : X ⟶ U H`, `U H ⟶ U E` and `θ : U ⟶ L`. If `m` is the mate of
`w : L A ⟶ U B` for an evaluation `ev' : L A ⊗ X ⟶ U B`, and `χ` is compatible with the
evaluations `ev'` and `ev : A ⊗ H ⟶ B` through `θ` and the lax structure of `L`, then pairing
`z` with `L A ≅ K` through `L pairing` gives back `w`
(`CategoryTheory.Functor.LaxMonoidal.tensorHom_comp_μ_comp_map_eq_of_mate`).

All data are plain objects and morphisms, so that the statement applies to large composites whose
components are only identified up to definitional equality: the closed structures, the
components of `θ` and its naturality enter through hypotheses.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory.Functor.LaxMonoidal

variable {S P : Type*} [Category S] [Category P] [MonoidalCategory S] [MonoidalCategory P]

/-- **Transport of a mate along a lax monoidal functor.** Let `m : 𝟙 ⟶ X` be the mate of
`w : L A ⟶ U B` for `ev' : L A ⊗ X ⟶ U B`, `χ : X ⟶ U H` compatible through `θH`, `θB` with
`ev'` and `ev : A ⊗ H ⟶ B`, `κ : U H ⟶ L' E` with `κ ≫ θE = θH ≫ L κ'`, and `pairing` with
`A ◁ κ' ≫ pairing = ev`. Then `z = m ≫ χ ≫ κ ≫ θE` paired with `L A` through `L pairing`,
followed by `φ` with `θB ≫ φ = c`, is `w ≫ c` read through `e : L A ≅ K`. -/
lemma tensorHom_comp_μ_comp_map_eq_of_mate (L : P ⥤ S) [L.LaxMonoidal] {A B E H : P}
    {X UB UH UE : S} {K K' : S} (e : L.obj A ≅ K) (m : 𝟙_ S ⟶ X) (ev' : L.obj A ⊗ X ⟶ UB)
    (w : L.obj A ⟶ UB) (hm : L.obj A ◁ m ≫ ev' = (ρ_ _).hom ≫ w) (χ : X ⟶ UH)
    (θH : UH ⟶ L.obj H) (θB : UB ⟶ L.obj B) (ev : A ⊗ H ⟶ B)
    (hχ : L.obj A ◁ (χ ≫ θH) ≫ μ L A H ≫ L.map ev = ev' ≫ θB)
    (κ : UH ⟶ UE) (θE : UE ⟶ L.obj E) (κ' : H ⟶ E) (hκ : κ ≫ θE = θH ≫ L.map κ')
    (pairing : A ⊗ E ⟶ B) (hpairing : A ◁ κ' ≫ pairing = ev)
    (z : 𝟙_ S ⟶ L.obj E) (hz : z = m ≫ χ ≫ κ ≫ θE) (φ : L.obj B ⟶ K') (c : UB ⟶ K')
    (hφ : θB ≫ φ = c) (r : K ⟶ K') (hr : e.inv ≫ w ≫ c = r) :
    (ρ_ K).inv ≫ (e.inv ⊗ₘ z) ≫ μ L A E ≫ L.map pairing ≫ φ = r := by
  subst hz hr hφ
  have h₁ : L.obj A ◁ (m ≫ χ ≫ κ ≫ θE) ≫ μ L A E ≫ L.map pairing =
      (ρ_ _).hom ≫ w ≫ θB := by
    rw [← reassoc_of% hm, ← hχ, ← hpairing, Functor.map_comp, ← μ_natural_right_assoc, hκ]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, reassoc_of% h₁,
    ← MonoidalCategory.rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Functor.LaxMonoidal
