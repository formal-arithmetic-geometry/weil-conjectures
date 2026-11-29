/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates through the conjugate square of right adjoints

For adjunctions `Lf ⊣ Rf`, `Lg ⊣ Rg`, `Lh ⊣ Rh`, `Lk ⊣ Rk` and a square
`α : Lg ⋙ Lk ⟶ Lf ⋙ Lh` of left adjoints, the mate `Rf ⋙ Lg ⟶ Lh ⋙ Rk` of `α` can be
computed from the conjugate square `β : Rh ⋙ Rf ⟶ Rk ⋙ Rg` of right adjoints: it is the
composite `Lg Rf ⟶ Lg Rf Rh Lh ⟶ Lg Rg Rk Lh ⟶ Rk Lh` of the unit of `Lh ⊣ Rh`, of `β`, and
of the counit of `Lg ⊣ Rg`.

## Main statements

- `CategoryTheory.mateEquiv_app_eq_conjugateEquiv`: the formula above.
-/

@[expose] public section

namespace CategoryTheory

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lg : A ⥤ A'} {Rg : A' ⥤ A}
  {Lh : B ⥤ B'} {Rh : B' ⥤ B} {Lk : A' ⥤ B'} {Rk : B' ⥤ A'}

/-- The mate of a square of left adjoints is computed from the conjugate square of right
adjoints, by the unit of `Lh ⊣ Rh` and the counit of `Lg ⊣ Rg`. -/
lemma mateEquiv_app_eq_conjugateEquiv (af : Lf ⊣ Rf) (ag : Lg ⊣ Rg) (ah : Lh ⊣ Rh)
    (ak : Lk ⊣ Rk) (α : Lg ⋙ Lk ⟶ Lf ⋙ Lh) (K : B) :
    (mateEquiv af ak (TwoSquare.mk _ _ _ _ α)).app K =
      Lg.map (Rf.map (ah.unit.app K)) ≫
        Lg.map ((conjugateEquiv (af.comp ah) (ag.comp ak) α).app (Lh.obj K)) ≫
        ag.counit.app (Rk.obj (Lh.obj K)) := by
  apply (ak.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, mateEquiv_counit]
  have hc := conjugateEquiv_counit (af.comp ah) (ag.comp ak) α (Lh.obj K)
  simp only [Functor.comp_obj, Functor.comp_map, Adjunction.comp_counit_app] at hc
  simp only [Functor.map_comp, Category.assoc]
  rw [hc]
  have hn := α.naturality (Rf.map (ah.unit.app K))
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, ← Lh.map_comp_assoc, af.counit_naturality, Lh.map_comp_assoc,
    ah.left_triangle_components, Category.comp_id]

end CategoryTheory
