/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateConjugateComp

/-!
# Adjoints under comparisons of adjunctions

Three computations of adjoints (`Adjunction.homEquiv`) through comparisons of adjunctions.

* `CategoryTheory.homEquiv_comp_inv_mateEquiv_app_comp_map`: for a 2-square `α` between
  `L₁ ⊣ R₁` and `L₂ ⊣ R₂`, the adjoint along `L₂ ⊣ R₂` of an arrow coming from `L₁`, followed
  by the inverse of the mate of `α`, is `G` of the adjoint along `L₁ ⊣ R₁`.
* `CategoryTheory.Adjunction.map_homEquiv_comp_app_eq_unit_comp_map`: comparisons
  `L ⋙ q ≅ p ⋙ L'` and `R ⋙ p ≅ q ⋙ R'` carrying the unit at `M` to the unit at `p M` carry
  the adjoint of an isomorphism `L M ≅ N` to the adjoint of the corresponding isomorphism
  `L' (p M) ≅ q N`.
* `CategoryTheory.Adjunction.map_homEquiv_comp_eq_homEquiv`: functors compared with two
  adjunctions compatibly with the counits carry adjuncts to adjuncts.
-/

@[expose] public section

namespace CategoryTheory

section HomEquiv

variable {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- The adjoint along `L₂ ⊣ R₂` of `L₂ c ≅ L₂ (G c') ⟶ H (L₁ c') ≅ H x' ≅ x`, followed by `R₂` of
`x ≅ H x'`, the inverse of the mate of `α` at `x'` and `G δ'`, is `G` of the adjoint of
`L₁ c' ≅ x'` followed by `δ'`, read through `G c' ≅ c`. -/
theorem homEquiv_comp_inv_mateEquiv_app_comp_map (α : TwoSquare G L₁ L₂ H) {c' : C} {x' : D}
    {c : E} {x : F} {K' : C} [IsIso ((mateEquiv adj₁ adj₂ α).app x')] (eG : G.obj c' ≅ c)
    (eH : H.obj x' ≅ x) (e' : L₁.obj c' ≅ x') (δ' : R₁.obj x' ⟶ K') :
    adj₂.homEquiv _ _ (L₂.map eG.inv ≫ α.app c' ≫ H.map e'.hom ≫ eH.hom) ≫ R₂.map eH.inv ≫
        inv ((mateEquiv adj₁ adj₂ α).app x') ≫ G.map δ' =
      eG.inv ≫ G.map (adj₁.homEquiv _ _ e'.hom ≫ δ') := by
  have h1 : adj₂.homEquiv _ _ (L₂.map eG.inv ≫ α.app c' ≫ H.map e'.hom ≫ eH.hom) =
      eG.inv ≫ adj₂.homEquiv _ _ (α.app c' ≫ H.map e'.hom) ≫ R₂.map eH.hom := by
    rw [Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right,
      Category.assoc]
  rw [h1, ← map_homEquiv_comp_mateEquiv_app adj₁ adj₂ α c' _ e'.hom]
  simp only [Category.assoc, ← R₂.map_comp_assoc, Iso.hom_inv_id, R₂.map_id, Category.id_comp,
    IsIso.hom_inv_id_assoc, G.map_comp]
end HomEquiv

namespace Adjunction

/-- Let `L ⊣ R` and `L' ⊣ R'` be adjunctions with comparisons `e : L ⋙ q ≅ p ⋙ L'` and
`d : R ⋙ p ≅ q ⋙ R'` carrying the unit at `M` to the unit at `p M`. If `θ : L M ≅ N` is carried
by `e` to `κ : L' (p M) ≅ q N`, then `p` carries the adjoint of `θ` to the adjoint of `κ`. -/
theorem map_homEquiv_comp_app_eq_unit_comp_map
    {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
    {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'} (a : L ⊣ R) (a' : L' ⊣ R')
    {p : C ⥤ C'} {q : D ⥤ D'} (e : L ⋙ q ≅ p ⋙ L') (d : R ⋙ p ≅ q ⋙ R') {M : C}
    (hu : p.map (a.unit.app M) ≫ d.hom.app (L.obj M) ≫ R'.map (e.hom.app M) =
      a'.unit.app (p.obj M)) {N : D} (θ : L.obj M ≅ N) (κ : L'.obj (p.obj M) ≅ q.obj N)
    (hθ : e.inv.app M ≫ q.map θ.hom = κ.hom) :
    p.map (a.unit.app M ≫ R.map θ.hom) ≫ d.hom.app N = a'.unit.app (p.obj M) ≫ R'.map κ.hom := by
  have hn := d.hom.naturality θ.hom
  simp only [Functor.comp_map] at hn
  rw [← hθ, ← hu, Functor.map_comp, Category.assoc, hn, Category.assoc, Category.assoc,
    ← R'.map_comp, Iso.hom_inv_id_app_assoc]

section Counit

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']

/-- Let `E₀ : A ⥤ A'` and `E₁ : B ⥤ B'` be compared with adjunctions `L ⊣ R` and `L' ⊣ R'` by
isomorphisms `a : L ⋙ E₁ ≅ E₀ ⋙ L'` and `b : R ⋙ E₀ ≅ E₁ ⋙ R'` compatible with the counits.
Then `E₀` carries the adjunct of `h : L P ⟶ N` to the adjunct of `a⁻¹ ≫ E₁ h`. -/
lemma map_homEquiv_comp_eq_homEquiv (E₀ : A ⥤ A') (E₁ : B ⥤ B')
    {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'}
    (adj : L ⊣ R) (adj' : L' ⊣ R') (a : L ⋙ E₁ ≅ E₀ ⋙ L') (b : R ⋙ E₀ ≅ E₁ ⋙ R')
    (hc : ∀ N, L'.map (b.hom.app N) ≫ adj'.counit.app (E₁.obj N) =
      a.inv.app (R.obj N) ≫ E₁.map (adj.counit.app N))
    {P : A} {N : B} (h : L.obj P ⟶ N) :
    E₀.map (adj.homEquiv _ _ h) ≫ b.hom.app N = adj'.homEquiv _ _ (a.inv.app P ≫ E₁.map h) := by
  have hb : b.hom = mateEquiv adj adj' a.inv := by
    ext N
    apply (adj'.homEquiv _ _).symm.injective
    simp only [homEquiv_counit]
    rw [hc]
    exact (mateEquiv_counit adj adj' a.inv N).symm
  rw [hb]
  exact map_homEquiv_comp_mateEquiv_app adj adj' a.inv P N h

end Counit

end Adjunction

end CategoryTheory
