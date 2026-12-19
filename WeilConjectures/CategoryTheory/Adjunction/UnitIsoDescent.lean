/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.HomEquivComparison

/-!
# Descent along right adjoints with invertible unit, and evaluation of mates

Let `R` be a right adjoint whose unit is invertible.

* `CategoryTheory.Adjunction.isoOfWhiskerLeft`: a natural isomorphism `R ⋙ F ≅ R ⋙ G` descends
  to `F ≅ G`.
* `CategoryTheory.Adjunction.natTrans_ext_of_app_obj`: natural transformations `F ⟶ G` agreeing
  on the objects `R M` are equal.
* `CategoryTheory.map_mateEquiv_app_comp`: functors compatible with two adjunctions carry mates
  to mates.
-/

@[expose] public noncomputable section

namespace CategoryTheory

namespace Adjunction

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {L : D ⥤ C} {R : C ⥤ D}
  (adj : L ⊣ R) [IsIso adj.unit]

/-- A natural isomorphism `R ⋙ F ≅ R ⋙ G` descends to `F ≅ G` along a right adjoint `R` whose
unit is invertible: `F ≅ (L ⋙ R) ⋙ F ≅ L ⋙ R ⋙ G ≅ G`. -/
def isoOfWhiskerLeft {F G : D ⥤ E} (φ : R ⋙ F ≅ R ⋙ G) : F ≅ G :=
  (Functor.leftUnitor F).symm ≪≫ Functor.isoWhiskerRight (asIso adj.unit) F ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L φ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (asIso adj.unit).symm G ≪≫
    Functor.leftUnitor G

/-- The descended isomorphism `isoOfWhiskerLeft` is the given one on objects `R M`. -/
@[simp]
lemma isoOfWhiskerLeft_hom_app_obj {F G : D ⥤ E} (φ : R ⋙ F ≅ R ⋙ G) (M : C) :
    (adj.isoOfWhiskerLeft φ).hom.app (R.obj M) = φ.hom.app M := by
  have hn := φ.hom.naturality (adj.counit.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  have hinv : inv (adj.unit.app (R.obj M)) = R.map (adj.counit.app M) :=
    IsIso.inv_eq_of_hom_inv_id (adj.right_triangle_components M)
  simp only [isoOfWhiskerLeft, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    asIso_hom, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_inv_app, asIso_inv, Functor.leftUnitor_hom_app,
    Category.id_comp, NatIso.isIso_inv_app, Functor.map_inv]
  erw [Category.comp_id]
  rw [← Functor.map_inv, hinv, ← hn, ← Category.assoc, ← F.map_comp, adj.right_triangle_components]
  simp

/-- Natural transformations out of a functor on the target of a right adjoint `R` with
invertible unit agree as soon as they agree on the objects `R M`. -/
lemma natTrans_ext_of_app_obj {L' : D ⥤ C} (adj' : L' ⊣ R) [IsIso adj'.unit] {F G : D ⥤ E}
    {ψ₁ ψ₂ : F ⟶ G} (h : ∀ M : C, ψ₁.app (R.obj M) = ψ₂.app (R.obj M)) : ψ₁ = ψ₂ := by
  ext K
  rw [← cancel_mono (G.map (adj'.unit.app K)), ← ψ₁.naturality, ← ψ₂.naturality]
  exact congrArg _ (h (L'.obj K))

end Adjunction

section Mate

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']

/-- Let `E₀ : A ⥤ A'` and `E₁ : B ⥤ B'` be compared with adjunctions `L ⊣ R` and `L' ⊣ R'` by
isomorphisms `a : L ⋙ E₁ ≅ E₀ ⋙ L'` and `b : R ⋙ E₀ ≅ E₁ ⋙ R'` compatible with the counits, and
with endofunctors `G, H` and `G', H'` by `τG : G ⋙ E₀ ≅ E₀ ⋙ G'` and `τH : H ⋙ E₁ ≅ E₁ ⋙ H'`.
If `E₁` carries a square `α : G ⋙ L ⟶ L ⋙ H` to `α' : G' ⋙ L' ⟶ L' ⋙ H'`, then `E₀` carries the
mate of `α` to the mate of `α'`. -/
lemma map_mateEquiv_app_comp (E₀ : A ⥤ A') (E₁ : B ⥤ B')
    {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'}
    (adj : L ⊣ R) (adj' : L' ⊣ R') (a : L ⋙ E₁ ≅ E₀ ⋙ L') (b : R ⋙ E₀ ≅ E₁ ⋙ R')
    (hc : ∀ N, L'.map (b.hom.app N) ≫ adj'.counit.app (E₁.obj N) =
      a.inv.app (R.obj N) ≫ E₁.map (adj.counit.app N))
    {G : A ⥤ A} {H : B ⥤ B} {G' : A' ⥤ A'} {H' : B' ⥤ B'}
    (τG : G ⋙ E₀ ≅ E₀ ⋙ G') (τH : H ⋙ E₁ ≅ E₁ ⋙ H')
    (α : TwoSquare G L L H) (α' : TwoSquare G' L' L' H')
    (hα : ∀ M, E₁.map (α.app M) = a.hom.app (G.obj M) ≫ L'.map (τG.hom.app M) ≫
      α'.app (E₀.obj M) ≫ H'.map (a.inv.app M) ≫ τH.inv.app (L.obj M))
    (N : B) :
    E₀.map ((mateEquiv adj adj α).app N) ≫ b.hom.app (H.obj N) ≫ R'.map (τH.hom.app N) =
      τG.hom.app (R.obj N) ≫ G'.map (b.hom.app N) ≫
        (mateEquiv adj' adj' α').app (E₁.obj N) := by
  have hm (N : B) : (mateEquiv adj adj α).app N =
      adj.homEquiv (G.obj (R.obj N)) (H.obj N) (α.app (R.obj N) ≫ H.map (adj.counit.app N)) := by
    rw [Adjunction.homEquiv_unit]
    simp [mateEquiv_apply]
  have hm' (N : B') : (mateEquiv adj' adj' α').app N =
      adj'.homEquiv (G'.obj (R'.obj N)) (H'.obj N)
        (α'.app (R'.obj N) ≫ H'.map (adj'.counit.app N)) := by
    rw [Adjunction.homEquiv_unit]
    simp [mateEquiv_apply]
  have h₁ := τH.hom.naturality (adj.counit.app N)
  have h₂ := α'.naturality (b.hom.app N)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at h₁ h₂
  have h₃ := Adjunction.map_homEquiv_comp_eq_homEquiv E₀ E₁ adj adj' a b hc
    (α.app (R.obj N) ≫ H.map (adj.counit.app N))
  dsimp only [Functor.id_obj] at h₃
  rw [hm, hm', ← Category.assoc, h₃]
  dsimp only [Functor.comp_obj]
  rw [
    ← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [Functor.map_comp, hα]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, h₁, Iso.inv_hom_id_app_assoc]
  rw [← H'.map_comp, ← hc, H'.map_comp, reassoc_of% h₂]

end Mate

end CategoryTheory
