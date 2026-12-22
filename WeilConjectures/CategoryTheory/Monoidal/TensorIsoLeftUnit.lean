/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import WeilConjectures.CategoryTheory.Monoidal.TensorIso
public import WeilConjectures.PoincareDuality.Biduality.EtaleReadingHomAdjunction

/-!
# Tensor isomorphisms compatible with the left unitors and the braidings

For a functor `F : C ⥤ D` between monoidal categories, a tensor isomorphism
`τ : F (X ⊗ Y) ≅ F X ⊗ F Y` (`CategoryTheory.Functor.TensorIso`) and an isomorphism
`u : F 𝟙 ≅ 𝟙`, we say that `τ` and `u` are *compatible with the left unitors*
(`CategoryTheory.Functor.TensorIso.LeftUnitality`) if `F λ_X` is `τ` at `(𝟙, X)`, followed by
`u ▷ F X` and `λ_{F X}`. This is the left unitality axiom of a monoidal functor, without any
other coherence. Similarly, for braided categories, `τ` is *compatible with the braidings*
(`CategoryTheory.Functor.TensorIso.Braiding`) if `F β_{X, Y} ≫ τ_{Y, X} = τ_{X, Y} ≫ β_{F X, F Y}`.

## Main results

* `CategoryTheory.Functor.TensorIso.leftUnitality_of_oplaxMonoidal`: the comonoidal structure of
  an oplax monoidal functor is compatible with the left unitors.
* `CategoryTheory.Functor.TensorIso.LeftUnitality.comp`: compatibility is stable under
  composition.
* `CategoryTheory.Functor.TensorIso.LeftUnitality.inverse`: the tensor isomorphism of the
  inverse of an equivalence (`CategoryTheory.Functor.TensorIso.inverse`) is compatible with the
  left unitors when the one of the functor is.
* `CategoryTheory.Adjunction.tensorTranspose_comp_map_leftUnitor_hom`: for an adjunction
  `L ⊣ G` and a tensor isomorphism of `L` compatible with the left unitors, the transposed
  tensor maps `G 𝟙 ⊗ G A ⟶ G (𝟙 ⊗ A)` are compatible with the left unitors.
* `CategoryTheory.Functor.TensorIso.Braiding.comp`,
  `CategoryTheory.Functor.TensorIso.Braiding.inverse`
  and `CategoryTheory.Adjunction.tensorTranspose_comp_map_braiding_hom`: the same statements for
  the braidings.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor.TensorIso

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] {F : C ⥤ D}

/-- A tensor isomorphism `τ` of `F` and an isomorphism `u : F 𝟙 ≅ 𝟙` are compatible with the
left unitors: `F λ_X = τ_{𝟙, X} ≫ u ▷ F X ≫ λ_{F X}` for all `X`. -/
def LeftUnitality (τ : F.TensorIso) (u : F.obj (𝟙_ C) ≅ 𝟙_ D) : Prop :=
  ∀ X : C, F.map (λ_ X).hom = (τ.iso (𝟙_ C) X).hom ≫ u.hom ▷ F.obj X ≫ (λ_ (F.obj X)).hom

/-- The comonoidal structure of an oplax monoidal functor, when invertible, is compatible with
the left unitors. -/
lemma leftUnitality_of_oplaxMonoidal [F.OplaxMonoidal] (τ : F.TensorIso)
    (u : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (hτ : ∀ X Y : C, (τ.iso X Y).hom = OplaxMonoidal.δ F X Y)
    (hu : u.hom = OplaxMonoidal.η F) : τ.LeftUnitality u := by
  intro X
  rw [hτ, hu, ← cancel_mono (λ_ (F.obj X)).inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, OplaxMonoidal.left_unitality, ← F.map_comp_assoc,
    Iso.hom_inv_id, F.map_id, Category.id_comp]

/-- The tensor isomorphism of a strong monoidal functor is compatible with the left unitors. -/
lemma leftUnitality_monoidal [F.Monoidal] :
    (Monoidal.tensorIso F).LeftUnitality (Monoidal.εIso F).symm :=
  leftUnitality_of_oplaxMonoidal _ _ (fun _ _ ↦ rfl) rfl

/-- Compatibility with the left unitors is stable under composition. -/
lemma LeftUnitality.comp {τF : F.TensorIso} {uF : F.obj (𝟙_ C) ≅ 𝟙_ D}
    (hF : τF.LeftUnitality uF) {G : D ⥤ E} {τG : G.TensorIso} {uG : G.obj (𝟙_ D) ≅ 𝟙_ E}
    (hG : τG.LeftUnitality uG) : (τF.comp τG).LeftUnitality (G.mapIso uF ≪≫ uG) := by
  intro X
  simp only [comp_iso, Iso.trans_hom, mapIso_hom, comp_obj, comp_map, Category.assoc,
    comp_whiskerRight]
  rw [hF X, G.map_comp, G.map_comp, hG (F.obj X), τG.iso_hom_natural_left_assoc]

/-- The tensor isomorphism of the inverse of an equivalence `e` deduced from a tensor
isomorphism `τ` of `e.functor` (`CategoryTheory.Functor.TensorIso.inverse`) is compatible with
the left unitors, for the unit isomorphism `e⁻¹ 𝟙 ≅ e⁻¹ e 𝟙 ≅ 𝟙`, as soon as `τ` and `u` are. -/
lemma LeftUnitality.inverse (e : C ≌ D) {τ : e.functor.TensorIso}
    {u : e.functor.obj (𝟙_ C) ≅ 𝟙_ D} (h : τ.LeftUnitality u) :
    (TensorIso.inverse e τ).LeftUnitality
      (e.inverse.mapIso u.symm ≪≫ (e.unitIso.app (𝟙_ C)).symm) := by
  intro A
  let q : e.inverse.obj (𝟙_ D) ⟶ 𝟙_ C := e.inverse.map u.inv ≫ e.unitIso.inv.app (𝟙_ C)
  have hq : e.functor.map q = e.counitIso.hom.app (𝟙_ D) ≫ u.inv := by
    simp only [q, Functor.map_comp, ← Equivalence.counit_app_functor]
    exact e.counit.naturality u.inv
  have key : (e.counitIso.inv.app (𝟙_ D) ⊗ₘ e.counitIso.inv.app A) ≫
      (τ.iso (e.inverse.obj (𝟙_ D)) (e.inverse.obj A)).inv ≫
        e.functor.map (q ▷ e.inverse.obj A ≫ (λ_ (e.inverse.obj A)).hom) ≫
          e.counitIso.hom.app A = (λ_ A).hom := by
    rw [e.functor.map_comp, h (e.inverse.obj A)]
    simp only [Category.assoc]
    rw [τ.iso_hom_natural_left_assoc, Iso.inv_hom_id_assoc, hq]
    simp only [comp_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc u.inv,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, tensorHom_def]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
    simp
  conv_lhs => rw [← key]
  simp only [ofCompIso_iso_hom, ofIso_iso_hom, TensorIso.inverse, Functor.map_comp,
    Category.assoc, Equivalence.inv_fun_map]
  have hid : ((id C).iso (e.inverse.obj (𝟙_ D)) (e.inverse.obj A)).hom = 𝟙 _ := rfl
  refine congrArg (_ ≫ _ ≫ _ ≫ ·) ?_
  rw [hid, Category.id_comp, tensorHom_comp_tensorHom_assoc]
  simp [q]

section Braided

variable [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- A tensor isomorphism `τ` of `F` is compatible with the braidings:
`F β_{X, Y} ≫ τ_{Y, X} = τ_{X, Y} ≫ β_{F X, F Y}` for all `X` and `Y`. -/
def Braiding (τ : F.TensorIso) : Prop :=
  ∀ X Y : C, F.map (β_ X Y).hom ≫ (τ.iso Y X).hom = (τ.iso X Y).hom ≫ (β_ (F.obj X) (F.obj Y)).hom

/-- Compatibility with the braidings is stable under composition. -/
lemma Braiding.comp {τF : F.TensorIso} (hF : τF.Braiding) {G : D ⥤ E} {τG : G.TensorIso}
    (hG : τG.Braiding) : (τF.comp τG).Braiding := by
  intro X Y
  simp only [comp_iso, Iso.trans_hom, mapIso_hom, comp_obj, comp_map]
  rw [← G.map_comp_assoc, hF X Y, G.map_comp_assoc, hG]
  simp only [Category.assoc]

/-- The tensor isomorphism of the inverse of an equivalence `e` deduced from a tensor
isomorphism `τ` of `e.functor` is compatible with the braidings when `τ` is. -/
lemma Braiding.inverse (e : C ≌ D) {τ : e.functor.TensorIso} (h : τ.Braiding) :
    (TensorIso.inverse e τ).Braiding := by
  intro A B
  have h' : (β_ (e.functor.obj (e.inverse.obj A)) (e.functor.obj (e.inverse.obj B))).hom ≫
      (τ.iso (e.inverse.obj B) (e.inverse.obj A)).inv =
      (τ.iso (e.inverse.obj A) (e.inverse.obj B)).inv ≫
        e.functor.map (β_ (e.inverse.obj A) (e.inverse.obj B)).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have hid : ∀ X Y : C, ((id C).iso X Y).hom = 𝟙 _ := fun _ _ ↦ rfl
  simp only [TensorIso.inverse, ofCompIso_iso_hom, ofIso_iso_hom, hid, Category.id_comp,
    Category.assoc]
  rw [← e.inverse.map_comp_assoc, ← BraidedCategory.braiding_naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [h',
    e.inverse.map_comp_assoc, e.inverse.map_comp_assoc, Equivalence.inv_fun_map]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Functor.id_obj, Functor.comp_obj]
  rw [← BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
  rw [e.inverse.map_comp, Category.assoc]

end Braided
end CategoryTheory.Functor.TensorIso

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) {δ : L.TensorIso} {u : L.obj (𝟙_ C) ≅ 𝟙_ D}

/-- **The transposed tensor maps of a right adjoint are compatible with the left unitors.** For
an adjunction `L ⊣ G`, a tensor isomorphism `δ` of `L` compatible with the left unitors for
`u : L 𝟙 ≅ 𝟙`, and `w : G 𝟙 ≅ 𝟙` whose transpose `L 𝟙 ⟶ L G 𝟙 ⟶ 𝟙` is `u`, the map
`G 𝟙 ⊗ G A ⟶ G (𝟙 ⊗ A) ⟶ G A` is `w ▷ G A ≫ λ_{G A}`. -/
lemma tensorTranspose_comp_map_leftUnitor_hom (hδ : δ.LeftUnitality u)
    (w : G.obj (𝟙_ D) ≅ 𝟙_ C) (hw : L.map w.inv ≫ adj.counit.app (𝟙_ D) = u.hom) (A : D) :
    adj.tensorTranspose δ (𝟙_ D) A ≫ G.map (λ_ A).hom =
      w.hom ▷ G.obj A ≫ (λ_ (G.obj A)).hom := by
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_right_symm, homEquiv_symm_tensorTranspose,
    adj.homEquiv_naturality_left_symm, adj.homEquiv_counit, hδ (G.obj A)]
  simp only [Category.assoc]
  rw [Functor.TensorIso.iso_hom_natural_left_assoc, ← hw]
  simp only [Category.assoc, Functor.id_obj, ← comp_whiskerRight_assoc,
    ← L.map_comp_assoc, Iso.hom_inv_id, L.map_id, Category.id_comp, tensorHom_def,
    leftUnitor_naturality]
/-- **The transposed tensor maps of a right adjoint are compatible with the braidings**, when
the tensor isomorphism of the left adjoint is. -/
lemma tensorTranspose_comp_map_braiding_hom [BraidedCategory C] [BraidedCategory D]
    (hδ : δ.Braiding) (A B : D) :
    adj.tensorTranspose δ A B ≫ G.map (β_ A B).hom =
      (β_ (G.obj A) (G.obj B)).hom ≫ adj.tensorTranspose δ B A := by
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_right_symm, homEquiv_symm_tensorTranspose,
    adj.homEquiv_naturality_left_symm, homEquiv_symm_tensorTranspose, Category.assoc]
  dsimp only [Functor.id_obj]
  rw [BraidedCategory.braiding_naturality, reassoc_of% hδ]

end CategoryTheory.Adjunction
