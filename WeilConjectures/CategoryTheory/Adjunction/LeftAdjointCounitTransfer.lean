/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Counits on full subcategories read through a left adjoint of evaluation

Let `ε : G ⋙ F ⟶ 𝟭` be a natural transformation on a full subcategory `P` of a category `T_S`,
for functors `G : T_S ⥤ T_P` and `F : T_P ⥤ T_S`, and let `ev : T_S ⥤ D_S`, `ev' : T_P ⥤ D_P`
be "evaluations" under which `F` and `G` become functors `F_d : D_P ⥤ D_S` and `G_d : D_S ⥤ D_P`.
Let `F_d ⊣ G_d` be an adjunction between full subcategories `Q_P` and `Q_S` preserved by `F_d`
and `G_d`. If `ev` has a left adjoint `L` with invertible unit sending `Q_S` into `P`, and the
evaluation of `ε` at every `L M`, `M ∈ Q_S`, is a representing pair for `Hom(F_d(-), M)`, then
the evaluation of `ε` at every `K ∈ P` with `ev K ∈ Q_S` is the counit of the adjunction
`F_d ⊣ G_d`, up to an automorphism of `G_d` which does not depend on `K`.

## Main statements

* `CategoryTheory.ObjectProperty.exists_iso_counit_eq_of_bijective_leftAdjoint`.

## Implementation details

The level counit at `M ∈ Q_S` is the evaluation of `ε` at `L M`, transported to `M` along the
unit of `L ⊣ ev`. It is natural in `M` because `ε`, the unit and the comparisons are, so
`CategoryTheory.Adjunction.exists_iso_counit_eq_of_bijective` writes it as the counit of
`F_d ⊣ G_d` up to an automorphism `θ` of `G_d`. At a general `K`, naturality of `ε` along the
counit `L (ev K) ⟶ K` of `L ⊣ ev`, whose evaluation is invertible, compares the evaluation of
`ε_K` with the level counit at `ev K`.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.ObjectProperty

variable {TS : Type u₁} [Category.{v₁} TS] {TP : Type u₂} [Category.{v₂} TP]
  {DS : Type u₃} [Category.{v₃} DS] {DP : Type u₄} [Category.{v₄} DP]

/-- Let `ε : G ⋙ F ⟶ 𝟭` on a full subcategory `P`, with comparisons `a : F ⋙ ev ≅ ev' ⋙ F_d`
and `b : G ⋙ ev' ≅ ev ⋙ G_d`, and an adjunction between the restrictions of `F_d` and `G_d` to
full subcategories `Q_P` and `Q_S`. If `ev` has a left adjoint `L` with invertible unit sending
`Q_S` into `P`, and the evaluation of `ε` at `L M` is a representing pair for `Hom(F_d(-), ev(L M))`
on `Q_P` for every `M ∈ Q_S`, then there is an automorphism `θ` of the restriction of `G_d` such
that the evaluation of `ε_K` is the counit at `ev K` precomposed with `F_d θ`, for every `K ∈ P`
with `ev K ∈ Q_S`. -/
theorem exists_iso_counit_eq_of_bijective_leftAdjoint
    {P : ObjectProperty TS} {F : TP ⥤ TS} {G : TS ⥤ TP} (ε : P.ι ⋙ G ⋙ F ⟶ P.ι)
    {ev : TS ⥤ DS} {evP : TP ⥤ DP} {Fd : DP ⥤ DS} {Gd : DS ⥤ DP}
    (a : F ⋙ ev ≅ evP ⋙ Fd) (b : G ⋙ evP ≅ ev ⋙ Gd)
    {QS : ObjectProperty DS} {QP : ObjectProperty DP}
    (hF : ∀ X : QP.FullSubcategory, QS (Fd.obj X.obj))
    (hG : ∀ X : QS.FullSubcategory, QP (Gd.obj X.obj))
    (adj : QS.lift (QP.ι ⋙ Fd) hF ⊣ QP.lift (QS.ι ⋙ Gd) hG)
    {L : DS ⥤ TS} (adjL : L ⊣ ev) [IsIso adjL.unit] (hL : ∀ M, QS M → P (L.obj M))
    (h : ∀ (M : DS) (hM : QS M) (N : DP), QP N →
      Function.Bijective fun β : N ⟶ evP.obj (G.obj (L.obj M)) ↦
        Fd.map β ≫ a.inv.app (G.obj (L.obj M)) ≫ ev.map (ε.app ⟨L.obj M, hL M hM⟩)) :
    ∃ θ : QP.lift (QS.ι ⋙ Gd) hG ≅ QP.lift (QS.ι ⋙ Gd) hG,
      ∀ (K : TS) (hK : P K) (hKn : QS (ev.obj K)),
        ev.map (ε.app ⟨K, hK⟩) = a.hom.app (G.obj K) ≫ Fd.map (b.hom.app K) ≫
          ((QS.lift (QP.ι ⋙ Fd) hF).map (θ.hom.app ⟨_, hKn⟩)).hom ≫
            (adj.counit.app ⟨_, hKn⟩).hom := by
  let e (M : DS) (hM : QS M) : Fd.obj (Gd.obj M) ⟶ M :=
    Fd.map (Gd.map (adjL.unit.app M)) ≫ Fd.map (b.inv.app (L.obj M)) ≫
      a.inv.app (G.obj (L.obj M)) ≫ ev.map (ε.app ⟨L.obj M, hL M hM⟩) ≫
        inv (adjL.unit.app M)
  have he {M M' : DS} (hM : QS M) (hM' : QS M') (f : M ⟶ M') :
      Fd.map (Gd.map f) ≫ e M' hM' = e M hM ≫ f := by
    have h₁ := adjL.unit.naturality f
    have h₂ := b.inv.naturality (L.map f)
    have h₃ := a.inv.naturality (G.map (L.map f))
    have h₄ := ε.naturality (ObjectProperty.homMk (L.map f) :
      (⟨L.obj M, hL M hM⟩ : P.FullSubcategory) ⟶ ⟨L.obj M', hL M' hM'⟩)
    dsimp at h₁ h₂ h₃ h₄
    have h₅ : ev.map (L.map f) ≫ inv (adjL.unit.app M') = inv (adjL.unit.app M) ≫ f := by
      rw [IsIso.eq_inv_comp, ← reassoc_of% h₁, IsIso.hom_inv_id, Category.comp_id]
    have h₁' : Fd.map (Gd.map f) ≫ Fd.map (Gd.map (adjL.unit.app M')) =
        Fd.map (Gd.map (adjL.unit.app M)) ≫ Fd.map (Gd.map (ev.map (L.map f))) := by
      simp only [← Functor.map_comp, h₁]
    have h₂' : Fd.map (Gd.map (ev.map (L.map f))) ≫ Fd.map (b.inv.app (L.obj M')) =
        Fd.map (b.inv.app (L.obj M)) ≫ Fd.map (evP.map (G.map (L.map f))) := by
      simp only [← Functor.map_comp, h₂]
    have h₄' : ev.map (F.map (G.map (L.map f))) ≫ ev.map (ε.app ⟨L.obj M', hL M' hM'⟩) =
        ev.map (ε.app ⟨L.obj M, hL M hM⟩) ≫ ev.map (L.map f) := by
      simp only [← Functor.map_comp, h₄]
    simp only [e, Category.assoc]
    rw [reassoc_of% h₁', reassoc_of% h₂', reassoc_of% h₃, reassoc_of% h₄', h₅]
  let Fn := QS.lift (QP.ι ⋙ Fd) hF
  let Gn := QP.lift (QS.ι ⋙ Gd) hG
  let ε' : Gn ⋙ Fn ⟶ 𝟭 _ :=
    { app M := ObjectProperty.homMk (e M.obj M.property)
      naturality {M M'} f := by
        ext
        exact he M.property M'.property f.hom }
  have hb (N : QP.FullSubcategory) (M : QS.FullSubcategory) :
      Function.Bijective fun β : N ⟶ Gn.obj M ↦ Fn.map β ≫ ε'.app M := by
    have key : (fun β : N ⟶ Gn.obj M ↦ Fn.map β ≫ ε'.app M) =
        (fun γ ↦ ObjectProperty.homMk (γ ≫ inv (adjL.unit.app M.obj))) ∘
          (fun δ : N.obj ⟶ evP.obj (G.obj (L.obj M.obj)) ↦ Fd.map δ ≫
            a.inv.app (G.obj (L.obj M.obj)) ≫ ev.map (ε.app ⟨L.obj M.obj, hL _ M.property⟩)) ∘
          (fun β ↦ β.hom ≫ Gd.map (adjL.unit.app M.obj) ≫ b.inv.app (L.obj M.obj)) := by
      funext β
      ext
      simp [ε', e, Fn, Gn]
    rw [key]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp (h _ M.property _ N.property) ?_)
    · refine ⟨fun γ γ' hγ ↦ ?_, fun g ↦ ⟨g.hom ≫ adjL.unit.app M.obj, by ext; simp⟩⟩
      have := congrArg InducedCategory.Hom.hom hγ
      exact (cancel_mono (inv (adjL.unit.app M.obj))).1 this
    · refine ⟨fun β β' hβ ↦ ?_, fun δ ↦ ⟨ObjectProperty.homMk (δ ≫ inv (b.inv.app (L.obj M.obj)) ≫
        inv (Gd.map (adjL.unit.app M.obj))), by simp⟩⟩
      ext
      simp only at hβ
      simpa using (cancel_mono (Gd.map (adjL.unit.app M.obj) ≫ b.inv.app (L.obj M.obj))).1 hβ
  obtain ⟨θ, hθ⟩ := adj.exists_iso_counit_eq_of_bijective ε' hb
  refine ⟨θ, fun K hK hKn ↦ ?_⟩
  have h₆ : Fd.map (θ.hom.app ⟨_, hKn⟩).hom ≫ (adj.counit.app ⟨_, hKn⟩).hom =
      e (ev.obj K) hKn := by
    simpa [ε'] using congrArg InducedCategory.Hom.hom (hθ ⟨_, hKn⟩).symm
  change ev.map _ = _ ≫ _ ≫ Fd.map (θ.hom.app ⟨_, hKn⟩).hom ≫ _
  have ht := adjL.right_triangle_components K
  have hc : ev.map (adjL.counit.app K) = inv (adjL.unit.app (ev.obj K)) :=
    (IsIso.eq_inv_of_hom_inv_id ht).symm ▸ rfl
  have hn := ε.naturality (ObjectProperty.homMk (adjL.counit.app K) :
    (⟨L.obj (ev.obj K), hL _ hKn⟩ : P.FullSubcategory) ⟶ ⟨K, hK⟩)
  have ha := a.inv.naturality (G.map (adjL.counit.app K))
  have hb' := b.inv.naturality (adjL.counit.app K)
  dsimp at hn ha hb'
  have hn' : ev.map (ε.app ⟨L.obj (ev.obj K), hL _ hKn⟩) ≫ ev.map (adjL.counit.app K) =
      ev.map (F.map (G.map (adjL.counit.app K))) ≫ ev.map (ε.app ⟨K, hK⟩) := by
    simp only [← Functor.map_comp, hn]
  have hb'' : Fd.map (b.inv.app (L.obj (ev.obj K))) ≫
      Fd.map (evP.map (G.map (adjL.counit.app K))) =
      Fd.map (Gd.map (ev.map (adjL.counit.app K))) ≫ Fd.map (b.inv.app K) := by
    simp only [← Functor.map_comp, hb']
  have hu : Fd.map (Gd.map (adjL.unit.app (ev.obj K))) ≫
      Fd.map (Gd.map (ev.map (adjL.counit.app K))) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Gd.map_comp, ht]
    exact (congrArg Fd.map (Gd.map_id _)).trans (Fd.map_id _)
  rw [h₆]
  simp only [e, ← hc]
  rw [hn', ← reassoc_of% ha, reassoc_of% hb'', reassoc_of% hu]
  simp

end CategoryTheory.ObjectProperty
