/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Level transformations read through a left adjoint of evaluation

Let `ev : T ⥤ C` and `ev' : T' ⥤ C'` be "evaluations", and let `κ : S₁ ⟶ S₂` be a natural
transformation of functors `T ⥤ T'` which, along `ev` and `ev'`, become functors
`s₁, s₂ : C ⥤ C'`. If `ev` has a left adjoint with invertible unit, then `κ` induces a natural
transformation `κ₀ : s₁ ⟶ s₂` whose components at every `ev N` are the evaluations of `κ_N`.

Dually to `CategoryTheory.ObjectProperty.exists_iso_counit_eq_of_bijective_leftAdjoint`, a
natural transformation `u : 𝟭 ⟶ H` which, after an isomorphism `F_d ⋙ G_d ≅ H` on a full
subcategory, consists of universal arrows for `F_d`, is the unit of a given adjunction
`F_d ⊣ G_d` between full subcategories, up to an automorphism of `F_d`.

## Main statements

* `CategoryTheory.Adjunction.exists_natTrans_comp_app_eq_of_isIso_unit`.
* `CategoryTheory.ObjectProperty.exists_iso_unit_eq_of_bijective`.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

namespace Adjunction

variable {T : Type u₁} [Category.{v₁} T] {T' : Type u₂} [Category.{v₂} T']
  {C : Type u₃} [Category.{v₃} C] {C' : Type u₄} [Category.{v₄} C']

/-- Let `κ : S₁ ⟶ S₂` be a natural transformation of functors `T ⥤ T'`, with comparisons
`a : S₁ ⋙ ev' ≅ ev ⋙ s₁` and `b : S₂ ⋙ ev' ≅ ev ⋙ s₂`. If `ev` has a left adjoint `L` with
invertible unit, there is a natural transformation `κ₀ : s₁ ⟶ s₂` such that
`ev' κ_N ≫ b_N = a_N ≫ κ₀_{ev N}` for every `N`. -/
theorem exists_natTrans_comp_app_eq_of_isIso_unit {S₁ S₂ : T ⥤ T'} (κ : S₁ ⟶ S₂)
    {ev : T ⥤ C} {ev' : T' ⥤ C'} {s₁ s₂ : C ⥤ C'} (a : S₁ ⋙ ev' ≅ ev ⋙ s₁)
    (b : S₂ ⋙ ev' ≅ ev ⋙ s₂) {L : C ⥤ T} (adj : L ⊣ ev) [IsIso adj.unit] :
    ∃ κ₀ : s₁ ⟶ s₂, ∀ N : T,
      ev'.map (κ.app N) ≫ b.hom.app N = a.hom.app N ≫ κ₀.app (ev.obj N) := by
  let e := asIso adj.unit
  let κ₀ : s₁ ⟶ s₂ :=
    (Functor.leftUnitor s₁).inv ≫ (Functor.isoWhiskerRight e s₁).hom ≫
      (Functor.associator L ev s₁).hom ≫ Functor.whiskerLeft L a.inv ≫
      Functor.whiskerLeft L (Functor.whiskerRight κ ev') ≫ Functor.whiskerLeft L b.hom ≫
      (Functor.associator L ev s₂).inv ≫ (Functor.isoWhiskerRight e s₂).inv ≫
      (Functor.leftUnitor s₂).hom
  refine ⟨κ₀, fun N ↦ ?_⟩
  have ht := adj.right_triangle_components N
  have hinv : inv (adj.unit.app (ev.obj N)) = ev.map (adj.counit.app N) :=
    IsIso.inv_eq_of_hom_inv_id ht
  have na := a.hom.naturality (adj.counit.app N)
  have nb := b.hom.naturality (adj.counit.app N)
  have nκ := κ.naturality (adj.counit.app N)
  dsimp at na nb
  have nκ' : ev'.map (κ.app (L.obj (ev.obj N))) ≫ ev'.map (S₂.map (adj.counit.app N)) =
      ev'.map (S₁.map (adj.counit.app N)) ≫ ev'.map (κ.app N) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg ev'.map nκ.symm
  have na' : ev'.map (S₁.map (adj.counit.app N)) =
      a.hom.app (L.obj (ev.obj N)) ≫ s₁.map (ev.map (adj.counit.app N)) ≫ a.inv.app N := by
    simp [← reassoc_of% na]
  have hs : s₁.map (adj.unit.app (ev.obj N)) ≫ s₁.map (ev.map (adj.counit.app N)) = 𝟙 _ := by
    rw [← s₁.map_comp, ht]
    exact s₁.map_id _
  have hκ₀ : κ₀.app (ev.obj N) = s₁.map (adj.unit.app (ev.obj N)) ≫
      a.inv.app (L.obj (ev.obj N)) ≫ ev'.map (κ.app (L.obj (ev.obj N))) ≫
      b.hom.app (L.obj (ev.obj N)) ≫ s₂.map (ev.map (adj.counit.app N)) := by
    simp [κ₀, e, ← hinv]
  rw [hκ₀, ← nb, reassoc_of% nκ', na']
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% hs, Iso.hom_inv_id_app_assoc]

/-- The natural transformation `κ₀` of `exists_natTrans_comp_app_eq_of_isIso_unit` is unique: if
`ev` has a left adjoint with invertible unit, then `κ₀` is determined by its components at the
objects `ev N`. -/
theorem natTrans_ext_of_isIso_unit {S₁ S₂ : T ⥤ T'} (κ : S₁ ⟶ S₂)
    {ev : T ⥤ C} {ev' : T' ⥤ C'} {s₁ s₂ : C ⥤ C'} (a : S₁ ⋙ ev' ≅ ev ⋙ s₁)
    (b : S₂ ⋙ ev' ≅ ev ⋙ s₂) {L : C ⥤ T} (adj : L ⊣ ev) [IsIso adj.unit] {κ₀ κ₀' : s₁ ⟶ s₂}
    (h : ∀ N : T, ev'.map (κ.app N) ≫ b.hom.app N = a.hom.app N ≫ κ₀.app (ev.obj N))
    (h' : ∀ N : T, ev'.map (κ.app N) ≫ b.hom.app N = a.hom.app N ≫ κ₀'.app (ev.obj N)) :
    κ₀ = κ₀' := by
  ext M
  have e : ∀ N : T, κ₀.app (ev.obj N) = κ₀'.app (ev.obj N) := fun N ↦ by
    rw [← cancel_epi (a.hom.app N), ← h, ← h']
  have hM := κ₀.naturality (adj.unit.app M)
  have hM' := κ₀'.naturality (adj.unit.app M)
  dsimp only [Functor.id_obj, Functor.comp_obj] at hM hM'
  rw [e, hM'] at hM
  exact ((cancel_mono (s₂.map (adj.unit.app M))).1 hM).symm

end Adjunction

namespace ObjectProperty

variable {DP : Type u₁} [Category.{v₁} DP] {DS : Type u₂} [Category.{v₂} DS]

/-- Let `F_d ⊣ G_d` be an adjunction between the restrictions of `F_d : DP ⥤ DS` and
`G_d : DS ⥤ DP` to full subcategories `Q_P` and `Q_S`, let `u : 𝟭 ⟶ H` be a natural
transformation and `ρ : F_d ⋙ G_d ⟶ H` be invertible on `Q_P`. If `β ↦ u_K ≫ ρ_K⁻¹ ≫ G_d β`
is a bijection from `F_d K ⟶ N` to `K ⟶ G_d N` for all `K ∈ Q_P` and `N ∈ Q_S`, then there is an
automorphism `α` of the restriction of `F_d` such that `u_K` is the unit at `K` followed by
`G_d α_K` and `ρ_K`, for every `K ∈ Q_P`. -/
theorem exists_iso_unit_eq_of_bijective {Fd : DP ⥤ DS} {Gd : DS ⥤ DP}
    {QS : ObjectProperty DS} {QP : ObjectProperty DP}
    (hF : ∀ X : QP.FullSubcategory, QS (Fd.obj X.obj))
    (hG : ∀ X : QS.FullSubcategory, QP (Gd.obj X.obj))
    (adj : QS.lift (QP.ι ⋙ Fd) hF ⊣ QP.lift (QS.ι ⋙ Gd) hG)
    {H : DP ⥤ DP} (u : 𝟭 DP ⟶ H) (ρ : Fd ⋙ Gd ⟶ H) (hρ : ∀ K, QP K → IsIso (ρ.app K))
    (h : ∀ (K : DP) (hK : QP K) (N : DS), QS N →
      Function.Bijective fun β : Fd.obj K ⟶ N ↦
        u.app K ≫ @inv _ _ _ _ (ρ.app K) (hρ K hK) ≫ Gd.map β) :
    ∃ α : QS.lift (QP.ι ⋙ Fd) hF ≅ QS.lift (QP.ι ⋙ Fd) hF,
      ∀ (K : DP) (hK : QP K),
        u.app K = (adj.unit.app ⟨K, hK⟩).hom ≫
          ((QP.lift (QS.ι ⋙ Gd) hG).map (α.hom.app ⟨K, hK⟩)).hom ≫ ρ.app K := by
  let Fn := QS.lift (QP.ι ⋙ Fd) hF
  let Gn := QP.lift (QS.ι ⋙ Gd) hG
  let r (K : QP.FullSubcategory) : H.obj K.obj ⟶ Gd.obj (Fd.obj K.obj) :=
    @inv _ _ _ _ (ρ.app K.obj) (hρ K.obj K.property)
  have hr (K : QP.FullSubcategory) : ρ.app K.obj ≫ r K = 𝟙 _ :=
    @IsIso.hom_inv_id _ _ _ _ _ (hρ K.obj K.property)
  have hr' (K : QP.FullSubcategory) : r K ≫ ρ.app K.obj = 𝟙 _ :=
    @IsIso.inv_hom_id _ _ _ _ _ (hρ K.obj K.property)
  let θ : 𝟭 _ ⟶ Fn ⋙ Gn :=
    { app K := ObjectProperty.homMk (u.app K.obj ≫ r K)
      naturality {K K'} f := by
        ext
        have hu := u.naturality f.hom
        have hρn := ρ.naturality f.hom
        dsimp at hu hρn
        have := hρ K.obj K.property
        change f.hom ≫ (u.app K'.obj ≫ r K') = (u.app K.obj ≫ r K) ≫ Gd.map (Fd.map f.hom)
        have : r K ≫ Gd.map (Fd.map f.hom) = H.map f.hom ≫ r K' := by
          rw [← cancel_epi (ρ.app K.obj), ← reassoc_of% hρn, reassoc_of% (hr K), hr K']
          exact (Category.comp_id _).symm
        rw [Category.assoc, this, reassoc_of% hu] }
  have hb (K : QP.FullSubcategory) (N : QS.FullSubcategory) :
      Function.Bijective fun β : Fn.obj K ⟶ N ↦ θ.app K ≫ Gn.map β := by
    have key : (fun β : Fn.obj K ⟶ N ↦ θ.app K ≫ Gn.map β) =
        (fun g ↦ ObjectProperty.homMk g) ∘
          (fun β : Fd.obj K.obj ⟶ N.obj ↦ u.app K.obj ≫ r K ≫ Gd.map β) ∘
          (fun β ↦ β.hom) := by
      funext β
      ext
      simp [θ, Gn]
    rw [key]
    refine Function.Bijective.comp ?_
      (Function.Bijective.comp (h _ K.property _ N.property) ?_)
    · exact ⟨fun g g' hg ↦ congrArg InducedCategory.Hom.hom hg,
        fun g ↦ ⟨g.hom, rfl⟩⟩
    · exact ⟨fun β β' hβ ↦ by ext; exact hβ, fun g ↦ ⟨ObjectProperty.homMk g, rfl⟩⟩
  obtain ⟨α, hα⟩ := adj.exists_iso_unit_eq_of_bijective θ hb
  refine ⟨α, fun K hK ↦ ?_⟩
  have h₁ := congrArg InducedCategory.Hom.hom (hα ⟨K, hK⟩)
  change u.app K ≫ r ⟨K, hK⟩ = (adj.unit.app ⟨K, hK⟩).hom ≫
      ((QP.lift (QS.ι ⋙ Gd) hG).map (α.hom.app ⟨K, hK⟩)).hom at h₁
  rw [← reassoc_of% h₁, hr' ⟨K, hK⟩, Category.comp_id]

end ObjectProperty

namespace Adjunction

variable {A₁ : Type u₁} [Category.{v₁} A₁] {A₂ : Type u₂} [Category.{v₂} A₂]
  {B₁ : Type u₃} [Category.{v₃} B₁] {B₂ : Type u₄} [Category.{v₄} B₂]

/-- Universal arrows along comparison functors. Let `F ⊣ G` be an adjunction, let
`C₁ : A₁ ⥤ B₁` and `C₂ : A₂ ⥤ B₂` be functors and `G' : B₂ ⥤ B₁` a functor with
`ψ : C₂ ⋙ G' ≅ G ⋙ C₁`. Let `Q` and `Q'` be classes of objects of `A₂` and `B₂` such that every
object of `Q'` is isomorphic to `C₂ N` for some `N` in `Q`, and such that `C₁` is bijective on
maps `M ⟶ G N` and `C₂` on maps `F M ⟶ N` for `N` in `Q`. Then for isomorphisms `ω : K ≅ C₁ M`
and `χ : C₂ (F M) ≅ X`, a map `u₁ ≫ u₂ : K ⟶ G' X` equal to `ω ≫ C₁ η_M ≫ ψ⁻¹ ≫ G' χ`, with
`η_M` the unit written as the transpose of `𝟙 (F M)`, is a universal arrow from `K` to `G'` at
every object of `Q'`. -/
theorem bijective_comp_map_of_comparison {F : A₁ ⥤ A₂} {G : A₂ ⥤ A₁} (adj : F ⊣ G)
    {C₁ : A₁ ⥤ B₁} {C₂ : A₂ ⥤ B₂} {G' : B₂ ⥤ B₁} (ψ : C₂ ⋙ G' ≅ G ⋙ C₁)
    {Q : ObjectProperty A₂} {Q' : ObjectProperty B₂} {M : A₁} {K : B₁} {X : B₂}
    (ω : K ≅ C₁.obj M) (χ : C₂.obj (F.obj M) ≅ X)
    (h₁ : ∀ N, Q N → Function.Bijective (C₁.map : (M ⟶ G.obj N) → _))
    (h₂ : ∀ N, Q N → Function.Bijective (C₂.map : (F.obj M ⟶ N) → _))
    (hQ : ∀ N', Q' N' → ∃ N, Q N ∧ Nonempty (C₂.obj N ≅ N')) {Y : B₁} {u₁ : K ⟶ Y}
    {u₂ : Y ⟶ G'.obj X}
    (hu : u₁ ≫ u₂ = ω.hom ≫ C₁.map (adj.homEquiv M _ (𝟙 (F.obj M))) ≫ ψ.inv.app (F.obj M) ≫
      G'.map χ.hom)
    (N' : B₂) (hN' : Q' N') :
    Function.Bijective fun β : X ⟶ N' ↦ u₁ ≫ u₂ ≫ G'.map β := by
  have e₀ : (fun β : X ⟶ N' ↦ u₁ ≫ u₂ ≫ G'.map β) = fun β ↦ (u₁ ≫ u₂) ≫ G'.map β := by
    funext β
    rw [Category.assoc]
  rw [e₀]
  generalize u₁ ≫ u₂ = u at hu ⊢
  rw [homEquiv_id] at hu
  obtain ⟨N, hN, ⟨e⟩⟩ := hQ N' hN'
  let R : (F.obj M ⟶ N) → (X ⟶ N') := fun x ↦ χ.inv ≫ C₂.map x ≫ e.hom
  have hR : Function.Bijective R := by
    let r : (C₂.obj (F.obj M) ⟶ C₂.obj N) ≃ (X ⟶ N') :=
      { toFun z := χ.inv ≫ z ≫ e.hom
        invFun w := χ.hom ≫ w ≫ e.inv
        left_inv z := by simp
        right_inv w := by simp }
    exact r.bijective.comp (h₂ N hN)
  let s : (K ⟶ G'.obj (C₂.obj N)) ≃ (K ⟶ G'.obj N') :=
    { toFun z := z ≫ G'.map e.hom
      invFun w := w ≫ G'.map e.inv
      left_inv z := by simp [← G'.map_comp]
      right_inv w := by simp [← G'.map_comp] }
  let t : (C₁.obj M ⟶ C₁.obj (G.obj N)) ≃ (K ⟶ G'.obj (C₂.obj N)) :=
    { toFun z := ω.hom ≫ z ≫ ψ.inv.app N
      invFun w := ω.inv ≫ w ≫ ψ.hom.app N
      left_inv z := by simp
      right_inv w := by simp }
  have hP : Function.Bijective ((fun β : X ⟶ N' ↦ u ≫ G'.map β) ∘ R) := by
    have key : (fun β : X ⟶ N' ↦ u ≫ G'.map β) ∘ R =
        s ∘ t ∘ C₁.map ∘ adj.homEquiv M N := by
      funext x
      have hn := ψ.inv.naturality x
      dsimp at hn
      simp only [Function.comp_apply, R, s, t, Equiv.coe_fn_mk, hu, homEquiv_unit,
        Functor.map_comp, Category.assoc]
      rw [reassoc_of% hn, ← G'.map_comp_assoc, Iso.hom_inv_id, G'.map_id, Category.id_comp]
    rw [key]
    exact s.bijective.comp (t.bijective.comp ((h₁ N hN).comp (adj.homEquiv M N).bijective))
  exact (Function.Bijective.of_comp_iff _ hR).1 hP

end Adjunction

end CategoryTheory
