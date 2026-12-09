/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Abstract lemmas for the adjoint of the exceptional Künneth isomorphism in the first factor

Formal statements used to compute the adjoint of the exceptional Künneth isomorphism of a proper
pushforward `Rf_* M`:

* `CategoryTheory.Adjunction.map_comp_squareIso_eq_homEquiv`: the transpose along `Lf ⊣ Rf` of a
  map through a composition law, when the base change map is the mate of the composition law;
* `CategoryTheory.Functor.map_braiding_comp_projection_baseChange`: the base change of a composite
  "symmetry, inverse projection formula, trace, unitor";
* `CategoryTheory.Functor.map_inv_comp_of_map_hom_comp`: inverting a compatibility of a functor
  with isomorphisms;
* `CategoryTheory.Functor.baseChange_inv_comp_map_trace`: the base change of a trace through a
  base change isomorphism, by horizontal pasting.
-/

@[expose] public section

namespace CategoryTheory

open Category

/-- The transpose along `Lf ⊣ Rf` of a map through a composition law `U' ⋙ Fp ≅ Fs ⋙ Rf'`, when
the base change `BC : Lf Fp ⟶ Fs Lu` is the mate of the composition law (`hBC`). -/
lemma Adjunction.map_comp_squareIso_eq_homEquiv {CP CX CT CR : Type*}
    [Category CP] [Category CX] [Category CT] [Category CR]
    (Fp : CP ⥤ CX) (Fs : CR ⥤ CT) (U U' : CR ⥤ CP) (Lu : CP ⥤ CR) (Lf : CX ⥤ CT)
    (Rf Rf' : CT ⥤ CX) (adju : Lu ⊣ U) (adjf : Lf ⊣ Rf) (σu : U' ≅ U) (σf : Rf' ≅ Rf)
    (Sq : U' ⋙ Fp ≅ Fs ⋙ Rf') (BC : ∀ Y, Lf.obj (Fp.obj Y) ⟶ Fs.obj (Lu.obj Y))
    (hBC : ∀ Y, adjf.unit.app (Fp.obj Y) ≫ Rf.map (BC Y) =
      Fp.map (adju.unit.app Y) ≫ Fp.map (σu.inv.app _) ≫ Sq.hom.app _ ≫ σf.hom.app _)
    {Y : CP} {Z : CR} (π : Y ⟶ U.obj Z) {K' : CT} (t : Fs.obj Z ⟶ K') :
    Fp.map (π ≫ σu.inv.app Z) ≫ Sq.hom.app Z ≫ Rf'.map t ≫ σf.hom.app K' =
      adjf.homEquiv _ _ (BC Y ≫ Fs.map ((adju.homEquiv _ _).symm π) ≫ t) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit, Rf.map_comp, reassoc_of% (hBC Y)]
  have h₁ := σf.hom.naturality (Fs.map (Lu.map π ≫ adju.counit.app Z))
  have h₁' := σf.hom.naturality t
  have h₂ := Sq.hom.naturality (Lu.map π ≫ adju.counit.app Z)
  have h₃ := σu.inv.naturality (Lu.map π ≫ adju.counit.app Z)
  have h₄ : adju.unit.app Y ≫ U.map (Lu.map π ≫ adju.counit.app Z) = π := by simp
  simp only [Functor.comp_map, Functor.id_obj] at h₂ h₃
  rw [Rf.map_comp, ← reassoc_of% h₁, ← h₁', ← reassoc_of% h₂, ← Fp.map_comp_assoc,
    ← Fp.map_comp_assoc, Category.assoc, ← h₃, reassoc_of% h₄]

/-- A map `g : Fp Y ⟶ Rf K'` whose transpose along `Lf ⊣ Rf` is `BC ≫ Fs (transpose of π) ≫ t`
factors through the composition law `Sq` (`hBC` as in
`CategoryTheory.Adjunction.map_comp_squareIso_eq_homEquiv`). -/
lemma Adjunction.eq_map_comp_squareIso_of_counit {CP CX CT CR : Type*}
    [Category CP] [Category CX] [Category CT] [Category CR]
    (Fp : CP ⥤ CX) (Fs : CR ⥤ CT) (U U' : CR ⥤ CP) (Lu : CP ⥤ CR) (Lf : CX ⥤ CT)
    (Rf Rf' : CT ⥤ CX) (adju : Lu ⊣ U) (adjf : Lf ⊣ Rf) (σu : U' ≅ U) (σf : Rf' ≅ Rf)
    (Sq : U' ⋙ Fp ≅ Fs ⋙ Rf') (BC : ∀ Y, Lf.obj (Fp.obj Y) ⟶ Fs.obj (Lu.obj Y))
    (hBC : ∀ Y, adjf.unit.app (Fp.obj Y) ≫ Rf.map (BC Y) =
      Fp.map (adju.unit.app Y) ≫ Fp.map (σu.inv.app _) ≫ Sq.hom.app _ ≫ σf.hom.app _)
    {Y : CP} {Z : CR} (π : Y ⟶ U.obj Z) {K' : CT} (t : Fs.obj Z ⟶ K')
    (g : Fp.obj Y ⟶ Rf.obj K')
    (hg : Lf.map g ≫ adjf.counit.app K' = BC Y ≫ Fs.map (Lu.map π ≫ adju.counit.app Z) ≫ t) :
    g = Fp.map (π ≫ σu.inv.app Z) ≫ Sq.hom.app Z ≫ Rf'.map t ≫ σf.hom.app K' := by
  rw [Adjunction.map_comp_squareIso_eq_homEquiv Fp Fs U U' Lu Lf Rf Rf' adju adjf σu σf Sq BC hBC,
    ← Equiv.symm_apply_eq, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact hg

/-- Abstract form of the base change of the adjoint of the exceptional Künneth isomorphism along
a morphism in the first factor: the base change along `Lf` of the composite of a symmetry `βP`, the
inverse of a projection formula `PFp`, a trace `tX` and a unitor `lamX`. -/
lemma Functor.map_braiding_comp_projection_baseChange
    {CP CX CT CR : Type*} [Category CP] [Category CX] [Category CT] [Category CR]
    (P : CP ⥤ CX) (S : CR ⥤ CT) (Lf : CX ⥤ CT) (Lu : CP ⥤ CR) (L₁ : CX ⥤ CP) (L₁' : CT ⥤ CR)
    (TP : CP ⥤ CP ⥤ CP) (TX : CX ⥤ CX ⥤ CX) (TT : CT ⥤ CT ⥤ CT) (TR : CR ⥤ CR ⥤ CR)
    (βP : TP.flip ⟶ TP) (βR : TR.flip ⟶ TR)
    (δu : ∀ X Y : CP, Lu.obj ((TP.obj X).obj Y) ⟶ (TR.obj (Lu.obj X)).obj (Lu.obj Y))
    (δf : ∀ X Y : CX, Lf.obj ((TX.obj X).obj Y) ⟶ (TT.obj (Lf.obj X)).obj (Lf.obj Y))
    (BC : ∀ Y : CP, Lf.obj (P.obj Y) ≅ S.obj (Lu.obj Y))
    (A : CP) (A' : CR) (K : CX) (κ : Lu.obj (L₁.obj K) ⟶ L₁'.obj (Lf.obj K))
    (c : Lu.obj A ⟶ A')
    (PFp : (TX.obj (P.obj A)).obj K ≅ P.obj ((TP.obj A).obj (L₁.obj K)))
    (PFs₁ : (TT.obj (S.obj (Lu.obj A))).obj (Lf.obj K) ≅
      S.obj ((TR.obj (Lu.obj A)).obj (L₁'.obj (Lf.obj K))))
    (PFs₂ : (TT.obj (S.obj A')).obj (Lf.obj K) ≅ S.obj ((TR.obj A').obj (L₁'.obj (Lf.obj K))))
    {UX : CX} {UT : CT} (tX : P.obj A ⟶ UX) (tR : S.obj A' ⟶ UT) (η : Lf.obj UX ⟶ UT)
    (lamX : (TX.obj UX).obj K ⟶ K) (lamT : (TT.obj UT).obj (Lf.obj K) ⟶ Lf.obj K)
    (h₁ : Lf.map PFp.hom ≫ (BC _).hom ≫ S.map (δu A (L₁.obj K)) ≫
        S.map ((TR.obj (Lu.obj A)).map κ) =
      δf (P.obj A) K ≫ (TT.map (BC A).hom).app (Lf.obj K) ≫ PFs₁.hom)
    (h₂ : (BC A).inv ≫ Lf.map tX ≫ η = S.map c ≫ tR)
    (hβ : Lu.map ((βP.app A).app (L₁.obj K)) ≫ δu A (L₁.obj K) =
      δu (L₁.obj K) A ≫ (βR.app (Lu.obj A)).app (Lu.obj (L₁.obj K)))
    (hBC : Lf.map (P.map ((βP.app A).app (L₁.obj K))) ≫ (BC _).hom =
      (BC _).hom ≫ S.map (Lu.map ((βP.app A).app (L₁.obj K))))
    (hPFs : S.map ((TR.map c).app (L₁'.obj (Lf.obj K))) ≫ PFs₂.inv =
      PFs₁.inv ≫ (TT.map (S.map c)).app (Lf.obj K))
    (hδf : Lf.map ((TX.map tX).app K) ≫ δf UX K =
      δf (P.obj A) K ≫ (TT.map (Lf.map tX)).app (Lf.obj K))
    (hlam : δf UX K ≫ (TT.map η).app (Lf.obj K) ≫ lamT = Lf.map lamX) :
    Lf.map (P.map ((βP.app A).app (L₁.obj K)) ≫ PFp.inv ≫ (TX.map tX).app K ≫ lamX) =
      (BC _).hom ≫ S.map (δu (L₁.obj K) A ≫ (TR.map κ).app (Lu.obj A) ≫
          (TR.obj (L₁'.obj (Lf.obj K))).map c) ≫
        S.map ((βR.app A').app (L₁'.obj (Lf.obj K))) ≫ PFs₂.inv ≫ (TT.map tR).app (Lf.obj K) ≫
          lamT := by
  -- `Lf PFp⁻¹ ≫ δf = BC ≫ S δu ≫ S κ ≫ PFs₁⁻¹ ≫ TT BC⁻¹`
  have h₁' : Lf.map PFp.inv ≫ δf (P.obj A) K =
      (BC _).hom ≫ S.map (δu A (L₁.obj K)) ≫ S.map ((TR.obj (Lu.obj A)).map κ) ≫ PFs₁.inv ≫
        (TT.map (BC A).inv).app (Lf.obj K) := by
    rw [← cancel_epi (Lf.map PFp.hom)]
    simp only [← Lf.map_comp_assoc, Iso.hom_inv_id, Lf.map_id, Category.id_comp]
    rw [reassoc_of% h₁]
    simp [← NatTrans.comp_app, ← Functor.map_comp]
  have hT : (TT.map (BC A).inv).app (Lf.obj K) ≫ (TT.map (Lf.map tX)).app (Lf.obj K) ≫
      (TT.map η).app (Lf.obj K) = (TT.map (S.map c)).app (Lf.obj K) ≫
        (TT.map tR).app (Lf.obj K) := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp, h₂]
  have hβc := NatTrans.congr_app (βR.naturality c) (L₁'.obj (Lf.obj K))
  have hX := (βR.app (Lu.obj A)).naturality κ
  simp only [Functor.flip_obj_map, Functor.flip_map_app, NatTrans.comp_app] at hX hβc
  simp only [Lf.map_comp]
  rw [← hlam, reassoc_of% hδf, reassoc_of% h₁', reassoc_of% hT, reassoc_of% hBC,
    ← reassoc_of% hPFs]
  simp only [← S.map_comp_assoc, Category.assoc]
  congr 2
  rw [reassoc_of% hβ]
  congr 1
  rw [← reassoc_of% hX, hβc]

/-- Inverting a compatibility `F i ≫ y = x ≫ j` of a functor with isomorphisms `i` and `j`. -/
lemma Functor.map_inv_comp_of_map_hom_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {P Q : C} (i : P ≅ Q) {P' Q' : D} (j : P' ≅ Q') (x : F.obj P ⟶ P') (y : F.obj Q ⟶ Q')
    (h : F.map i.hom ≫ y = x ≫ j.hom) : F.map i.inv ≫ x = y ≫ j.inv := by
  rw [← cancel_epi (F.map i.hom), ← F.map_comp_assoc, i.hom_inv_id, F.map_id, Category.id_comp,
    reassoc_of% h, j.hom_inv_id, Category.comp_id]

/-- The base change of a trace `X₁ ≅ Y₁ ⟶ U ⟶ U₀` through base change isomorphisms, when the
outer base change `BC₃` is the horizontal pasting of `BC₁` and `BC₂` (`hpaste`). -/
lemma Functor.baseChange_inv_comp_map_trace {CX CT CR : Type*} [Category CX] [Category CT]
    [Category CR] (Lf : CX ⥤ CT) (S : CR ⥤ CT) {X₁ Y₁ U U₀ : CX} {Z Z' : CR} {W V U' : CT}
    (BC₁ : X₁ ≅ Y₁) (BC₂ : Lf.obj Y₁ ≅ S.obj Z) (BC₃ : W ≅ S.obj Z') (c : Z ≅ Z')
    (κ : W ≅ Lf.obj X₁) (hpaste : κ.hom ≫ Lf.map BC₁.hom ≫ BC₂.hom ≫ S.map c.hom = BC₃.hom)
    (e : X₁ ⟶ U) (e' : W ⟶ V) (κU : V ⟶ Lf.obj U) (hnat : κ.hom ≫ Lf.map e = e' ≫ κU)
    (ua : U ⟶ U₀) (uf : Lf.obj U₀ ⟶ U') (ufa : V ⟶ U') (hunit : κU ≫ Lf.map ua ≫ uf = ufa) :
    BC₂.inv ≫ Lf.map (BC₁.inv ≫ e ≫ ua) ≫ uf = S.map c.hom ≫ BC₃.inv ≫ e' ≫ ufa := by
  have h' : κ.hom ≫ Lf.map BC₁.hom = BC₃.hom ≫ S.map c.inv ≫ BC₂.inv := by
    rw [← hpaste]
    simp only [Category.assoc, ← S.map_comp_assoc, Iso.hom_inv_id, S.map_id, Category.id_comp,
      Category.comp_id]
  have h'' : S.map c.hom ≫ BC₃.inv ≫ κ.hom = BC₂.inv ≫ Lf.map BC₁.inv := by
    rw [← cancel_mono (Lf.map BC₁.hom)]
    simp only [Category.assoc, h', ← Lf.map_comp, Iso.inv_hom_id, Lf.map_id, Category.comp_id,
      Iso.inv_hom_id_assoc, ← S.map_comp_assoc, Iso.hom_inv_id, S.map_id, Category.id_comp]
  rw [← hunit, ← reassoc_of% hnat, reassoc_of% h'']
  simp

/-- Composing a base change formula `g = BC ≫ S (δ ≫ κ ▷ B ≫ _ ◁ c) ≫ kA N` with `ε : N ⟶ M`,
using the naturality of `kA`. -/
lemma Functor.comp_eq_of_baseChange_of_naturality {CT CR : Type*} [Category CT] [Category CR]
    (S : CR ⥤ CT) (T : CR ⥤ CR ⥤ CR) (L₁' : CT ⥤ CR) {B B' X₁ Z : CR} {N M W : CT}
    (ε : N ⟶ M) (kA : ∀ N, S.obj ((T.obj (L₁'.obj N)).obj B') ⟶ N)
    (hnat : S.map ((T.map (L₁'.map ε)).app B') ≫ kA M = kA N ≫ ε)
    (BC : W ⟶ S.obj Z) (δ : Z ⟶ (T.obj X₁).obj B) (κ : X₁ ⟶ L₁'.obj N) (c : B ⟶ B')
    (tb : X₁ ⟶ L₁'.obj M) (htb : tb = κ ≫ L₁'.map ε) {g : W ⟶ N}
    (hg : g = BC ≫ S.map (δ ≫ (T.map κ).app B ≫ (T.obj (L₁'.obj N)).map c) ≫ kA N)
    {x : Z ⟶ (T.obj (L₁'.obj M)).obj B'}
    (hx : x = δ ≫ (T.map tb).app B ≫ (T.obj (L₁'.obj M)).map c) :
    g ≫ ε = BC ≫ S.map x ≫ kA M := by
  rw [hg, hx, htb, Category.assoc, Category.assoc, ← hnat]
  simp only [← S.map_comp_assoc, Category.assoc]
  congr 3
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  congr 1
  rw [(T.map (L₁'.map ε)).naturality c]

end CategoryTheory
