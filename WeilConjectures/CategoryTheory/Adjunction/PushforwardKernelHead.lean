/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SectionUnitComp

/-!
# The head of the kernel pushforward computation

An abstract form of the comparison of the "head" of the traces in the pushforward of a kernel to the
point: for adjunctions `L ⊣ G` with identifications `S ≅ G` (the shape of `Lf^* ⊣ Rf_*` and
`Rf_! ≅ Rf_*` for proper morphisms) and composition isomorphisms satisfying the composition of
transported units, a coherence `hΓ` of the pullback composition isomorphisms and a coherence `hΨ`
of the lower shriek composition isomorphisms, two composites of transported units agree
(`CategoryTheory.Adjunction.pushforward_kernel_head_abstract`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open Category

/-- Naturality of a transported unit `M ⟶ L U M ≅ S U M`. -/
@[reassoc]
lemma unit_comp_inv_app_naturality {C D : Type*} [Category C] [Category D] {U : C ⥤ D}
    {G : D ⥤ C} (a : U ⊣ G) {S : D ⥤ C} (I : S ≅ G) {M M' : C} (f : M ⟶ M') :
    f ≫ a.unit.app M' ≫ I.inv.app (U.obj M') =
      a.unit.app M ≫ I.inv.app (U.obj M) ≫ S.map (U.map f) := by
  have h := a.unit.naturality f
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [← I.inv.naturality, reassoc_of% h]

/-- **Abstract head comparison** for the pushforward of a kernel to the point. -/
theorem pushforward_kernel_head_abstract
    {Ds DT DX DP DC : Type*} [Category Ds] [Category DT] [Category DX] [Category DP] [Category DC]
    {Sπ : DT ⥤ Ds} (Lπ₂ : Ds ⥤ DT)
    {Lq : DT ⥤ DP} {Gq : DP ⥤ DT} (aq : Lq ⊣ Gq) {Sq : DP ⥤ DT} (Iq : Sq ≅ Gq)
    {Lc : DP ⥤ DC} {Gc : DC ⥤ DP} (ac : Lc ⊣ Gc) {Sc : DC ⥤ DP} (Ic : Sc ≅ Gc)
    {Lδ : DT ⥤ Ds} {Gδ : Ds ⥤ DT} (aδ : Lδ ⊣ Gδ) {Sδ : Ds ⥤ DT} (Iδ : Sδ ≅ Gδ)
    {Sp₁ : DP ⥤ DX} (Lp₂ : DX ⥤ DP)
    {La : Ds ⥤ DX} {Ga : DX ⥤ Ds} (aa : La ⊣ Ga) {Sa : DX ⥤ Ds} (Ia : Sa ≅ Ga)
    {Sc₁ : DC ⥤ DX}
    {Lc₂ : DX ⥤ DC} {Gc₂ : DC ⥤ DX} (ac₂ : Lc₂ ⊣ Gc₂) {Sc₂ : DC ⥤ DX} (Ic₂ : Sc₂ ≅ Gc₂)
    {Lid : Ds ⥤ Ds} (ι : Lid ≅ 𝟭 Ds) {Sid : Ds ⥤ Ds} (sid : Sid ≅ 𝟭 Ds)
    {Lb : Ds ⥤ DC} {Gb : DC ⥤ Ds} (ab : Lb ⊣ Gb) {Sb : DC ⥤ Ds} (Ib : Sb ≅ Gb)
    {Lh : DT ⥤ DC} {Gh : DC ⥤ DT} (ah : Lh ⊣ Gh) {Sh : DC ⥤ DT} (Ih : Sh ≅ Gh)
    {Scq : DC ⥤ DT} {Sqπ Sp₁a : DP ⥤ Ds} {Lqπ₂ : Ds ⥤ DP} {Lδπ₂ : Ds ⥤ Ds} {Sδπ₁ : Ds ⥤ Ds}
    {Sc₁a : DC ⥤ Ds}
    (ccp₂ : Lc₂ ≅ Lp₂ ⋙ Lc)
    (cqπ : Sqπ ≅ Sq ⋙ Sπ) (cgq : Sqπ ≅ Sp₁a) (cp₁a : Sp₁a ≅ Sp₁ ⋙ Sa)
    (cqπ₂ : Lqπ₂ ≅ Lπ₂ ⋙ Lq) (cp₂a : Lqπ₂ ≅ La ⋙ Lp₂)
    (cδπ₂ : Lδπ₂ ≅ Lπ₂ ⋙ Lδ)
    (cc₂a : Sb ≅ Sc₂ ⋙ Sa) (cgw : Sb ≅ Sc₁a) (cc₁a : Sc₁a ≅ Sc₁ ⋙ Sa)
    (scp₁ : Sc₁ ≅ Sc ⋙ Sp₁) (cgc₁ : Sc₁ ≅ Sc₁) (sδπ : Sδπ₁ ≅ Sδ ⋙ Sπ) (cgδ : Sid ≅ Sδπ₁)
    (chcq : Lh ≅ Lq ⋙ Lc) (cgh : Sh ≅ Scq) (ccq : Scq ≅ Sc ⋙ Sq)
    (chbδ : Lh ≅ Lδ ⋙ Lb) (cghh : Sh ≅ Sh) (cbδ : Sh ≅ Sb ⋙ Sδ)
    (cbc : Lb ≅ La ⋙ Lc₂) (cgbb : Sb ≅ Sb)
    (K : DX) (e₂' : Lδπ₂.obj (Sa.obj K) ≅ Lid.obj (Sa.obj K))
    (hU1 : ∀ M, aq.unit.app M ≫ Iq.inv.app _ ≫ Sq.map (ac.unit.app (Lq.obj M) ≫ Ic.inv.app _) =
      ah.unit.app M ≫ Ih.inv.app _ ≫ Sh.map (chcq.hom.app M) ≫ cgh.hom.app _ ≫ ccq.hom.app _)
    (hU2 : ∀ M, aδ.unit.app M ≫ Iδ.inv.app _ ≫ Sδ.map (ab.unit.app (Lδ.obj M) ≫ Ib.inv.app _) =
      ah.unit.app M ≫ Ih.inv.app _ ≫ Sh.map (chbδ.hom.app M) ≫ cghh.hom.app _ ≫ cbδ.hom.app _)
    (hU3 : ∀ M, aa.unit.app M ≫ Ia.inv.app _ ≫ Sa.map (ac₂.unit.app (La.obj M) ≫ Ic₂.inv.app _) =
      ab.unit.app M ≫ Ib.inv.app _ ≫ Sb.map (cbc.hom.app M) ≫ cgbb.hom.app _ ≫ cc₂a.hom.app _)
    (hΓ : chcq.hom.app (Lπ₂.obj (Sa.obj K)) ≫
        Lc.map (cqπ₂.inv.app (Sa.obj K) ≫ cp₂a.hom.app (Sa.obj K)) ≫
        ccp₂.inv.app (La.obj (Sa.obj K)) =
      chbδ.hom.app (Lπ₂.obj (Sa.obj K)) ≫
        Lb.map ((cδπ₂.app (Sa.obj K)).inv ≫ e₂'.hom ≫ ι.hom.app (Sa.obj K)) ≫
        cbc.hom.app (Sa.obj K))
    (hΨ : ∀ Y, Sπ.map (cgh.hom.app Y ≫ ccq.hom.app Y) ≫ cqπ.inv.app (Sc.obj Y) ≫
        cgq.hom.app _ ≫ cp₁a.hom.app _ ≫ Sa.map (scp₁.inv.app Y ≫ cgc₁.inv.app Y) =
      Sπ.map (cghh.hom.app Y ≫ cbδ.hom.app Y ≫ Sδ.map (cgbb.hom.app Y)) ≫ sδπ.inv.app _ ≫
        cgδ.inv.app _ ≫ sid.hom.app _ ≫ cgw.hom.app Y ≫ cc₁a.hom.app Y) :
    Sπ.map (aq.unit.app (Lπ₂.obj (Sa.obj K)) ≫ Iq.inv.app _) ≫ cqπ.inv.app _ ≫ cgq.hom.app _ ≫
        cp₁a.hom.app _ ≫
        Sa.map (Sp₁.map ((Lq.map (Lπ₂.map (Ia.hom.app K)) ≫ cqπ₂.inv.app _ ≫ cp₂a.hom.app _ ≫
            Lp₂.map (aa.counit.app K)) ≫ ac.unit.app (Lp₂.obj K) ≫ Ic.inv.app _ ≫
            Sc.map (ccp₂.inv.app K)) ≫ scp₁.inv.app _ ≫ cgc₁.inv.app _) =
      Sπ.map (aδ.unit.app (Lπ₂.obj (Sa.obj K)) ≫ Iδ.inv.app _ ≫
          Sδ.map ((cδπ₂.app (Sa.obj K)).inv ≫ e₂'.hom ≫ ι.hom.app (Sa.obj K))) ≫
        sδπ.inv.app _ ≫ cgδ.inv.app _ ≫ sid.hom.app _ ≫
        Sa.map (ac₂.unit.app K ≫ Ic₂.inv.app _) ≫ cc₂a.inv.app _ ≫ cgw.hom.app _ ≫
        cc₁a.hom.app _ := by
  -- `Γ`: the two composites `Lh Lπ₂ Ra_! K ⟶ Lc₂ K` agree.
  have hβ' : Lq.map (Lπ₂.map (Ia.hom.app K)) ≫ cqπ₂.inv.app _ ≫ cp₂a.hom.app _ ≫
      Lp₂.map (aa.counit.app K) = cqπ₂.inv.app (Sa.obj K) ≫ cp₂a.hom.app (Sa.obj K) ≫
      Lp₂.map (La.map (Ia.hom.app K) ≫ aa.counit.app K) := by
    have n₁ := cqπ₂.inv.naturality (Ia.hom.app K)
    have n₂ := cp₂a.hom.naturality (Ia.hom.app K)
    simp only [Functor.comp_map] at n₁ n₂
    rw [reassoc_of% n₁, reassoc_of% n₂, Functor.map_comp]
  have hG : chcq.hom.app (Lπ₂.obj (Sa.obj K)) ≫
      Lc.map (Lq.map (Lπ₂.map (Ia.hom.app K)) ≫ cqπ₂.inv.app _ ≫ cp₂a.hom.app _ ≫
        Lp₂.map (aa.counit.app K)) ≫ ccp₂.inv.app K =
      chbδ.hom.app (Lπ₂.obj (Sa.obj K)) ≫
        Lb.map ((cδπ₂.app (Sa.obj K)).inv ≫ e₂'.hom ≫ ι.hom.app (Sa.obj K)) ≫
        cbc.hom.app (Sa.obj K) ≫ Lc₂.map (La.map (Ia.hom.app K) ≫ aa.counit.app K) := by
    have n₃ := ccp₂.inv.naturality (La.map (Ia.hom.app K) ≫ aa.counit.app K)
    simp only [Functor.comp_map, Functor.id_obj] at n₃
    rw [hβ', ← Category.assoc (cqπ₂.inv.app _), Functor.map_comp, Category.assoc, n₃,
      ← Category.assoc, ← Category.assoc, Category.assoc (chcq.hom.app _), hΓ]
    simp only [Category.assoc]
  -- the left-hand side through `Lh`
  have hA : (Lq.map (Lπ₂.map (Ia.hom.app K)) ≫ cqπ₂.inv.app _ ≫ cp₂a.hom.app _ ≫
        Lp₂.map (aa.counit.app K)) ≫ ac.unit.app (Lp₂.obj K) ≫ Ic.inv.app _ ≫
        Sc.map (ccp₂.inv.app K) =
      ac.unit.app _ ≫ Ic.inv.app _ ≫ Sc.map (Lc.map (Lq.map (Lπ₂.map (Ia.hom.app K)) ≫
        cqπ₂.inv.app _ ≫ cp₂a.hom.app _ ≫ Lp₂.map (aa.counit.app K)) ≫ ccp₂.inv.app K) := by
    erw [unit_comp_inv_app_naturality_assoc ac Ic]
    simp only [Functor.map_comp, Category.assoc]
  have hB {X X' : DP} (g : X ⟶ X') : cqπ.inv.app X ≫ cgq.hom.app X ≫ cp₁a.hom.app X ≫
      Sa.map (Sp₁.map g) = Sπ.map (Sq.map g) ≫ cqπ.inv.app X' ≫ cgq.hom.app X' ≫
        cp₁a.hom.app X' := by
    have n₁ := cqπ.inv.naturality g
    have n₂ := cgq.hom.naturality g
    have n₃ := cp₁a.hom.naturality g
    simp only [Functor.comp_map] at n₁ n₂ n₃
    rw [← n₃, ← reassoc_of% n₂, ← reassoc_of% n₁]
  have hC {Y : DC} (E : Lc.obj (Lq.obj (Lπ₂.obj (Sa.obj K))) ⟶ Y) :
      aq.unit.app (Lπ₂.obj (Sa.obj K)) ≫ Iq.inv.app _ ≫
        Sq.map (ac.unit.app _ ≫ Ic.inv.app _ ≫ Sc.map E) =
      ah.unit.app _ ≫ Ih.inv.app _ ≫ Sh.map (chcq.hom.app _ ≫ E) ≫ cgh.hom.app Y ≫
        ccq.hom.app Y := by
    have h₁ := hU1 (Lπ₂.obj (Sa.obj K))
    have n₁ := cgh.hom.naturality E
    have n₂ := ccq.hom.naturality E
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h₁ n₁ n₂ ⊢
    rw [reassoc_of% h₁, ← n₂, ← reassoc_of% n₁]
  -- the right-hand side through `Lh`
  have hD : ((cδπ₂.app (Sa.obj K)).inv ≫ e₂'.hom ≫ ι.hom.app (Sa.obj K)) ≫
      Sa.map (ac₂.unit.app K ≫ Ic₂.inv.app (Lc₂.obj K)) ≫ cc₂a.inv.app (Lc₂.obj K) =
      ab.unit.app (Lδ.obj (Lπ₂.obj (Sa.obj K))) ≫ Ib.inv.app _ ≫
        Sb.map (Lb.map ((cδπ₂.app (Sa.obj K)).inv ≫ e₂'.hom ≫
        ι.hom.app (Sa.obj K)) ≫ cbc.hom.app (Sa.obj K) ≫
        Lc₂.map (La.map (Ia.hom.app K) ≫ aa.counit.app K)) ≫ cgbb.hom.app (Lc₂.obj K) := by
    have tri := unit_comp_inv_app_comp_map_map_hom_app_comp_counit aa Ia K
    have nat := unit_comp_inv_app_naturality ac₂ Ic₂ (La.map (Ia.hom.app K) ≫ aa.counit.app K)
    have n₁ := cgbb.hom.naturality (Lc₂.map (La.map (Ia.hom.app K) ≫ aa.counit.app K))
    have n₂ := cc₂a.hom.naturality (Lc₂.map (La.map (Ia.hom.app K) ≫ aa.counit.app K))
    have h₃ := hU3 (Sa.obj K)
    simp only [Functor.comp_map, Functor.id_obj] at n₁ n₂ nat tri
    simp only [Functor.map_comp] at h₃
    have step₁ : Sa.map (ac₂.unit.app K ≫ Ic₂.inv.app (Lc₂.obj K)) = aa.unit.app (Sa.obj K) ≫
        Ia.inv.app (La.obj (Sa.obj K)) ≫ Sa.map (ac₂.unit.app (La.obj (Sa.obj K)) ≫
          Ic₂.inv.app (Lc₂.obj (La.obj (Sa.obj K))) ≫
          Sc₂.map (Lc₂.map (La.map (Ia.hom.app K) ≫ aa.counit.app K))) := by
      rw [← nat, Sa.map_comp (La.map (Ia.hom.app K) ≫ aa.counit.app K), reassoc_of% tri]
    have step₂ : Sa.map (ac₂.unit.app K ≫ Ic₂.inv.app (Lc₂.obj K)) ≫ cc₂a.inv.app (Lc₂.obj K) =
        ab.unit.app (Sa.obj K) ≫ Ib.inv.app _ ≫ Sb.map (cbc.hom.app (Sa.obj K) ≫
          Lc₂.map (La.map (Ia.hom.app K) ≫ aa.counit.app K)) ≫ cgbb.hom.app (Lc₂.obj K) := by
      rw [step₁]
      simp only [Functor.map_comp, Category.assoc] at n₁ n₂ ⊢
      rw [reassoc_of% h₃, ← reassoc_of% n₂]
      simp only [Iso.hom_inv_id_app, Category.comp_id, Functor.comp_obj]
      rw [← n₁]
    have nab := unit_comp_inv_app_naturality ab Ib ((cδπ₂.app (Sa.obj K)).inv ≫ e₂'.hom ≫
      ι.hom.app (Sa.obj K))
    rw [Category.assoc, step₂]
    simp only [Category.assoc] at nab ⊢
    rw [reassoc_of% nab]
    simp only [Functor.map_comp, Category.assoc]
  have hE {X X' X'' : Ds} {Z : Ds} (g₁ : X ⟶ X') (g₂ : X' ⟶ X'') (h : X'' ⟶ Z) :
      sδπ.inv.app X ≫ cgδ.inv.app X ≫ sid.hom.app X ≫ g₁ ≫ g₂ ≫ h =
        Sπ.map (Sδ.map (g₁ ≫ g₂)) ≫ sδπ.inv.app X'' ≫ cgδ.inv.app X'' ≫ sid.hom.app X'' ≫ h := by
    have n₁ := sδπ.inv.naturality (g₁ ≫ g₂)
    have n₂ := cgδ.inv.naturality (g₁ ≫ g₂)
    have n₃ := sid.hom.naturality (g₁ ≫ g₂)
    simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, Category.assoc] at n₁ n₂ n₃ ⊢
    rw [← reassoc_of% n₃, ← reassoc_of% n₂, ← reassoc_of% n₁]
  have hF {Y : DC} (E : Lb.obj (Lδ.obj (Lπ₂.obj (Sa.obj K))) ⟶ Y) :
      aδ.unit.app (Lπ₂.obj (Sa.obj K)) ≫ Iδ.inv.app (Lδ.obj (Lπ₂.obj (Sa.obj K))) ≫
        Sδ.map (ab.unit.app (Lδ.obj (Lπ₂.obj (Sa.obj K))) ≫
          Ib.inv.app (Lb.obj (Lδ.obj (Lπ₂.obj (Sa.obj K)))) ≫ Sb.map E ≫ cgbb.hom.app Y) =
      ah.unit.app _ ≫ Ih.inv.app _ ≫ Sh.map (chbδ.hom.app _ ≫ E) ≫ cghh.hom.app Y ≫
        cbδ.hom.app Y ≫ Sδ.map (cgbb.hom.app Y) := by
    have h₁ := hU2 (Lπ₂.obj (Sa.obj K))
    have n₁ := cghh.hom.naturality E
    have n₂ := cbδ.hom.naturality E
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h₁ n₁ n₂ ⊢
    rw [reassoc_of% h₁, ← reassoc_of% n₂, ← reassoc_of% n₁]
  rw [Sa.map_comp (Sp₁.map _), reassoc_of% (hB _), ← Sπ.map_comp_assoc, Category.assoc, hA,
    hC, hG]
  erw [hE]
  rw [← Sπ.map_comp_assoc, Category.assoc, Category.assoc, ← Sδ.map_comp, hD]
  erw [hF]
  have hΨ' := hΨ (Lc₂.obj K)
  simp only [Functor.map_comp, Category.assoc] at hΨ' ⊢
  rw [hΨ']
  rfl

end CategoryTheory.Adjunction
