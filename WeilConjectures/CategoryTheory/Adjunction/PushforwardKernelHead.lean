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

/-- **Abstract core comparison** for the pushforward of a kernel to the point: the transpose along
`Lq ⊣ Gq` of `β` followed by the trace of `u` along `c`, followed by the exceptional pushforward map
`ξ`, is the trace along `δ` of the coefficient `L𝟙 Ra_! K ≅ Ra_! K --T--> Ra_! K ≅ R𝟙 Ra_! K`. -/
theorem pushforward_kernel_core_abstract
    {Ds DT DX DP DC : Type*} [Category Ds] [Category DT] [Category DX] [Category DP] [Category DC]
    {Sπ : DT ⥤ Ds} {Rπ : Ds ⥤ DT} (bπ : Sπ ⊣ Rπ) (Lπ₂ : Ds ⥤ DT)
    {Lq : DT ⥤ DP} {Gq : DP ⥤ DT} (aq : Lq ⊣ Gq) {Sq : DP ⥤ DT} (Iq : Sq ≅ Gq)
    {Lc : DP ⥤ DC} {Gc : DC ⥤ DP} (ac : Lc ⊣ Gc) {Sc : DC ⥤ DP} (Ic : Sc ≅ Gc) {Rc : DP ⥤ DC}
    (bc : Sc ⊣ Rc)
    {Lδ : DT ⥤ Ds} {Gδ : Ds ⥤ DT} (aδ : Lδ ⊣ Gδ) {Sδ : Ds ⥤ DT} (Iδ : Sδ ≅ Gδ) {Rδ : DT ⥤ Ds}
    (bδ : Sδ ⊣ Rδ)
    {Sp₁ : DP ⥤ DX} {Rp₁ : DX ⥤ DP} (bp₁ : Sp₁ ⊣ Rp₁) (Lp₂ : DX ⥤ DP)
    {La : Ds ⥤ DX} {Ga : DX ⥤ Ds} (aa : La ⊣ Ga) {Sa : DX ⥤ Ds} (Ia : Sa ≅ Ga)
    {Sc₁ : DC ⥤ DX} {Rc₁ : DX ⥤ DC} (bc₁ : Sc₁ ⊣ Rc₁)
    {Lc₂ : DX ⥤ DC} {Gc₂ : DC ⥤ DX} (ac₂ : Lc₂ ⊣ Gc₂) {Sc₂ : DC ⥤ DX} (Ic₂ : Sc₂ ≅ Gc₂)
    {Lid : Ds ⥤ Ds} (ι : Lid ≅ 𝟭 Ds) {Sid Rid : Ds ⥤ Ds} (bid : Sid ⊣ Rid) (jid : Rid ≅ 𝟭 Ds)
    (sid : Sid ≅ 𝟭 Ds)
    {Lb : Ds ⥤ DC} {Gb : DC ⥤ Ds} (ab : Lb ⊣ Gb) {Sb : DC ⥤ Ds} (Ib : Sb ≅ Gb)
    {Lh : DT ⥤ DC} {Gh : DC ⥤ DT} (ah : Lh ⊣ Gh) {Sh : DC ⥤ DT} (Ih : Sh ≅ Gh)
    {Scq : DC ⥤ DT} {Sqπ Sp₁a : DP ⥤ Ds} {Lqπ₂ : Ds ⥤ DP} {Lδπ₂ : Ds ⥤ Ds} {Rδπ₁ Sδπ₁ : Ds ⥤ Ds}
    {Sc₁a : DC ⥤ Ds}
    (ccp₂ : Lc₂ ≅ Lp₂ ⋙ Lc) (ccp₁ : Rc₁ ≅ Rp₁ ⋙ Rc)
    (cqπ : Sqπ ≅ Sq ⋙ Sπ) (cgq : Sqπ ≅ Sp₁a) (cp₁a : Sp₁a ≅ Sp₁ ⋙ Sa)
    (cqπ₂ : Lqπ₂ ≅ Lπ₂ ⋙ Lq) (cp₂a : Lqπ₂ ≅ La ⋙ Lp₂)
    (cδπ₂ : Lδπ₂ ≅ Lπ₂ ⋙ Lδ) (j₁' : Rid ≅ Rδπ₁) (cδπ₁ : Rδπ₁ ≅ Rπ ⋙ Rδ)
    (cc₂a : Sb ≅ Sc₂ ⋙ Sa) (cgw : Sb ≅ Sc₁a) (cc₁a : Sc₁a ≅ Sc₁ ⋙ Sa)
    (scp₁ : Sc₁ ≅ Sc ⋙ Sp₁) (cgc₁ : Sc₁ ≅ Sc₁) (sδπ : Sδπ₁ ≅ Sδ ⋙ Sπ) (cgδ : Sid ≅ Sδπ₁)
    (chcq : Lh ≅ Lq ⋙ Lc) (cgh : Sh ≅ Scq) (ccq : Scq ≅ Sc ⋙ Sq)
    (chbδ : Lh ≅ Lδ ⋙ Lb) (cghh : Sh ≅ Sh) (cbδ : Sh ≅ Sb ⋙ Sδ)
    (cbc : Lb ≅ La ⋙ Lc₂) (cgbb : Sb ≅ Sb)
    (K : DX) (e₂ : Lc₂.obj K ≅ Lc₂.obj K) (j₁ : Rc₁ ≅ Rc₁)
    (e₂' : Lδπ₂.obj (Sa.obj K) ≅ Lid.obj (Sa.obj K))
    (u : Lc₂.obj K ⟶ Rc₁.obj K) (T : Sa.obj K ⟶ Sa.obj K) (CP : Sa ⟶ Lc₂ ⋙ Sc₁a)
    (β : Lq.obj (Lπ₂.obj (Sa.obj K)) ⟶ Lp₂.obj K) (ξ : Gq.obj (Rp₁.obj K) ⟶ Rπ.obj (Sa.obj K))
    (hξ : ξ = bπ.homEquiv _ _ (Sπ.map (Iq.inv.app _) ≫ cqπ.inv.app _ ≫ cgq.hom.app _ ≫
      cp₁a.hom.app _ ≫ Sa.map (bp₁.counit.app K)))
    (hβ : β = Lq.map (Lπ₂.map (Ia.hom.app K)) ≫ cqπ₂.inv.app _ ≫ cp₂a.hom.app _ ≫
      Lp₂.map (aa.counit.app K))
    (hT : T = CP.app K ≫ Sc₁a.map u ≫ cc₁a.hom.app _ ≫ Sa.map (bc₁.counit.app K))
    (hCP : CP = (Functor.leftUnitor Sa).inv ≫ Functor.whiskerRight ac₂.unit Sa ≫
      (Functor.associator Lc₂ Gc₂ Sa).hom ≫
      Functor.whiskerLeft Lc₂ (Functor.whiskerRight Ic₂.inv Sa ≫ cc₂a.inv ≫ cgw.hom))
    (he₂ : e₂ = Iso.refl _) (hj₁ : j₁ = Iso.refl _)
    (hTc : Sp₁.map (Sc.map (j₁.hom.app K ≫ ccp₁.hom.app K) ≫ bc.counit.app (Rp₁.obj K)) ≫
        bp₁.counit.app K = scp₁.inv.app _ ≫ cgc₁.inv.app _ ≫ bc₁.counit.app K)
    (hTδ : Sπ.map (Sδ.map (j₁'.hom.app (Sa.obj K) ≫ cδπ₁.hom.app (Sa.obj K)) ≫
        bδ.counit.app (Rπ.obj (Sa.obj K))) ≫ bπ.counit.app (Sa.obj K) =
      sδπ.inv.app _ ≫ cgδ.inv.app _ ≫ bid.counit.app (Sa.obj K))
    (hid : Sid.map (jid.hom.app (Sa.obj K)) ≫ sid.hom.app (Sa.obj K) =
      bid.counit.app (Sa.obj K))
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
    aq.homEquiv _ _
        (β ≫ ac.unit.app (Lp₂.obj K) ≫ Ic.inv.app (Lc.obj (Lp₂.obj K)) ≫
          Sc.map ((ccp₂.app K).inv ≫ e₂.hom ≫ u ≫ (j₁.app K).hom ≫ (ccp₁.app K).hom) ≫
          bc.counit.app (Rp₁.obj K)) ≫ ξ =
      aδ.unit.app (Lπ₂.obj (Sa.obj K)) ≫ Iδ.inv.app (Lδ.obj (Lπ₂.obj (Sa.obj K))) ≫
        Sδ.map ((cδπ₂.app (Sa.obj K)).inv ≫ e₂'.hom ≫
          ((ι.hom.app (Sa.obj K) ≫ T) ≫ jid.inv.app (Sa.obj K)) ≫ (j₁'.app (Sa.obj K)).hom ≫
          (cδπ₁.app (Sa.obj K)).hom) ≫
        bδ.counit.app (Rπ.obj (Sa.obj K)) := by
  subst hξ hβ hT hCP he₂ hj₁
  apply (bπ.homEquiv _ _).symm.injective
  rw [homEquiv_naturality_left_symm]
  erw [Equiv.symm_apply_apply]
  simp only [Iso.refl_hom, Iso.app_hom, Iso.app_inv, NatTrans.id_app, Category.id_comp]
  -- left-hand side
  have nI := Iq.inv.naturality
  have n₁ := cqπ.inv.naturality
  have n₂ := cgq.hom.naturality
  have n₃ := cp₁a.hom.naturality
  have m₁ := scp₁.inv.naturality u
  have m₂ := cgc₁.inv.naturality u
  simp only [Functor.comp_map] at n₁ n₃ m₁
  have hL : ∀ (Y : Lq.obj (Lπ₂.obj (Sa.obj K)) ⟶ Rp₁.obj K),
      Sπ.map (aq.homEquiv _ _ Y) ≫ Sπ.map (Iq.inv.app _) ≫ cqπ.inv.app _ ≫ cgq.hom.app _ ≫
        cp₁a.hom.app _ ≫ Sa.map (bp₁.counit.app K) =
      Sπ.map (aq.unit.app _ ≫ Iq.inv.app _) ≫ cqπ.inv.app _ ≫ cgq.hom.app _ ≫
        cp₁a.hom.app _ ≫ Sa.map (Sp₁.map Y ≫ bp₁.counit.app K) := by
    intro Y
    rw [homEquiv_unit, Functor.map_comp, Functor.map_comp, Category.assoc,
      ← Sπ.map_comp_assoc (Gq.map Y), nI,
      Sπ.map_comp_assoc, reassoc_of% (n₁ Y), reassoc_of% (n₂ Y), reassoc_of% (n₃ Y), ← Sa.map_comp]
    simp only [Category.assoc, Functor.map_comp]
  erw [hL]
  have head := pushforward_kernel_head_abstract Lπ₂ aq Iq ac Ic aδ Iδ Lp₂ aa Ia ac₂ Ic₂ ι sid ab Ib
    ah Ih ccp₂ cqπ cgq cp₁a cqπ₂ cp₂a cδπ₂ cc₂a cgw cc₁a scp₁ cgc₁ sδπ cgδ chcq cgh ccq chbδ cghh
    cbδ     cbc cgbb K e₂' hU1 hU2 hU3 hΓ hΨ
  have hid' : Sid.map (jid.inv.app (Sa.obj K)) ≫ bid.counit.app (Sa.obj K) = sid.hom.app _ := by
    rw [← hid, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
    rfl
  have p₁ {X Y Z : Ds} (f : X ⟶ Y) (h : Sδπ₁.obj Y ⟶ Z) :
      Sπ.map (Sδ.map f) ≫ sδπ.inv.app Y ≫ h = sδπ.inv.app X ≫ Sδπ₁.map f ≫ h := by
    exact sδπ.inv.naturality_assoc f h
  have p₂ {X Y Z : Ds} (f : X ⟶ Y) (h : Sid.obj Y ⟶ Z) :
      Sδπ₁.map f ≫ cgδ.inv.app Y ≫ h = cgδ.inv.app X ≫ Sid.map f ≫ h := by
    exact cgδ.inv.naturality_assoc f h
  have p₃ {X Y Z : Ds} (f : X ⟶ Y) (h : Y ⟶ Z) :
      Sid.map f ≫ sid.hom.app Y ≫ h = sid.hom.app X ≫ f ≫ h := by
    exact sid.hom.naturality_assoc f h
  have p₃' {X Y : Ds} (f : X ⟶ Y) : Sid.map f ≫ sid.hom.app Y = sid.hom.app X ≫ f := by
    exact sid.hom.naturality f
  have p₄ {X Y : DC} {Z : Ds} (f : X ⟶ Y) (h : Sa.obj (Sc₁.obj Y) ⟶ Z) :
      Sc₁a.map f ≫ cc₁a.hom.app Y ≫ h = cc₁a.hom.app X ≫ Sa.map (Sc₁.map f) ≫ h := by
    exact cc₁a.hom.naturality_assoc f h
  have p₅ {X Y : DC} {Z : Ds} (f : X ⟶ Y) (h : Sa.obj (Sc₁.obj Y) ⟶ Z) :
      Sa.map (Sp₁.map (Sc.map f)) ≫ Sa.map (scp₁.inv.app Y) ≫ h =
        Sa.map (scp₁.inv.app X) ≫ Sa.map (Sc₁.map f) ≫ h := by
    have := congrArg Sa.map (scp₁.inv.naturality f)
    simp only [Functor.comp_map, Functor.map_comp] at this
    rw [reassoc_of% this]
  have p₆ {X Y : DC} {Z : Ds} (f : X ⟶ Y) (h : Sa.obj (Sc₁.obj Y) ⟶ Z) :
      Sa.map (Sc₁.map f) ≫ Sa.map (cgc₁.inv.app Y) ≫ h =
        Sa.map (cgc₁.inv.app X) ≫ Sa.map (Sc₁.map f) ≫ h := by
    have := congrArg Sa.map (cgc₁.inv.naturality f)
    simp only [Functor.map_comp] at this
    rw [reassoc_of% this]
  simp only [Iso.refl_hom, NatTrans.id_app, Category.id_comp] at hTc
  simp only [Functor.map_comp, Category.assoc] at hTc hTδ head
  rw [homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Category.id_comp,
    hTc, hTδ]
  rw [p₅, p₆, reassoc_of% head]
  simp only [Functor.id_obj, p₁, p₂, hid', p₃, p₃', p₄, Iso.app_inv]

/-- **Coherence of the pullback composition isomorphisms** used in
`CategoryTheory.Adjunction.pushforward_kernel_head_abstract`, from associativity and unit
constraints. -/
lemma pushforward_kernel_gamma_abstract {Ds DT DX DP DC : Type*} [Category Ds] [Category DT]
    [Category DX] [Category DP] [Category DC] {Lc : DP ⥤ DC} {Lq : DT ⥤ DP} {Lπ₂ : Ds ⥤ DT}
    {Lp₂ : DX ⥤ DP} {La : Ds ⥤ DX} {Lδ : DT ⥤ Ds} {Lb : Ds ⥤ DC} {Lh : DT ⥤ DC}
    {Lc₂ : DX ⥤ DC} {Lqπ₂ : Ds ⥤ DP} {Lδπ₂ Lid : Ds ⥤ Ds} (ι : Lid ≅ 𝟭 Ds)
    (chcq : Lh ≅ Lq ⋙ Lc) (cqπ₂ : Lqπ₂ ≅ Lπ₂ ⋙ Lq) (cp₂a : Lqπ₂ ≅ La ⋙ Lp₂)
    (ccp₂ : Lc₂ ≅ Lp₂ ⋙ Lc) (chbδ : Lh ≅ Lδ ⋙ Lb) (cδπ₂ : Lδπ₂ ≅ Lπ₂ ⋙ Lδ)
    (cbc : Lb ≅ La ⋙ Lc₂) (chπ₂ : Lb ≅ Lπ₂ ⋙ Lh) (ccqπ₂ : Lb ≅ Lqπ₂ ⋙ Lc)
    (cδπ₂' : Lid ≅ Lπ₂ ⋙ Lδ) (cbid : Lb ≅ Lid ⋙ Lb) (M : Ds) (e₂' : Lδπ₂.obj M ≅ Lid.obj M)
    (A1 : chcq.hom.app (Lπ₂.obj M) ≫ Lc.map (cqπ₂.inv.app M) = chπ₂.inv.app M ≫ ccqπ₂.hom.app M)
    (A2 : ccqπ₂.hom.app M ≫ Lc.map (cp₂a.hom.app M) = cbc.hom.app M ≫ ccp₂.hom.app (La.obj M))
    (A3 : Lb.map (cδπ₂'.inv.app M) ≫ cbid.inv.app M =
      chbδ.inv.app (Lπ₂.obj M) ≫ chπ₂.inv.app M)
    (A4 : cbid.hom.app M ≫ Lb.map (ι.hom.app M) = 𝟙 _)
    (A5 : (cδπ₂.app M).inv ≫ e₂'.hom = cδπ₂'.inv.app M) :
    chcq.hom.app (Lπ₂.obj M) ≫ Lc.map (cqπ₂.inv.app M ≫ cp₂a.hom.app M) ≫
        ccp₂.inv.app (La.obj M) =
      chbδ.hom.app (Lπ₂.obj M) ≫ Lb.map ((cδπ₂.app M).inv ≫ e₂'.hom ≫ ι.hom.app M) ≫
        cbc.hom.app M := by
  have A3' : Lb.map (cδπ₂'.inv.app M) = chbδ.inv.app _ ≫ chπ₂.inv.app M ≫ cbid.hom.app M := by
    rw [← reassoc_of% A3, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% A1, reassoc_of% A2, Iso.hom_inv_id_app, Category.comp_id,
    ← Lb.map_comp_assoc, A5, A3']
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% A4]

/-- **Coherence of the lower shriek composition isomorphisms** used in
`CategoryTheory.Adjunction.pushforward_kernel_head_abstract`, from associativity, unit and
congruence constraints. -/
lemma pushforward_kernel_psi_abstract {Ds DT DX DP DC : Type*} [Category Ds] [Category DT]
    [Category DX] [Category DP] [Category DC] {Sπ : DT ⥤ Ds} {Sc : DC ⥤ DP} {Sq : DP ⥤ DT}
    {Sp₁ : DP ⥤ DX} {Sa : DX ⥤ Ds} {Sδ : Ds ⥤ DT} {Sb : DC ⥤ Ds} {Sh Scq : DC ⥤ DT}
    {Sqπ Sp₁a : DP ⥤ Ds} {Sc₁ : DC ⥤ DX} {Sc₁a Scqπ Scpa Shπ Sbid : DC ⥤ Ds}
    {Sδπ₁ Sid : Ds ⥤ Ds}
    (cgh : Sh ≅ Scq) (ccq : Scq ≅ Sc ⋙ Sq) (cqπ : Sqπ ≅ Sq ⋙ Sπ) (cgq : Sqπ ≅ Sp₁a)
    (cp₁a : Sp₁a ≅ Sp₁ ⋙ Sa) (scp₁ : Sc₁ ≅ Sc ⋙ Sp₁) (cgc₁ : Sc₁ ≅ Sc₁) (cghh : Sh ≅ Sh)
    (cbδ : Sh ≅ Sb ⋙ Sδ) (cgbb : Sb ≅ Sb) (sδπ : Sδπ₁ ≅ Sδ ⋙ Sπ) (cgδ : Sid ≅ Sδπ₁)
    (sid : Sid ≅ 𝟭 Ds) (cgw : Sb ≅ Sc₁a) (cc₁a : Sc₁a ≅ Sc₁ ⋙ Sa)
    (ccqπ : Scqπ ≅ Scq ⋙ Sπ) (g₁₂ : Scqπ ≅ Sc₁a) (g₁ : Scpa ≅ Sc₁a) (ccpa : Scpa ≅ Sc ⋙ Sp₁a)
    (g₁₂' : Sc₁a ≅ Sc₁a) (g₂' : Sp₁a ≅ Sp₁a) (chπ : Shπ ≅ Sh ⋙ Sπ) (g₃ : Shπ ≅ Sb)
    (g₄ : Sbid ≅ Sb) (cbid : Sbid ≅ Sb ⋙ Sid) (g₅ : Sδπ₁ ≅ Sid) (g₆ : Shπ ≅ Scqπ)
    (hcgc₁ : cgc₁ = Iso.refl _) (hcghh : cghh = Iso.refl _) (hcgbb : cgbb = Iso.refl _)
    (hg₁₂' : g₁₂' = Iso.refl _) (hg₂' : g₂' = Iso.refl _) (hcgδ : cgδ = g₅.symm)
    (hI : ∀ Y, g₁₂.inv.app Y ≫ ccqπ.hom.app Y ≫ Sπ.map (ccq.hom.app Y) =
      g₁.inv.app Y ≫ ccpa.hom.app Y ≫ cgq.inv.app (Sc.obj Y) ≫ cqπ.hom.app (Sc.obj Y))
    (hII : ∀ Y, g₁₂'.inv.app Y ≫ cc₁a.hom.app Y ≫ Sa.map (scp₁.hom.app Y) =
      g₁.inv.app Y ≫ ccpa.hom.app Y ≫ g₂'.inv.app (Sc.obj Y) ≫ cp₁a.hom.app (Sc.obj Y))
    (hIII : ∀ Y, g₃.inv.app Y ≫ chπ.hom.app Y ≫ Sπ.map (cbδ.hom.app Y) =
      g₄.inv.app Y ≫ cbid.hom.app Y ≫ g₅.inv.app (Sb.obj Y) ≫ sδπ.hom.app (Sb.obj Y))
    (hIV : ∀ Y, cbid.hom.app Y ≫ sid.hom.app (Sb.obj Y) = g₄.hom.app Y)
    (hV : ∀ Y, Sπ.map (cgh.hom.app Y) ≫ ccqπ.inv.app Y = chπ.inv.app Y ≫ g₆.hom.app Y)
    (hVI : ∀ Y, g₆.hom.app Y ≫ g₁₂.hom.app Y = g₃.hom.app Y ≫ cgw.hom.app Y) (Y : DC) :
    Sπ.map (cgh.hom.app Y ≫ ccq.hom.app Y) ≫ cqπ.inv.app (Sc.obj Y) ≫
        cgq.hom.app _ ≫ cp₁a.hom.app _ ≫ Sa.map (scp₁.inv.app Y ≫ cgc₁.inv.app Y) =
      Sπ.map (cghh.hom.app Y ≫ cbδ.hom.app Y ≫ Sδ.map (cgbb.hom.app Y)) ≫ sδπ.inv.app _ ≫
        cgδ.inv.app _ ≫ sid.hom.app _ ≫ cgw.hom.app Y ≫ cc₁a.hom.app Y := by
  subst hcgc₁ hcghh hcgbb hg₁₂' hg₂' hcgδ
  have hI' : Sπ.map (ccq.hom.app Y) ≫ cqπ.inv.app (Sc.obj Y) ≫ cgq.hom.app (Sc.obj Y) =
      ccqπ.inv.app Y ≫ g₁₂.hom.app Y ≫ g₁.inv.app Y ≫ ccpa.hom.app Y := by
    rw [← cancel_epi (g₁₂.inv.app Y ≫ ccqπ.hom.app Y)]
    simp only [Category.assoc, reassoc_of% (hI Y)]
    simp
  have hII' : ccpa.hom.app Y ≫ cp₁a.hom.app (Sc.obj Y) ≫ Sa.map (scp₁.inv.app Y) =
      g₁.hom.app Y ≫ cc₁a.hom.app Y := by
    have h := hII Y
    simp only [Iso.refl_inv, NatTrans.id_app, Category.id_comp] at h
    rw [← cancel_epi (g₁.inv.app Y), ← reassoc_of% h]
    simp [← Functor.map_comp]
  have hIII' : Sπ.map (cbδ.hom.app Y) ≫ sδπ.inv.app (Sb.obj Y) =
      chπ.inv.app Y ≫ g₃.hom.app Y ≫ g₄.inv.app Y ≫ cbid.hom.app Y ≫ g₅.inv.app (Sb.obj Y) := by
    rw [← cancel_epi (g₃.inv.app Y ≫ chπ.hom.app Y)]
    simp only [Category.assoc, reassoc_of% (hIII Y)]
    simp
  simp only [Functor.map_comp, Category.assoc, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Functor.map_id, Category.id_comp, Iso.symm_inv]
  simp only [Category.comp_id]
  erw [Functor.map_id, Category.id_comp]
  rw [reassoc_of% hI', hII', Iso.inv_hom_id_app_assoc, reassoc_of% (hV Y),
    reassoc_of% (hVI Y), reassoc_of% hIII', Iso.inv_hom_id_app_assoc, reassoc_of% (hIV Y),
    Iso.inv_hom_id_app_assoc]

end CategoryTheory.Adjunction
