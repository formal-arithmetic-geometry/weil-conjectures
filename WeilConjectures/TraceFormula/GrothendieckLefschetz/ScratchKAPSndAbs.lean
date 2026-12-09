module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Functor

/-- Step A. -/
lemma map_whisker_comp_braiding_projection_inv {CY CT : Type*} [Category CY] [Category CT]
    (P : CY ⥤ CT) (TY : CY ⥤ CY ⥤ CY) (TT : CT ⥤ CT ⥤ CT) (βY : TY ≅ TY.flip) (A₀ : CY)
    (M : CT) (PF : ∀ K, (TT.obj (P.obj K)).obj M ≅ P.obj ((TY.obj K).obj A₀))
    {B B' : CY} (φ : B ⟶ B')
    (hPF : P.map ((TY.map φ).app A₀) ≫ (PF B').inv = (PF B).inv ≫ (TT.map (P.map φ)).app M)
    {U : CT} (t : P.obj B' ⟶ U) {Z : CT} (lam : (TT.obj U).obj M ⟶ Z) :
    P.map ((TY.obj A₀).map φ) ≫
        (P.map ((βY.inv.app B').app A₀) ≫ (PF B').inv ≫ (TT.map t).app M ≫ lam) =
      P.map ((βY.inv.app B).app A₀) ≫ (PF B).inv ≫ (TT.map (P.map φ ≫ t)).app M ≫ lam := by
  have hβ : (TY.obj A₀).map φ ≫ (βY.inv.app B').app A₀ =
      (βY.inv.app B).app A₀ ≫ (TY.map φ).app A₀ :=
    NatTrans.congr_app (βY.inv.naturality φ) A₀
  rw [← P.map_comp_assoc, hβ, P.map_comp_assoc, reassoc_of% hPF, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]

/-- Step C (abstract trace identity). -/
lemma trace_baseChange_abstract {DT DX Ds DY DQ : Type*} [Category DT] [Category DX]
    [Category Ds] [Category DY] [Category DQ]
    (Fs Ff : DT ⥤ DX) (ιf : Ff ≅ Fs) (Ra : DX ⥤ Ds) (Rc : DT ⥤ Ds) (Cf : Rc ≅ Ff ⋙ Ra)
    (Lc : Ds ⥤ DT) (P : DY ⥤ DT) (L₂ : DX ⥤ DY) (Gs Gg : DQ ⥤ DY) (ιg : Gg ≅ Gs)
    (Pg Pq : DQ ⥤ DT) (Lq : DT ⥤ DQ) (Cg : Pg ≅ Gg ⋙ P) (cg : Pg ≅ Pq)
    (BCa : ∀ K, Lc.obj (Ra.obj K) ≅ P.obj (L₂.obj K))
    (hBCa : ∀ {K K'} (φ : K ⟶ K'), P.map (L₂.map φ) ≫ (BCa K').inv =
      (BCa K).inv ≫ Lc.map (Ra.map φ))
    {N : DT} (BCc : Lc.obj (Rc.obj N) ≅ Pq.obj (Lq.obj N))
    (BCgf : Lc.obj (Rc.obj N) ⟶ Pg.obj (Lq.obj N))
    (hcg : BCgf ≫ cg.hom.app (Lq.obj N) = BCc.hom)
    (BCf : L₂.obj (Ff.obj N) ⟶ Gg.obj (Lq.obj N)) (Exs : L₂.obj (Fs.obj N) ⟶ Gs.obj (Lq.obj N))
    (hEx : L₂.map (ιf.inv.app N) ≫ BCf = Exs ≫ ιg.inv.app (Lq.obj N))
    (hpaste : Lc.map (Cf.hom.app N) ≫ (BCa (Ff.obj N)).hom ≫ P.map BCf =
      BCgf ≫ Cg.hom.app (Lq.obj N))
    {Wa : DX} {J : DT} {I' : Ds} (τ : Fs.obj N ⟶ Wa) (εa : Ra.obj Wa ⟶ I') (εc : Rc.obj N ⟶ I')
    (htrace : Ra.map τ ≫ εa = Ra.map (ιf.inv.app N) ≫ Cf.inv.app N ≫ εc)
    (u : Lc.obj I' ⟶ J) :
    P.map (L₂.map τ) ≫ (BCa Wa).inv ≫ Lc.map εa ≫ u =
      P.map (Exs ≫ ιg.inv.app (Lq.obj N)) ≫ Cg.inv.app (Lq.obj N) ≫ cg.hom.app (Lq.obj N) ≫
        BCc.inv ≫ Lc.map εc ≫ u := by
  have h1 : P.map (Exs ≫ ιg.inv.app (Lq.obj N)) =
      (BCa (Fs.obj N)).inv ≫ Lc.map (Ra.map (ιf.inv.app N)) ≫ (BCa (Ff.obj N)).hom ≫
        P.map BCf := by
    have h := (Iso.comp_inv_eq _).mp (hBCa (ιf.inv.app N))
    rw [← hEx, P.map_comp, h]
    simp only [Category.assoc]
  have h2 : (BCa (Ff.obj N)).hom ≫ P.map BCf =
      Lc.map (Cf.inv.app N) ≫ BCgf ≫ Cg.hom.app (Lq.obj N) := by
    rw [← hpaste, ← Lc.map_comp_assoc, Iso.inv_hom_id_app, Lc.map_id, Category.id_comp]
  rw [reassoc_of% (hBCa τ), h1]
  simp only [Category.assoc]
  rw [reassoc_of% h2, Iso.hom_inv_id_app_assoc, reassoc_of% hcg, Iso.hom_inv_id_assoc,
    ← Lc.map_comp_assoc, htrace]
  simp only [Lc.map_comp, Category.assoc]

/-- Step B (abstract). -/
lemma kunnethMap_comp_projection_abstract {DY DT DQ : Type*} [Category DY] [Category DT]
    [Category DQ] (P : DY ⥤ DT) (Gs Gg : DQ ⥤ DY) (Pg Pq : DQ ⥤ DT) (ιg : Gg ≅ Gs)
    (C : Pg ≅ Gg ⋙ P) (cg : Pg ≅ Pq)
    (TY : DY ⥤ DY ⥤ DY) (TT : DT ⥤ DT ⥤ DT) (βY : TY ≅ TY.flip)
    {A B : DY} {M : DT} {K W₀ W₁ W₂ W₃ : DQ}
    (Ex : B ⟶ Gs.obj K) (br : ∀ Z, (TY.obj A).obj Z ⟶ (TY.obj Z).obj A)
    (hbr : ∀ Z, br Z = (βY.inv.app Z).app A)
    (PMs : (TY.obj (Gs.obj K)).obj A ⟶ Gs.obj W₀) (PMg : (TY.obj (Gg.obj K)).obj A ⟶ Gg.obj W₀)
    (hPM : PMg ≫ ιg.hom.app W₀ = (TY.map (ιg.hom.app K)).app A ≫ PMs)
    (binv : W₀ ⟶ W₁) (y : W₁ ⟶ W₂) (βq : W₂ ⟶ W₃) (k : W₀ ⟶ W₃) (hx : binv ≫ y ≫ βq = k)
    (TBC : (TY.obj A).obj B ⟶ Gs.obj W₁)
    (hTBC : TBC = (TY.obj A).map Ex ≫ br (Gs.obj K) ≫ PMs ≫ Gs.map binv)
    (PFr : ∀ Z, (TT.obj (P.obj Z)).obj M ≅ P.obj ((TY.obj Z).obj A))
    (hPFr : ∀ {Z Z'} (φ : Z ⟶ Z'), P.map ((TY.map φ).app A) ≫ (PFr Z').inv =
      (PFr Z).inv ≫ (TT.map (P.map φ)).app M)
    (PFq : (TT.obj (Pq.obj K)).obj M ≅ Pq.obj W₃)
    (hcompat : (PFr (Gg.obj K)).hom ≫ P.map PMg ≫ P.map (Gg.map k) ≫ C.inv.app W₃ ≫
        cg.hom.app W₃ = (TT.map (C.inv.app K ≫ cg.hom.app K)).app M ≫ PFq.hom)
    {U Z₀ : DT} (θ : Pq.obj K ⟶ U) (lam : (TT.obj U).obj M ⟶ Z₀) :
    P.map ((TBC ≫ Gs.map y) ≫ ιg.inv.app W₂) ≫ C.inv.app W₂ ≫ cg.hom.app W₂ ≫
        (Pq.map βq ≫ PFq.inv ≫ (TT.map θ).app M ≫ lam) =
      P.map ((βY.inv.app B).app A) ≫ (PFr B).inv ≫
        (TT.map (P.map (Ex ≫ ιg.inv.app K) ≫ C.inv.app K ≫ cg.hom.app K ≫ θ)).app M ≫ lam := by
  subst hTBC hx
  have hbrn : ∀ {Z Z'} (φ : Z ⟶ Z'), (TY.obj A).map φ ≫ br Z' = br Z ≫ (TY.map φ).app A := by
    intro Z Z' φ
    rw [hbr, hbr]
    exact NatTrans.congr_app (βY.inv.naturality φ) A
  have hPM' : (TY.map (ιg.inv.app K)).app A ≫ PMg = PMs ≫ ιg.inv.app W₀ := by
    rw [← cancel_mono (ιg.hom.app W₀), Category.assoc, hPM, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app, Functor.map_id, NatTrans.id_app, Category.id_comp]
  have h1 : ((((TY.obj A).map Ex ≫ br (Gs.obj K) ≫ PMs ≫ Gs.map binv) ≫ Gs.map y) ≫
      ιg.inv.app W₂) = (TY.obj A).map (Ex ≫ ιg.inv.app K) ≫ br (Gg.obj K) ≫ PMg ≫
        Gg.map binv ≫ Gg.map y := by
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% (hbrn (ιg.inv.app K)), reassoc_of% hPM']
    simp only [NatTrans.naturality, NatTrans.naturality_assoc]
  have h2 : C.inv.app W₂ ≫ cg.hom.app W₂ ≫ Pq.map βq =
      P.map (Gg.map βq) ≫ C.inv.app W₃ ≫ cg.hom.app W₃ := by
    rw [← cg.hom.naturality, ← C.inv.naturality_assoc]
    rfl
  have h3 : P.map PMg ≫ P.map (Gg.map (binv ≫ y ≫ βq)) ≫ C.inv.app W₃ ≫ cg.hom.app W₃ ≫
      PFq.inv = (PFr (Gg.obj K)).inv ≫ (TT.map (C.inv.app K ≫ cg.hom.app K)).app M := by
    rw [← cancel_epi (PFr (Gg.obj K)).hom, Iso.hom_inv_id_assoc]
    simp only [← Category.assoc]
    rw [Iso.comp_inv_eq]
    simpa only [Category.assoc] using hcompat
  have h4 : P.map ((TY.obj A).map (Ex ≫ ιg.inv.app K)) ≫ P.map (br (Gg.obj K)) ≫
      (PFr (Gg.obj K)).inv = P.map ((βY.inv.app B).app A) ≫ (PFr B).inv ≫
        (TT.map (P.map (Ex ≫ ιg.inv.app K))).app M := by
    rw [← P.map_comp_assoc, hbrn, ← hbr, P.map_comp_assoc, hPFr]
  rw [h1]
  simp only [Functor.map_comp, Category.assoc] at h3 ⊢
  rw [reassoc_of% h2, reassoc_of% h3]
  simp only [Functor.map_comp, Category.assoc] at h4
  rw [reassoc_of% h4]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- The trace of a composite. -/
lemma map_conjugateEquiv_comp_counit {C1 C2 C3 : Type*} [Category C1] [Category C2]
    [Category C3] {Ff : C1 ⥤ C2} {Uf : C2 ⥤ C1} (adjf : Ff ⊣ Uf) {Ra : C2 ⥤ C3}
    {Ua : C3 ⥤ C2} (adja : Ra ⊣ Ua) {Rc : C1 ⥤ C3} {Uc : C3 ⥤ C1} (adjc : Rc ⊣ Uc)
    (e : Rc ≅ Ff ⋙ Ra) (I : C3) :
    Ra.map (Ff.map ((conjugateEquiv adjc (adjf.comp adja) e.inv).app I) ≫
        adjf.counit.app (Ua.obj I)) ≫ adja.counit.app I =
      e.inv.app (Uc.obj I) ≫ adjc.counit.app I := by
  have h := conjugateEquiv_counit adjc (adjf.comp adja) e.inv I
  rw [Adjunction.comp_counit_app] at h
  rw [Functor.map_comp, Category.assoc]
  exact h

/-- The trace of a composite, after a map. -/
lemma map_comp_conjugateEquiv_comp_counit {C1 C2 C3 : Type*} [Category C1] [Category C2]
    [Category C3] {Ff : C1 ⥤ C2} {Uf : C2 ⥤ C1} (adjf : Ff ⊣ Uf) {Ra : C2 ⥤ C3}
    {Ua : C3 ⥤ C2} (adja : Ra ⊣ Ua) {Rc : C1 ⥤ C3} {Uc : C3 ⥤ C1} (adjc : Rc ⊣ Uc)
    (e : Rc ≅ Ff ⋙ Ra) (I : C3) {Z : C2} (x : Z ⟶ Ff.obj (Uc.obj I)) :
    Ra.map (x ≫ Ff.map ((conjugateEquiv adjc (adjf.comp adja) e.inv).app I) ≫
        adjf.counit.app (Ua.obj I)) ≫ adja.counit.app I =
      Ra.map x ≫ e.inv.app (Uc.obj I) ≫ adjc.counit.app I := by
  rw [Functor.map_comp, Category.assoc, map_conjugateEquiv_comp_counit]

end CategoryTheory.Functor

namespace CategoryTheory

/-- Inverting a relation `a ≫ b ≫ c = d ≫ e ≫ z` along inverses of `a`, `e` and `z`. -/
lemma comp_inv_of_comp_eq {C : Type*} [Category C] {X₀ X₁ X₂ X₃ Y₁ Y₂ : C}
    (a : X₀ ⟶ X₁) (a' : X₁ ⟶ X₀) (ha : a' ≫ a = 𝟙 _) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (d : X₀ ⟶ Y₁) (e : Y₁ ⟶ Y₂) (e' : Y₂ ⟶ Y₁) (he : e ≫ e' = 𝟙 _) (z : Y₂ ⟶ X₃)
    (z' : X₃ ⟶ Y₂) (hz : z ≫ z' = 𝟙 _) (h : a ≫ b ≫ c = d ≫ e ≫ z) :
    b ≫ c ≫ z' ≫ e' = a' ≫ d := by
  have h' : b ≫ c = a' ≫ d ≫ e ≫ z := by
    rw [← h, ← Category.assoc a', ha, Category.id_comp]
  rw [reassoc_of% h', reassoc_of% hz, he, Category.comp_id]

end CategoryTheory
