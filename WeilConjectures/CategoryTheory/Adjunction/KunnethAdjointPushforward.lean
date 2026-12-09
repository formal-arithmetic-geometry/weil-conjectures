/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Abstract lemmas for the adjoint of the exceptional Künneth isomorphism and pushforward

Formal statements about functors, bifunctors and natural isomorphisms used to compute the adjoint
`Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω) ⟶ K` of the exceptional Künneth isomorphism of a proper pushforward
`K = Rf_* M`, with the trace of `f` in the second factor:

* `CategoryTheory.Functor.map_braiding_comp_projection_naturality`: naturality of a composite
  "symmetry, inverse projection formula, trace, unitor";
* `CategoryTheory.Functor.map_whisker_comp_braiding_projection_inv`: a map in the second factor
  moved across such a composite;
* `CategoryTheory.Functor.trace_baseChange_eq`: the trace of a composite `f ≫ a` through base
  change isomorphisms;
* `CategoryTheory.Functor.kunnethMap_comp_projection_eq`: a Künneth map followed by a composite
  "symmetry, inverse projection formula, trace, unitor";
* `CategoryTheory.Functor.map_conjugateEquiv_comp_counit`: the counit of a composite adjunction;
* `CategoryTheory.Functor.braiding_comp_baseChange_naturality`: naturality of a Künneth map with an
  identity factor;
* `CategoryTheory.Iso.paste_squares`: pasting of two composition laws along a factorisation;
* `CategoryTheory.Functor.map_trace_assembly`: the assembly of the two factors.
-/

@[expose] public section

namespace CategoryTheory

namespace Functor

/-- Abstract form of the naturality of the adjoint of the exceptional Künneth isomorphism: for a
functor `P`, bifunctors `TP`, `TX`, a natural transformation `βP : TP.flip ⟶ TP`, isomorphisms
`PF N : TX (P A) N ≅ P (TP A (L₁ N))` natural in `N` and maps `lam N : TX U N ⟶ N` natural in `N`,
the composite `P βP ≫ PF⁻¹ ≫ TX t N ≫ lam N` is natural in `N`. -/
lemma map_braiding_comp_projection_naturality {CP CX : Type*}
    [Category CP] [Category CX] (P : CP ⥤ CX) (L₁ : CX ⥤ CP) (TP : CP ⥤ CP ⥤ CP)
    (TX : CX ⥤ CX ⥤ CX) (βP : TP.flip ⟶ TP) (A : CP)
    (PF : ∀ N, (TX.obj (P.obj A)).obj N ≅ P.obj ((TP.obj A).obj (L₁.obj N)))
    (hPF : ∀ {N N' : CX} (φ : N ⟶ N'),
      P.map ((TP.obj A).map (L₁.map φ)) ≫ (PF N').inv = (PF N).inv ≫ (TX.obj (P.obj A)).map φ)
    {U : CX} (t : P.obj A ⟶ U) (lam : ∀ N, (TX.obj U).obj N ⟶ N)
    (hlam : ∀ {N N' : CX} (φ : N ⟶ N'), (TX.obj U).map φ ≫ lam N' = lam N ≫ φ)
    {N N' : CX} (φ : N ⟶ N') :
    P.map ((TP.map (L₁.map φ)).app A) ≫
        (P.map ((βP.app A).app (L₁.obj N')) ≫ (PF N').inv ≫ (TX.map t).app N' ≫ lam N') =
      (P.map ((βP.app A).app (L₁.obj N)) ≫ (PF N).inv ≫ (TX.map t).app N ≫ lam N) ≫ φ := by
  have hβ : (TP.map (L₁.map φ)).app A ≫ (βP.app A).app (L₁.obj N') =
      (βP.app A).app (L₁.obj N) ≫ (TP.obj A).map (L₁.map φ) :=
    (βP.app A).naturality (L₁.map φ)
  simp only [Category.assoc]
  rw [← P.map_comp_assoc, hβ, P.map_comp_assoc, reassoc_of% (hPF φ),
    NatTrans.naturality_assoc, hlam]


/-- A map `φ` in the second factor moved across a composite of a symmetry `βY`, the inverse of a
projection formula `PF` natural in the first variable, a map `t` and a map `lam`. -/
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

/-- Base change of a trace through a composite: if the trace `τ` of `Ff` followed by `εa` is the
trace `εc` of `Rc ≅ Ff ⋙ Ra` (`htrace`), then the base change of `τ` followed by base change and
`εa` is the base change of the composite square (`hpaste`, `hcg`) followed by `εc`. -/
lemma trace_baseChange_eq {DT DX Ds DY DQ : Type*} [Category DT] [Category DX]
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

/-- A Künneth map `TBC` in the second factor followed by a composite of a symmetry, the inverse of
a projection formula `PFq`, a map `θ` and a map `lam` is the symmetry, the inverse of the projection
formula `PFr` and `θ` precomposed with `Ex`, when the projection formulas are compatible with the
composition law `C` (`hcompat`). -/
lemma kunnethMap_comp_projection_eq {DY DT DQ : Type*} [Category DY] [Category DT]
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

/-- The counit of `Rc ⊣ Uc`, through the conjugate of `e : Rc ≅ Ff ⋙ Ra`, is the counit of the
composite adjunction. -/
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

/-- The counit of `Rc ⊣ Uc` through the conjugate of `e : Rc ≅ Ff ⋙ Ra`, after a map `x`. -/
lemma map_comp_conjugateEquiv_comp_counit {C1 C2 C3 : Type*} [Category C1] [Category C2]
    [Category C3] {Ff : C1 ⥤ C2} {Uf : C2 ⥤ C1} (adjf : Ff ⊣ Uf) {Ra : C2 ⥤ C3}
    {Ua : C3 ⥤ C2} (adja : Ra ⊣ Ua) {Rc : C1 ⥤ C3} {Uc : C3 ⥤ C1} (adjc : Rc ⊣ Uc)
    (e : Rc ≅ Ff ⋙ Ra) (I : C3) {Z : C2} (x : Z ⟶ Ff.obj (Uc.obj I)) :
    Ra.map (x ≫ Ff.map ((conjugateEquiv adjc (adjf.comp adja) e.inv).app I) ≫
        adjf.counit.app (Ua.obj I)) ≫ adja.counit.app I =
      Ra.map x ≫ e.inv.app (Uc.obj I) ≫ adjc.counit.app I := by
  rw [Functor.map_comp, Category.assoc, map_conjugateEquiv_comp_counit]

end Functor

/-- Abstract form of the assembly of `map_trace_comp_kunnethAdjoint` from the first factor `hF`,
the naturality `hnat` of the first Künneth map, the second factor `hS`, the factorisation `hkq` of
the Künneth map, the compatibility `hσ` of the identifications `R_! ≅ R_*` with the composition
isomorphisms and the pasting `hcube` of the composition laws. -/
lemma Functor.map_trace_assembly {CP CR CQ CX CT : Type*} [Category CP]
    [Category CR] [Category CQ] [Category CX] [Category CT] (Fp : CP ⥤ CX) (Us Uu : CR ⥤ CP)
    (Fs : CR ⥤ CT) (Ff : CT ⥤ CX) (Vs Vu : CQ ⥤ CR) (Fr : CQ ⥤ CT) (Qs Qu Ws : CQ ⥤ CP)
    (σu : Us ≅ Uu) (σv : Vs ≅ Vu) (σq : Qs ≅ Qu) (Squ : Us ⋙ Fp ≅ Fs ⋙ Ff)
    (Sqq : Qs ⋙ Fp ≅ Fr ⋙ Ff) (cong : Ws ≅ Qs) (C : Ws ≅ Vs ⋙ Us) (comp : Vu ⋙ Uu ≅ Qu)
    {ZQ : CQ} {Y₁ : CT} {AR AR' : CR} {AP AP' : CP} {M : CT} {K : CX}
    (cvs₁ : Fs.obj (Vs.obj ZQ) ⟶ Y₁) (cvs₂ : Y₁ ⟶ Fr.obj ZQ)
    (x : AP' ⟶ AP) (g' : AR' ⟶ AR) (πu : AP ⟶ Uu.obj AR) (πu' : AP' ⟶ Uu.obj AR')
    (πv : AR' ⟶ Vu.obj ZQ) (kq : AP' ⟶ Qu.obj ZQ) (tR : Fs.obj AR ⟶ M) (tT : Fr.obj ZQ ⟶ M)
    (σf : Ff.obj M ⟶ K) (kX : Fp.obj AP ⟶ K)
    (hF : kX = Fp.map (πu ≫ σu.inv.app AR) ≫ Squ.hom.app AR ≫ Ff.map tR ≫ σf)
    (hnat : x ≫ πu = πu' ≫ Uu.map g')
    (hS : Fs.map g' ≫ tR = Fs.map (πv ≫ σv.inv.app ZQ) ≫ cvs₁ ≫ cvs₂ ≫ tT)
    (hkq : kq = πu' ≫ Uu.map πv ≫ comp.hom.app ZQ)
    (hσ : cong.inv.app ZQ ≫ C.hom.app ZQ ≫ σu.hom.app (Vs.obj ZQ) ≫ Uu.map (σv.hom.app ZQ) =
      σq.hom.app ZQ ≫ comp.inv.app ZQ)
    (hcube : Fp.map (C.inv.app ZQ ≫ cong.hom.app ZQ) ≫ Sqq.hom.app ZQ =
      Squ.hom.app (Vs.obj ZQ) ≫ Ff.map (cvs₁ ≫ cvs₂)) :
    Fp.map x ≫ kX = Fp.map (kq ≫ σq.inv.app ZQ) ≫ Sqq.hom.app ZQ ≫ Ff.map tT ≫ σf := by
  have hσ' : comp.hom.app ZQ ≫ σq.inv.app ZQ =
      Uu.map (σv.inv.app ZQ) ≫ σu.inv.app (Vs.obj ZQ) ≫ C.inv.app ZQ ≫ cong.hom.app ZQ := by
    rw [← cancel_epi (comp.inv.app ZQ), Iso.inv_hom_id_app_assoc, ← cancel_epi (σq.hom.app ZQ),
      Iso.hom_inv_id_app, ← reassoc_of% hσ]
    simp
  have hnat' := Squ.hom.naturality g'
  have hnat'' := Squ.hom.naturality (πv ≫ σv.inv.app ZQ)
  simp only [Functor.comp_map] at hnat' hnat''
  have e₁ : Fp.map x ≫ Fp.map πu ≫ Fp.map (σu.inv.app AR) =
      Fp.map πu' ≫ Fp.map (σu.inv.app AR') ≫ Fp.map (Us.map g') := by
    simp only [← Fp.map_comp]
    rw [reassoc_of% hnat, σu.inv.naturality g']
  have e₂ : Fp.map (Uu.map πv) ≫ Fp.map (comp.hom.app ZQ) ≫ Fp.map (σq.inv.app ZQ) =
      Fp.map (σu.inv.app AR') ≫ Fp.map (Us.map πv) ≫ Fp.map (Us.map (σv.inv.app ZQ)) ≫
        Fp.map (C.inv.app ZQ) ≫ Fp.map (cong.hom.app ZQ) := by
    simp only [← Fp.map_comp]
    rw [hσ', ← Uu.map_comp_assoc, σu.inv.naturality_assoc, Us.map_comp, Category.assoc]
  subst hF hkq
  simp only [Functor.map_comp, Category.assoc] at hcube hnat'' ⊢
  rw [reassoc_of% e₁, reassoc_of% hnat', ← Ff.map_comp_assoc, hS, reassoc_of% e₂,
    reassoc_of% hcube, reassoc_of% hnat'']
  simp only [Functor.map_comp, Category.assoc]

/-- Abstract form of the naturality in the second variable of the Künneth map with an identity
second factor: a braiding, a natural base change map `tbc` and `H` of a natural transformation
`κ` followed by a braiding. -/
lemma Functor.braiding_comp_baseChange_naturality
    {CP CR CX : Type*} [Category CP] [Category CR] [Category CX]
    (TP : CP ⥤ CP ⥤ CP) (TR : CR ⥤ CR ⥤ CR) (βP : TP ⟶ TP.flip) (βR : TR ⟶ TR.flip)
    (H : CR ⥤ CP) (E : CX ⥤ CP) (E₁ E₂ : CX ⥤ CR) (κ : E₁ ⟶ E₂) (A : CP) (N : CR)
    (tbc : ∀ B, (TP.obj (E.obj B)).obj A ⟶ H.obj ((TR.obj (E₁.obj B)).obj N))
    (htbc : ∀ {B B' : CX} (τ : B ⟶ B'),
      (TP.map (E.map τ)).app A ≫ tbc B' = tbc B ≫ H.map ((TR.map (E₁.map τ)).app N))
    {B B' : CX} (τ : B ⟶ B') :
    (TP.obj A).map (E.map τ) ≫ (βP.app A).app (E.obj B') ≫ tbc B' ≫
        H.map ((TR.map (κ.app B')).app N ≫ (βR.app _).app N) =
      ((βP.app A).app (E.obj B) ≫ tbc B ≫ H.map ((TR.map (κ.app B)).app N ≫ (βR.app _).app N)) ≫
        H.map ((TR.obj N).map (E₂.map τ)) := by
  have h₁ := (βP.app A).naturality (E.map τ)
  have h₂ : (TR.map (E₁.map τ)).app N ≫ (TR.map (κ.app B')).app N ≫ (βR.app _).app N =
      ((TR.map (κ.app B)).app N ≫ (βR.app _).app N) ≫ (TR.obj N).map (E₂.map τ) := by
    have := (βR.naturality (E₂.map τ))
    have h3 := congrArg (fun t ↦ t.app N) this
    simp only [NatTrans.comp_app, Functor.flip_map_app] at h3
    rw [← NatTrans.comp_app_assoc, ← TR.map_comp, κ.naturality, TR.map_comp, NatTrans.comp_app,
      Category.assoc, h3]
    simp
  simp only [Functor.flip_obj_map] at h₁
  rw [reassoc_of% h₁, reassoc_of% (htbc τ), ← H.map_comp, h₂]
  simp

/-- Pasting of composition laws: if two composites agree with a common factorisation (`i1`,
`i2`), the composition laws of the outer squares agree. -/
lemma Iso.paste_squares {C D₁ D₂ : Type*} [Category C] [Category D₁]
    [Category D₂] (Fp : D₁ ⥤ C) (Ff : D₂ ⥤ C)
    {A₀ A₁ B₁ : C} {P₁ P₂ : D₁} {Q₁ Q₂ : D₂} {Hs Hu' : C}
    (E1 : A₀ ≅ A₁) (Cqp : A₀ ≅ Fp.obj P₁) (Cvu : P₁ ≅ P₂) (h1 : B₁ ≅ A₁) (Cvsf : B₁ ≅ Hs)
    (Hu : Hu' ≅ Hs) (Cup : Hu' ≅ Fp.obj P₂) (Crf : A₁ ≅ Ff.obj Q₁) (Cvs : Q₁ ≅ Q₂)
    (Csf : Hs ≅ Ff.obj Q₂) (r12 : A₁ ≅ A₁) (r2 : Hs ≅ Hs) (hr12 : r12.inv = 𝟙 _)
    (hr2 : r2.inv = 𝟙 _)
    (i1 : E1.inv ≫ Cqp.hom ≫ Fp.map Cvu.hom = h1.inv ≫ Cvsf.hom ≫ Hu.inv ≫ Cup.hom)
    (i2 : r12.inv ≫ Crf.hom ≫ Ff.map Cvs.hom = h1.inv ≫ Cvsf.hom ≫ r2.inv ≫ Csf.hom) :
    Fp.map Cvu.inv ≫ Cqp.inv ≫ E1.hom ≫ Crf.hom = Cup.inv ≫ Hu.hom ≫ Csf.hom ≫ Ff.map Cvs.inv := by
  have i1' : Fp.map Cvu.inv ≫ Cqp.inv ≫ E1.hom = Cup.inv ≫ Hu.hom ≫ Cvsf.inv ≫ h1.hom := by
    calc Fp.map Cvu.inv ≫ Cqp.inv ≫ E1.hom =
        (Fp.map Cvu.inv ≫ Cqp.inv ≫ E1.hom) ≫ (E1.inv ≫ Cqp.hom ≫ Fp.map Cvu.hom) ≫
          (Cup.inv ≫ Hu.hom ≫ Cvsf.inv ≫ h1.hom) := by
          rw [i1]; simp
      _ = Cup.inv ≫ Hu.hom ≫ Cvsf.inv ≫ h1.hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
          rw [← Fp.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hr12, hr2, Category.id_comp, Category.id_comp] at i2
  have i2' : Crf.hom = h1.inv ≫ Cvsf.hom ≫ Csf.hom ≫ Ff.map Cvs.inv := by
    rw [← cancel_mono (Ff.map Cvs.hom), i2]
    simp only [Category.assoc, ← Ff.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [reassoc_of% i1', i2']
  simp

end CategoryTheory
