module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforwardSnd
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LowerShriekTrace
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothTensorCompositionEquation
public import WeilConjectures.SixFunctors.Etale.Derived.ProjectionFormulaCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoExchangeCompatible
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekLowerStarExchange
public import WeilConjectures.SixFunctors.Etale.Derived.DualizingComplexSquare
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry
import WeilConjectures.Tactic.TransportExact

@[expose] public section

universe u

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

open Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

section Generic

/-- Compact-support base change along equal morphisms. -/
lemma rightDerivedLowerShriekBaseChangeMap_app_comp_congrIso {P X Y B : Scheme.{u}}
    {p : P ⟶ X} {q q' : P ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B} (sq : IsPullback p q f g)
    (sq' : IsPullback p q' f g) (w : q = q') [HasCompactification f] [HasCompactification q]
    [QuasiCompact q] [HasCompactification q'] [QuasiCompact q']
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeMap Λ sq).app K ≫
        (rightDerivedLowerShriekCongrIso Λ w).hom.app _ =
      (rightDerivedLowerShriekBaseChangeMap Λ sq').app K := by
  subst w
  simp only [rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact Category.comp_id _

/-- The projection formulas of `g` and `r` compose to the projection formula of `p = g ≫ r`. -/
lemma projectionIsoApp_comp_map_projectionMap_congr {Q Y T : Scheme.{u}} (g : Q ⟶ Y)
    (r : Y ⟶ T) (p : Q ⟶ T) (w : g ≫ r = p) (w' : p = g ≫ r)
    [HasCompactification g] [HasCompactification r] [HasCompactification p]
    [HasCompactification (g ≫ r)] [QuasiCompact g] [QuasiCompact (g ≫ r)]
    (K : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (projectionIsoApp Λ r ((R(g)_![ModuleCat.{u + 1} Λ]).obj K) M).hom ≫
        (R(r)_![ModuleCat.{u + 1} Λ]).map
          (((projectionMap (ModuleCat.{u + 1} Λ) g).app K).app
            ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M)) ≫
        (R(r)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g r p w').inv.app M))) ≫
        (rightDerivedLowerShriekCompIso Λ g r).inv.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ w).hom.app _ =
      ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ g r).inv.app K ≫
          (rightDerivedLowerShriekCongrIso Λ w).hom.app K)).app M ≫
        (projectionIsoApp Λ p K M).hom := by
  subst w
  have H := (rightDerivedLowerShriekCompIso_projectionCompCompatible Λ g r).comp K M
  have H' : ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekCompIso Λ g r).hom.app K)).app M ≫
      (projectionIsoApp Λ r ((R(g)_![ModuleCat.{u + 1} Λ]).obj K) M).hom ≫
        (R(r)_![ModuleCat.{u + 1} Λ]).map
          (((projectionMap (ModuleCat.{u + 1} Λ) g).app K).app
            ((L((r)^*[ModuleCat.{u + 1} Λ])).obj M)) =
      (projectionIsoApp Λ (g ≫ r) K M).hom ≫
        (rightDerivedLowerShriekCompIso Λ g r).hom.app _ ≫
        (R(r)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g r).hom.app M))) := by
    transport_exact H
  simp only [rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id]
  have ha : (((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekCompIso Λ g r).inv.app K)).app M ≫
      ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekCompIso Λ g r).hom.app K)).app M) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  have hz : (R(r)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g r).hom.app M))) ≫
      (R(r)_![ModuleCat.{u + 1} Λ]).map ((R(g)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g r (g ≫ r) w').inv.app M))) =
      𝟙 _ := by
    simp only [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rw [← cancel_epi (((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).map
    ((rightDerivedLowerShriekCompIso Λ g r).hom.app K)).app M), reassoc_of% H', reassoc_of% hz,
    Iso.hom_inv_id_app, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact Category.comp_id _

omit [Finite Λ] in
/-- The symmetry and a map in the first factor. -/
lemma braiding_inv_comp_whiskerRight_comp_braiding {Q : Scheme.{u}}
    {Z Z' : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : Z ⟶ Z')
    (K : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (β_ Z K).inv ≫ ((derivedTensor (ModuleCat.{u + 1} Λ) Q).map φ).app K ≫
        ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Q).inv.app K).app Z' =
      ((-⊗ᴸ-(Q)[ModuleCat.{u + 1} Λ]).obj K).map φ := by
  rw [derivedTensorBraiding_inv_app_app]
  dsimp only [derivedTensor, curriedTensor_map_app, curriedTensor_obj_map]
  rw [BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]

end Generic

variable {Ω : Type u} [Field Ω] [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]

/-- The trace of `f` followed by the counit of `a`. -/
lemma map_dualizingComplexTrace_comp_counit :
    (R(a)_![ModuleCat.{u + 1} Λ]).map (dualizingComplexTrace Λ f a rfl) ≫
        (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _) =
      (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).inv.app
            (dualizingComplex Λ (f ≫ a))) ≫
        (rightDerivedLowerShriekCompIso Λ f a).inv.app (dualizingComplex Λ (f ≫ a)) ≫
        (rightDerivedUpperShriekAdjunction Λ (f ≫ a)).counit.app (𝟙_ _) := by
  rw [dualizingComplexTrace_eq_lowerShriekDualizingComplexTrace,
    lowerShriekDualizingComplexTrace_eq_map_comp_counit,
    rightDerivedUpperShriekDualizingComplexIso_inv]
  have key := Functor.map_comp_conjugateEquiv_comp_counit (rightDerivedUpperShriekAdjunction Λ f)
    (rightDerivedUpperShriekAdjunction Λ a) (rightDerivedUpperShriekAdjunction Λ (f ≫ a))
    (rightDerivedLowerShriekCompIso Λ f a) (𝟙_ _)
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).inv.app
            (dualizingComplex Λ (f ≫ a)))
  transport_exact key
/-- The trace in the second factor and compact-support base change. -/
theorem map_trace_comp_baseChange :
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ f a rfl)) ≫
      (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) a).flip
        (dualizingComplex Λ a)).inv ≫
      (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom =
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
          (CommSq.mk (isPullback_map_id_snd (f ≫ a) a f).w.symm)).app
            (dualizingComplex Λ (f ≫ a)) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
          (prodMapSnd a f)).inv.app _) ≫
      (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a)).inv.app _ ≫
      (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f))).hom.app _ ≫
      (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip
        (dualizingComplex Λ (f ≫ a))).inv ≫
      (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ (f ≫ a)).counit.app (𝟙_ _)) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom := by
  have sqf := (isPullback_map_id_snd (f ≫ a) a f).flip
  have sqg := (IsPullback.of_hasPullback (f ≫ a) a).flip
  have sqgf := sqf.paste_vert sqg
  have hcg : (rightDerivedLowerShriekBaseChangeMap Λ sqgf).app (dualizingComplex Λ (f ≫ a)) ≫
      (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f))).hom.app _ =
      (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip
        (dualizingComplex Λ (f ≫ a))).hom := by
    rw [rightDerivedLowerShriekBaseChangeIso_hom]
    transport_exact (rightDerivedLowerShriekBaseChangeMap_app_comp_congrIso sqgf
      (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip (prodMapSnd_fst (a := a) (f := f))
      (dualizingComplex Λ (f ≫ a)))
  have hEx := leftDerivedUpperStar_map_lowerStarIso_inv_comp_rightDerivedLowerShriekBaseChangeMap
    sqf (dualizingComplex Λ (f ≫ a))
  have hpaste := (exchangeCompCompatible_of_paste_vert sqf sqg sqgf).comp
    (dualizingComplex Λ (f ≫ a))
  have htrace := map_dualizingComplexTrace_comp_counit (Λ := Λ) (f := f) (a := a)
  have key := Functor.trace_baseChange_abstract (R((f)_*[ModuleCat.{u + 1} Λ]))
    (R(f)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (R(a)_![ModuleCat.{u + 1} Λ]) (R(f ≫ a)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekCompIso Λ f a) (L((f ≫ a)^*[ModuleCat.{u + 1} Λ]))
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ]))
    (R((prodMapSnd a f)_*[ModuleCat.{u + 1} Λ])) (R(prodMapSnd a f)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (prodMapSnd a f))
    (R(prodMapSnd a f ≫ pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (R(pullback.fst (f ≫ a) (f ≫ a))_![ModuleCat.{u + 1} Λ])
    (L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ]))
    (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a))
    (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f)))
    (fun K ↦ rightDerivedLowerShriekBaseChangeIso Λ sqg K)
    (fun φ ↦ by transport_exact (rightDerivedLowerShriekBaseChangeIso_inv_naturality Λ sqg φ))
    (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip
        (dualizingComplex Λ (f ≫ a)))
    ((rightDerivedLowerShriekBaseChangeMap Λ sqgf).app _) hcg
    ((rightDerivedLowerShriekBaseChangeMap Λ sqf).app _)
    ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sqf.toCommSq).app (dualizingComplex Λ (f ≫ a)))
    (by transport_exact hEx)
    (by transport_exact hpaste)
    (dualizingComplexTrace Λ f a rfl) ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _))
    ((rightDerivedUpperShriekAdjunction Λ (f ≫ a)).counit.app (𝟙_ _))
    (by transport_exact htrace)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom
  transport_exact key
variable (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem map_trace_comp_kunnethAdjoint_snd' :
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).obj
          ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M)).map
          ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map
            (dualizingComplexTrace Λ f a rfl))) ≫
      kunnethAdjoint (f ≫ a) a M =
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ]).map
        (externalProductRightDerivedLowerStarSndMap (ModuleCat.{u + 1} Λ) (f ≫ a) a f M
            (dualizingComplex Λ (f ≫ a)) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (prodMapSnd a f)).inv.app _) ≫
      (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a)).inv.app _ ≫
      (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f))).hom.app _ ≫
      kunnethAdjoint (f ≫ a) (f ≫ a) M := by
  rw [kunnethAdjoint_eq, kunnethAdjoint_eq, externalProductRightDerivedLowerStarSndMap]
  have hA := Functor.map_whisker_comp_braiding_projection_inv
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ])
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) a))
    ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M) M
    (fun K ↦ projectionIsoApp Λ (pullback.fst (f ≫ a) a) K M)
    ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a rfl))
    (projectionIsoApp_inv_naturality_left Λ _ _ M)
    ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) a).flip
            (dualizingComplex Λ a)).inv ≫
          (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom)
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T M).hom
  rw [map_trace_comp_baseChange] at hA
  have hB := Functor.kunnethMap_comp_projection_abstract
    (R(pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (R((prodMapSnd a f)_*[ModuleCat.{u + 1} Λ])) (R(prodMapSnd a f)_![ModuleCat.{u + 1} Λ])
    (R(prodMapSnd a f ≫ pullback.fst (f ≫ a) a)_![ModuleCat.{u + 1} Λ])
    (R(pullback.fst (f ≫ a) (f ≫ a))_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (prodMapSnd a f))
    (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.fst (f ≫ a) a))
    (rightDerivedLowerShriekCongrIso Λ (prodMapSnd_fst (a := a) (f := f)))
    (-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ])
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) a))
    ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
      (CommSq.mk (isPullback_map_id_snd (f ≫ a) a f).w.symm)).app (dualizingComplex Λ (f ≫ a)))
    (fun Z ↦ (β_ ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M) Z).hom)
    (fun Z ↦ by transport_exact (derivedTensorBraiding_inv_app_app _ Z
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M)).symm)
    (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMapSnd a f)).app
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).app
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M))
    (((projectionMap (ModuleCat.{u + 1} Λ) (prodMapSnd a f)).app
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).app
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M))
    (by exact (projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
      (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M)))
    (β_ ((L((prodMapSnd a f)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).inv
    (((derivedTensor (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) (f ≫ a))).map
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
        (pullback.fst (f ≫ a) a) (pullback.fst (f ≫ a) (f ≫ a))
        (prodMapSnd_fst (a := a) (f := f)).symm).inv.app M)).app
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a))))
    (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) (f ≫ a))).inv.app
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).app
      ((L((pullback.fst (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj M))
    (((-⊗ᴸ-(pullback (f ≫ a) (f ≫ a))[ModuleCat.{u + 1} Λ]).obj
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))).map
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
        (pullback.fst (f ≫ a) a) (pullback.fst (f ≫ a) (f ≫ a))
        (prodMapSnd_fst (a := a) (f := f)).symm).inv.app M))
    (by exact (braiding_inv_comp_whiskerRight_comp_braiding
      ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
        (pullback.fst (f ≫ a) a) (pullback.fst (f ≫ a) (f ≫ a))
        (prodMapSnd_fst (a := a) (f := f)).symm).inv.app M)
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a)))))
    (tensorBaseChangeMap (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
      (pullback.snd (f ≫ a) (f ≫ a)) (pullback.snd (f ≫ a) a) f
      (isPullback_map_id_snd (f ≫ a) a f).w
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M) (dualizingComplex Λ (f ≫ a)))
    (by exact (tensorBaseChangeMap_eq_projectionMap (ModuleCat.{u + 1} Λ)
      (prodMapSnd a f) (pullback.snd (f ≫ a) (f ≫ a)) (pullback.snd (f ≫ a) a) f
      (isPullback_map_id_snd (f ≫ a) a f).w
      ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M) (dualizingComplex Λ (f ≫ a))))
    (fun K ↦ projectionIsoApp Λ (pullback.fst (f ≫ a) a) K M)
    (fun φ ↦ projectionIsoApp_inv_naturality_left Λ (pullback.fst (f ≫ a) a) φ M)
    (projectionIsoApp Λ (pullback.fst (f ≫ a) (f ≫ a))
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a))) M)
    (by transport_exact (projectionIsoApp_comp_map_projectionMap_congr (prodMapSnd a f)
      (pullback.fst (f ≫ a) a) (pullback.fst (f ≫ a) (f ≫ a))
      (prodMapSnd_fst (a := a) (f := f)) (prodMapSnd_fst (a := a) (f := f)).symm
      ((L((pullback.snd (f ≫ a) (f ≫ a))^*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ (f ≫ a))) M))
    ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback (f ≫ a) (f ≫ a)).flip
            (dualizingComplex Λ (f ≫ a))).inv ≫
          (L((f ≫ a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ (f ≫ a)).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (f ≫ a)).hom)
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T M).hom
  refine hA.trans ?_
  have hB' := hB.symm
  dsimp only [Functor.flip_obj_obj] at hB' ⊢
  transport_exact hB'

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
