/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforwardFst
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforwardSnd
import WeilConjectures.Tactic.TransportExact

/-!
# The exceptional Künneth isomorphism, proper pushforward and the trace

Let `f : T ⟶ X` be a proper morphism of separated `Ω`-schemes of finite type, `q = f × f` and
`M ∈ D(T, Λ)`. The adjoint `Rp₁_!(Lp₁^* K ⊗ Lp₂^* ω_X) ⟶ K` of the exceptional Künneth isomorphism
of `K = Rf_* M`, precomposed with the trace `τ_f : Rf_* ω_T ⟶ ω_X` in the second factor, is the
Künneth map `Π_f`, the composition law of `q ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the
exceptional Künneth isomorphism of `M`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_trace_comp_kunnethAdjoint`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence

/-! ### Abstract assembly -/

/-- Abstract form of the assembly of `map_trace_comp_kunnethAdjoint` from the first factor `hF`,
the naturality `hnat` of the first Künneth map, the second factor `hS`, the factorisation `hkq` of
the Künneth map, the compatibility `hσ` of the identifications `R_! ≅ R_*` with the composition
isomorphisms and the pasting `hcube` of the composition laws. -/
lemma _root_.CategoryTheory.Functor.map_trace_assembly {CP CR CQ CX CT : Type*} [Category CP]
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
lemma _root_.CategoryTheory.Functor.braiding_comp_baseChange_naturality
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

/-- Abstract algebra of the pasting lemma. -/
lemma _root_.CategoryTheory.Iso.paste_aux {C D₁ D₂ : Type*} [Category C] [Category D₁]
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

/-! ### The assembly -/

section Assembly

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {f : T ⟶ X} [IsProper f]

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsProper f] in
/-- The product `f × f` is `(𝟙 × f) ≫ (f × 𝟙)`. -/
lemma prodMapSnd_mapOverBaseRight :
    prodMapSnd a f ≫ pullback.mapOverBaseRight f a a = prodMap a (f ≫ a) rfl := by
  ext <;> simp

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [IsProper f] in
/-- The Künneth map `Rf_* M ⊠ B ⟶ R(f × 𝟙)_*(M ⊠ B)` is natural in `B`. -/
lemma externalProductRightDerivedLowerStarMap_naturality_right
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {B B' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (τ' : B ⟶ B') :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))).map
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map τ') ≫
      externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M B' =
    externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M B ≫
      (R((pullback.mapOverBaseRight f a a)_*[ModuleCat.{u + 1} Λ])).map
        (((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).obj
          ((L((pullback.fst (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).obj M)).map
          ((L((pullback.snd (f ≫ a) a)^*[ModuleCat.{u + 1} Λ])).map τ')) := by
  have htbc : ∀ {B B' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (τ : B ⟶ B'),
      ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map τ)).app _ ≫
        tensorBaseChangeMap (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
          (pullback.fst (f ≫ a) a) (pullback.fst a a) f (isPullback_mapOverBaseRight_fst a a f).w
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj B') M =
      tensorBaseChangeMap (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
          (pullback.fst (f ≫ a) a) (pullback.fst a a) f (isPullback_mapOverBaseRight_fst a a f).w
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj B) M ≫
        (R((pullback.mapOverBaseRight f a a)_*[ModuleCat.{u + 1} Λ])).map
          (((-⊗ᴸ-(pullback (f ≫ a) a)[ModuleCat.{u + 1} Λ]).map
            ((L((pullback.mapOverBaseRight f a a)^*[ModuleCat.{u + 1} Λ])).map
              ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map τ))).app _) := by
    intro B B' τ
    have := tensorBaseChangeMap_naturality (ModuleCat.{u + 1} Λ)
      (pullback.mapOverBaseRight f a a) (pullback.fst (f ≫ a) a) (pullback.fst a a) f
      (isPullback_mapOverBaseRight_fst a a f).w
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map τ) (𝟙 M)
    simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using this
  exact Functor.braiding_comp_baseChange_naturality _ _
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).hom
    (derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback (f ≫ a) a)).hom _ _ _ _
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.mapOverBaseRight f a a)
      (pullback.snd a a) (pullback.snd (f ≫ a) a) (by simp)).inv _ _ _ htbc τ'

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [IsProper f] in
/-- The Künneth map `Π_f` of `f × f` factors through `T ×_s X` as the Künneth maps of `f × 𝟙` and
`𝟙 × f`. -/
lemma prodMapKunnethMap_eq
    (M N : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    prodMapKunnethMap (a := a) (f := f) rfl M N =
      externalProductRightDerivedLowerStarMap (ModuleCat.{u + 1} Λ) a a f M
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N) ≫
        (R((pullback.mapOverBaseRight f a a)_*[ModuleCat.{u + 1} Λ])).map
          (externalProductRightDerivedLowerStarSndMap (ModuleCat.{u + 1} Λ) (f ≫ a) a f M N) ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) (prodMapSnd a f)
          (pullback.mapOverBaseRight f a a) (prodMap a (f ≫ a) rfl)
          prodMapSnd_mapOverBaseRight).hom.app _ := by
  exact externalProductKunnethMap_eq (ModuleCat.{u + 1} Λ) a a f f M N

set_option maxRecDepth 20000 in
/-- Pasting of the composition laws of two squares along a factorisation `q = v ≫ u`. -/
lemma rightDerivedLowerShriekSquareIso_paste {Q R P T X : Scheme.{u}} (v : Q ⟶ R) (u : R ⟶ P)
    (p : P ⟶ X) (s : R ⟶ T) (f : T ⟶ X) (hu : u ≫ p = s ≫ f) {q : Q ⟶ P} {r : Q ⟶ T}
    (hq : v ≫ u = q) (hr : v ≫ s = r) (hqr : q ≫ p = r ≫ f)
    [HasCompactification v] [HasCompactification u] [HasCompactification p]
    [HasCompactification s] [HasCompactification f] [HasCompactification q]
    [HasCompactification r] [HasCompactification (v ≫ u)] [HasCompactification (v ≫ s)]
    [HasCompactification (u ≫ p)] [HasCompactification (s ≫ f)] [HasCompactification (q ≫ p)]
    [HasCompactification (r ≫ f)]
    [QuasiCompact v] [QuasiCompact u] [QuasiCompact p] [QuasiCompact s] [QuasiCompact f]
    [QuasiCompact (v ≫ u)] [QuasiCompact (v ≫ s)] [QuasiCompact (u ≫ p)] [QuasiCompact (s ≫ f)]
    [QuasiCompact (q ≫ p)] [QuasiCompact (r ≫ f)]
    (Z : DerivedCategory (Sheaf Q.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(p)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ v u).inv.app Z ≫
        (rightDerivedLowerShriekCongrIso Λ hq).hom.app Z) ≫
      (rightDerivedLowerShriekSquareIso Λ hqr).hom.app Z =
    (rightDerivedLowerShriekSquareIso Λ hu).hom.app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z) ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCompIso Λ v s).inv.app Z ≫
        (rightDerivedLowerShriekCongrIso Λ hr).hom.app Z) := by
  subst hq hr
  have : HasCompactification (v ≫ s ≫ f) := .of_eq (Category.assoc v s f)
  have : QuasiCompact (v ≫ s ≫ f) := by rw [← Category.assoc]; infer_instance
  have e : v ≫ s ≫ f = (v ≫ s) ≫ f := (Category.assoc v s f).symm
  have i1 := rightDerivedLowerShriekCompIso_congr_assoc_app Λ v u (a'' := p) (a' := s ≫ f)
    (a := (v ≫ s) ≫ f) e hu hqr Z
  have i2 := rightDerivedLowerShriekCompIso_congr_assoc_app Λ v s (a'' := f) (a' := s ≫ f)
    (a := (v ≫ s) ≫ f) e rfl rfl Z
  simp only [rightDerivedLowerShriekSquareIso, rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc]
  exact Iso.paste_aux (R(p)_![ModuleCat.{u + 1} Λ]) (R(f)_![ModuleCat.{u + 1} Λ])
    ((rightDerivedLowerShriekCongrIso Λ hqr).app Z)
    ((rightDerivedLowerShriekCompIso Λ (v ≫ u) p).app Z)
    ((rightDerivedLowerShriekCompIso Λ v u).app Z)
    ((rightDerivedLowerShriekCongrIso Λ e).app Z)
    ((rightDerivedLowerShriekCompIso Λ v (s ≫ f)).app Z)
    ((rightDerivedLowerShriekCongrIso Λ hu).app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z))
    ((rightDerivedLowerShriekCompIso Λ u p).app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z))
    ((rightDerivedLowerShriekCompIso Λ (v ≫ s) f).app Z)
    ((rightDerivedLowerShriekCompIso Λ v s).app Z)
    ((rightDerivedLowerShriekCompIso Λ s f).app ((R(v)_![ModuleCat.{u + 1} Λ]).obj Z))
    ((rightDerivedLowerShriekCongrIso Λ (rfl : (v ≫ s) ≫ f = _)).app Z)
    ((rightDerivedLowerShriekCongrIso Λ (rfl : s ≫ f = _)).app _) rfl rfl i1 i2

end Assembly

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

set_option maxRecDepth 20000 in
/-- **The exceptional Künneth isomorphism and proper pushforward**: the trace `τ_f` in the second
factor followed by the adjoint of the exceptional Künneth isomorphism of `Rf_* M` is the Künneth
map `Π_f`, the composition law of `q ≫ p₁ = p₁ ≫ f` and `Rf_!` of the adjoint of the exceptional
Künneth isomorphism of `M`. -/
theorem map_trace_comp_kunnethAdjoint :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf)) ≫
      kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
        (prodMapKunnethMap hf M (dualizingComplex Λ aT) ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
            (prodMap a aT hf)).inv.app _) ≫
      (rightDerivedLowerShriekSquareIso Λ (prodMap_fst hf)).hom.app _ ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map (kunnethAdjoint aT aT M) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M := by
  subst hf
  have key := Functor.map_trace_assembly _ _ _ _ _ _ _ _ _ _ _
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ (pullback.mapOverBaseRight f a a))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ (prodMapSnd a f))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ (prodMap a (f ≫ a) rfl))
    (rightDerivedLowerShriekSquareIso Λ (pullback.mapOverBaseRight_fst f a a))
    (rightDerivedLowerShriekSquareIso Λ (prodMap_fst rfl))
    (rightDerivedLowerShriekCongrIso Λ prodMapSnd_mapOverBaseRight)
    (rightDerivedLowerShriekCompIso Λ (prodMapSnd a f) (pullback.mapOverBaseRight f a a))
    (rightDerivedLowerStarCompIsoOfComp _ (prodMapSnd a f) (pullback.mapOverBaseRight f a a)
      (prodMap a (f ≫ a) rfl) prodMapSnd_mapOverBaseRight)
    _ _ _ _ _ _ _ _ _ _ _ _
    (kunnethAdjoint_rightDerivedLowerStar M)
    (externalProductRightDerivedLowerStarMap_naturality_right M _)
    (map_trace_comp_kunnethAdjoint_snd M)
    (prodMapKunnethMap_eq M _)
    (rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq Λ _ _ _ _ _)
    (rightDerivedLowerShriekSquareIso_paste _ _ _ _ _ _ _ _ _ _)
  transport_exact key

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
