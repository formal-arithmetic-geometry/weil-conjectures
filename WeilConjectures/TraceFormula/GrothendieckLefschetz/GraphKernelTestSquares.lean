/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.SectionSquareCoherence
import WeilConjectures.Tactic.TransportExact

/-!
# The test map of the pushforward of a graph coefficient, for arbitrary squares

Let `s : X ⟶ P` and `s' : T ⟶ P'` be sections of `p₁ : P ⟶ X` and `p₁' : P' ⟶ T`, with
`h = s ≫ p₂` and `h' = s' ≫ p₂'`, and let `f : T ⟶ X` and `q : P' ⟶ P` be proper with
`f ≫ s = s' ≫ q`, `q ≫ p₁ = p₁' ≫ f` and `q ≫ p₂ = p₂' ≫ f`. This file computes the test map
`Rp₁_!(Rs_! Λ_X ⊗ Lp₂^* Rf_* M) ⟶ Rf_* M` of the pushforward `f_* ψ'` of a coefficient
`ψ' : Lh'^* M ⟶ M` in these terms
(`AlgebraicGeometry.Etale.kernelTest_graphPushforwardCoeff_of_squares`): it is the unit of `f`
and the composition law of the square `f ≫ s = s' ≫ q`, followed by the transport along `f` of
the test map of `ψ'` (`AlgebraicGeometry.Etale.kernelTransportOfSquares`). The test map of the
coefficient of a graph correspondence is computed in
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTestIso_graphOfLeftDerived`.

## Implementation details

The coherence chases are proved over arbitrary categories and functors
(`CategoryTheory.Functor.map_comp_transport_eq_of_squares`,
`CategoryTheory.Functor.comp_eq_of_unit_projection`, ...) and instantiated with `transport_exact`.
Rewriting directly in the derived categories makes the kernel compare objects spelled as
`(F ⋙ G).obj A` and as `G.obj (F.obj A)` inside large terms, which exceeds the heartbeat budget.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

/-- A counit `cnt = F.map μ ≫ ι` with `ι : F ≅ 𝟭` after `F.map l ≫ F.map e ≫ F.map c` is
`ι` followed by `l ≫ e ≫ c ≫ μ`, behind a common prefix `p ≫ q ≫ r`. -/
lemma _root_.CategoryTheory.Functor.comp_map_comp_counit_eq {𝒞 : Type*} [Category 𝒞]
    {F U : 𝒞 ⥤ 𝒞} (ι : F ≅ 𝟭 𝒞) {P Q R A B C N : 𝒞} (p : P ⟶ Q) (q : Q ⟶ R) (r : R ⟶ F.obj A)
    (l : A ⟶ B) (e : B ⟶ C) (c : C ⟶ U.obj N) (μ : U.obj N ⟶ N) (cnt : F.obj (U.obj N) ⟶ N)
    (hcnt : F.map μ ≫ ι.hom.app N = cnt) (ψ : C ⟶ N) (hc : c ≫ μ = ψ) :
    p ≫ q ≫ r ≫ F.map l ≫ F.map e ≫ F.map c ≫ cnt = p ≫ q ≫ r ≫ ι.hom.app A ≫ l ≫ e ≫ ψ := by
  subst hcnt hc
  have := ι.hom.naturality (l ≫ e ≫ c ≫ μ)
  simp only [Functor.id_map, Functor.map_comp, Category.assoc] at this
  rw [this]

namespace CohomologicalCorrespondence

section Graph

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- **The test map of a graph coefficient**: the test-map form of the coefficient `ψ` of the
graph correspondence `(𝟙, h)` is the projection formula of the support `s`, the isomorphism
`Rp₁_! Rs_! ≅ 𝟭`, the unitor, `Ls^* Lp₂^* ≅ Lh^*` and `ψ`. -/
lemma kernelTestIso_graphOfLeftDerived (h : X ⟶ X) (hh : h ≫ a = a)
    (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (graphOfLeftDerived h hh ψ).kernelTestIso.hom ≫
        (R((graphOfLeftDerived h hh ψ).c₁)_![ModuleCat.{u + 1} Λ]).map
          (graphOfLeftDerived h hh ψ).coeff ≫
        (rightDerivedUpperShriekAdjunction Λ (graphOfLeftDerived h hh ψ).c₁).counit.app K =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (projectionIsoApp Λ (graphOfLeftDerived h hh ψ).support _ _).hom ≫
        (rightDerivedLowerShriekSectionIso Λ (graphOfLeftDerived h hh ψ).support
          (pullback.fst a a) (pullback.lift_fst _ _ _)).hom.app _ ≫
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _).hom ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (graphOfLeftDerived h hh ψ).support
          (pullback.snd a a) h (pullback.lift_snd _ _ _).symm).inv.app K ≫ ψ := by
  unfold kernelTestIso
  simp only [rightDerivedLowerShriekSectionIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, NatTrans.comp_app, Category.assoc,
    Functor.map_comp]
  transport_exact Functor.comp_map_comp_counit_eq
    (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X)
    ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
      (projectionIsoApp Λ (graphOfLeftDerived h hh ψ).support (𝟙_ _)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)).hom)
    ((rightDerivedLowerShriekCompIso Λ (graphOfLeftDerived h hh ψ).support
      (pullback.fst a a)).inv.app _)
    ((rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst (graphOfLeftDerived h hh ψ).c₁
      (graphOfLeftDerived h hh ψ).c₂ (graphOfLeftDerived h hh ψ).w)).hom.app _)
    (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _).hom
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (graphOfLeftDerived h hh ψ).support
      (pullback.snd a a) h (pullback.lift_snd _ _ _).symm).inv.app K)
    (graphOfLeftDerived h hh ψ).coeff ((rightDerivedUpperShriekIdIso Λ X).hom.app K)
    ((rightDerivedUpperShriekAdjunction Λ (𝟙 X)).counit.app K)
    (by
      rw [rightDerivedUpperShriekIdIso_eq]
      exact rightDerivedUpperShriekAdjunction_id_counit_app Λ X K)
    ψ (coeff_graphOfLeftDerived_comp h hh ψ)

end Graph

end CohomologicalCorrespondence

/-! ### The transport along arbitrary squares -/

section Transport

variable {X T P P' : Scheme.{u}} (f : T ⟶ X) (q : P' ⟶ P) (p₁ p₂ : P ⟶ X) (p₁' p₂' : P' ⟶ T)
  [IsProper f] [IsProper q] [HasCompactification p₁] [HasCompactification p₁']
  [HasCompactification (q ≫ p₁)] [QuasiCompact (q ≫ p₁)] [HasCompactification (p₁' ≫ f)]
  [QuasiCompact (p₁' ≫ f)]

/-- The transport of a test map along `f`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTransport`), for arbitrary squares
`q ≫ p₁ = p₁' ≫ f` and `q ≫ p₂ = p₂' ≫ f`. -/
noncomputable def kernelTransportOfSquares (wq₁ : q ≫ p₁ = p₁' ≫ f) (wq₂ : q ≫ p₂ = p₂' ≫ f)
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {W : DerivedCategory (Sheaf P'.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (t : (R(p₁')_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(P')[ModuleCat.{u + 1} Λ]).obj W).obj
          ((L((p₂')^*[ModuleCat.{u + 1} Λ])).obj M)) ⟶ M) :
    (R(p₁)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).obj
          ((R((q)_*[ModuleCat.{u + 1} Λ])).obj W)).obj
          ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))) ⟶
      (R((f)_*[ModuleCat.{u + 1} Λ])).obj M :=
  (R(p₁)_![ModuleCat.{u + 1} Λ]).map
      (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) q).inv.app
          W)).app _ ≫
        (projectionIsoApp Λ q W _).hom) ≫
    (rightDerivedLowerShriekSquareIso Λ wq₁).hom.app _ ≫
    (R(f)_![ModuleCat.{u + 1} Λ]).map
      ((R(p₁')_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(P')[ModuleCat.{u + 1} Λ]).obj W).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q p₂' p₂ f wq₂ M)) ≫ t) ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M

end Transport

/-! ### Abstract coherences -/

/-- The coherence of the transport along `f`: for sections `sec`, `sec'`, squares `SqS`, `Sq1`,
projection maps natural in the relevant variables and compatible with `SqS` and the cube of the
sections, the transport of `Pp₁'(projs') ≫ sec' ≫ k` after `TP(Ss u₀ ≫ SqS)` is
`Pp₁(projs) ≫ sec`, followed by `TX(u₀)`, `projf` and `Ff k`, over arbitrary categories. -/
lemma _root_.CategoryTheory.Functor.map_comp_transport_eq_of_squares {CX CT CP CQ : Type*}
    [Category CX] [Category CT] [Category CP] [Category CQ]
    {Pp₁ : CP ⥤ CX} {Pp₁' : CQ ⥤ CT} {Ss : CX ⥤ CP} {Ss' : CT ⥤ CQ} {Qq Qs : CQ ⥤ CP}
    {Ff Fs : CT ⥤ CX} {TX : CX ⥤ CX ⥤ CX} {TT : CT ⥤ CT ⥤ CT} {TP : CP ⥤ CP ⥤ CP}
    {TP' : CQ ⥤ CQ ⥤ CQ} {Lq : CP ⥤ CQ} {Ls : CP ⥤ CX} {Ls' : CQ ⥤ CT} {Lf : CX ⥤ CT}
    (ιf : Ff ≅ Fs) (ιq : Qq ≅ Qs) (SqS : Ff ⋙ Ss ≅ Ss' ⋙ Qq)
    (Sq1 : Qq ⋙ Pp₁ ≅ Pp₁' ⋙ Ff) (sec : Ss ⋙ Pp₁ ≅ 𝟭 CX) (sec' : Ss' ⋙ Pp₁' ≅ 𝟭 CT)
    (projq : ∀ W L, (TP.obj (Qq.obj W)).obj L ⟶ Qq.obj ((TP'.obj W).obj (Lq.obj L)))
    (projs : ∀ A L, (TP.obj (Ss.obj A)).obj L ⟶ Ss.obj ((TX.obj A).obj (Ls.obj L)))
    (projs' : ∀ A L, (TP'.obj (Ss'.obj A)).obj L ⟶ Ss'.obj ((TT.obj A).obj (Ls'.obj L)))
    (projf : ∀ A L, (TX.obj (Ff.obj A)).obj L ⟶ Ff.obj ((TT.obj A).obj (Lf.obj L)))
    (hs : ∀ {A A'} (φ : A ⟶ A') L, (TP.map (Ss.map φ)).app L ≫ projs A' L =
      projs A L ≫ Ss.map ((TX.map φ).app (Ls.obj L)))
    (hs' : ∀ A {L L'} (ψ : L ⟶ L'), (TP'.obj (Ss'.obj A)).map ψ ≫ projs' A L' =
      projs' A L ≫ Ss'.map ((TT.obj A).map (Ls'.map ψ)))
    {oneX : CX} {oneT : CT} {L : CP} {E : CQ} {M : CT} {Z : CT}
    (g₁ : Lf.obj (Ls.obj L) ⟶ Z) (g₂ : Z ⟶ Ls'.obj (Lq.obj L))
    (hsq : (TP.map (SqS.hom.app oneT)).app L ≫ projq (Ss'.obj oneT) L ≫
        Qq.map (projs' oneT (Lq.obj L)) =
      projs (Ff.obj oneT) L ≫ Ss.map (projf oneT (Ls.obj L)) ≫ SqS.hom.app _ ≫
        Qq.map (Ss'.map ((TT.obj oneT).map (g₁ ≫ g₂))))
    (hcube : ∀ B, Pp₁.map (SqS.hom.app B) ≫ Sq1.hom.app (Ss'.obj B) ≫
      Ff.map (sec'.hom.app B) = sec.hom.app (Ff.obj B))
    (u₀ : oneX ⟶ Fs.obj oneT) (bc : Lq.obj L ⟶ E) (k : (TT.obj oneT).obj (Ls'.obj E) ⟶ M) :
    Pp₁.map ((TP.map (Ss.map u₀ ≫ (Functor.whiskerRight ιf.inv Ss ≫ SqS.hom ≫
        Functor.whiskerLeft Ss' ιq.hom).app oneT)).app L) ≫
      (Pp₁.map ((TP.map (ιq.inv.app (Ss'.obj oneT))).app L ≫ projq (Ss'.obj oneT) L) ≫
        Sq1.hom.app _ ≫
        Ff.map (Pp₁'.map ((TP'.obj (Ss'.obj oneT)).map bc) ≫
          (Pp₁'.map (projs' oneT E) ≫ sec'.hom.app _ ≫ k)) ≫ ιf.hom.app M) =
      Pp₁.map (projs oneX L) ≫ sec.hom.app _ ≫
        (TX.map (u₀ ≫ ιf.inv.app oneT)).app (Ls.obj L) ≫ projf oneT (Ls.obj L) ≫
        Ff.map ((TT.obj oneT).map (g₁ ≫ g₂ ≫ Ls'.map bc) ≫ k) ≫ ιf.hom.app M := by
  have hι : Pp₁.map ((TP.map (ιq.hom.app (Ss'.obj oneT))).app L) ≫
      Pp₁.map ((TP.map (ιq.inv.app (Ss'.obj oneT))).app L) = 𝟙 _ := by
    rw [← Pp₁.map_comp, ← NatTrans.comp_app, ← TP.map_comp, Iso.hom_inv_id_app]
    simp
  have h3 := hs' oneT bc
  have h5 := hsq
  have h7 := hcube ((TT.obj oneT).obj (Lf.obj (Ls.obj L)))
  have hs1 := congrArg Pp₁.map (hs u₀ L)
  have hs2 := congrArg Pp₁.map (hs (ιf.inv.app oneT) L)
  simp only [Functor.map_comp, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.assoc, reassoc_of% hι]
  have h3' : Ff.map (Pp₁'.map ((TP'.obj (Ss'.obj oneT)).map bc)) ≫
      Ff.map (Pp₁'.map (projs' oneT E)) = Ff.map (Pp₁'.map (projs' oneT (Lq.obj L))) ≫
        Ff.map (Pp₁'.map (Ss'.map ((TT.obj oneT).map (Ls'.map bc)))) := by
    rw [← Ff.map_comp, ← Pp₁'.map_comp, h3, Pp₁'.map_comp, Ff.map_comp]
  have n1 : ∀ {Y Y'} (x : Y ⟶ Y'), Sq1.hom.app Y ≫ Ff.map (Pp₁'.map x) =
      Pp₁.map (Qq.map x) ≫ Sq1.hom.app Y' := fun x ↦ (Sq1.hom.naturality x).symm
  have n2 : ∀ {Y Y'} (x : Y ⟶ Y'), Ff.map (Pp₁'.map (Ss'.map x)) ≫
      Ff.map (sec'.hom.app Y') = Ff.map (sec'.hom.app Y) ≫ Ff.map x := fun x ↦ by
    rw [← Ff.map_comp, ← Ff.map_comp]
    exact congrArg Ff.map (sec'.hom.naturality x)
  have n3 : ∀ {Y Y'} (x : Y ⟶ Y'), Pp₁.map (Ss.map x) ≫ sec.hom.app Y' =
      sec.hom.app Y ≫ x := fun x ↦ sec.hom.naturality x
  have h5' := congrArg Pp₁.map h5
  simp only [Functor.map_comp] at h5' hs1 hs2
  rw [reassoc_of% h3', reassoc_of% (n1 (projs' oneT (Lq.obj L))), reassoc_of% h5']
  rw [← reassoc_of% (n1 (Ss'.map ((TT.obj oneT).map g₂))),
    ← reassoc_of% (n1 (Ss'.map ((TT.obj oneT).map g₁))),
    reassoc_of% (n2 ((TT.obj oneT).map (Ls'.map bc))), reassoc_of% (n2 ((TT.obj oneT).map g₂)),
    reassoc_of% (n2 ((TT.obj oneT).map g₁)), reassoc_of% h7, reassoc_of% hs2, reassoc_of% hs1,
    reassoc_of% (n3 (projf oneT (Ls.obj L))),
    reassoc_of% (n3 ((TX.map (ιf.inv.app oneT)).app (Ls.obj L))),
    reassoc_of% (n3 ((TX.map u₀).app (Ls.obj L)))]

/-- The assembly of the test map of a pushforward: from `x = η ≫ Fs(g ≫ c)`, a description of
`rhs` through `v ≫ pr`, the projection formula against the unit `hU` and the naturality of the
unitor, `a ≫ b ≫ l ≫ x = rhs`, over arbitrary categories. -/
lemma _root_.CategoryTheory.Functor.comp_eq_of_unit_projection {C D : Type*} [Category C]
    [Category D]
    {Fs Ff : D ⥤ C} (ιf : Ff ⟶ Fs) (TT1 : D ⥤ D) {A₀ A₁ A₂ Y Y' : C} {Z₀ Z₁ Z₂ Z₃ B : D}
    (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (l : A₂ ⟶ Y) (x : Y ⟶ Fs.obj B) (rhs : A₀ ⟶ Fs.obj B)
    (η : Y ⟶ Fs.obj Z₀) (g₁ : Z₀ ⟶ Z₁) (g₂ : Z₁ ⟶ Z₂) (g₃ : Z₂ ⟶ Z₃) (c : Z₃ ⟶ B)
    (lam₀ : TT1.obj Z₀ ≅ Z₀) (lam₃ : TT1.obj Z₃ ≅ Z₃) (v : A₂ ⟶ Y')
    (pr : Y' ⟶ Ff.obj (TT1.obj Z₀))
    (hP : x = η ≫ Fs.map (g₁ ≫ g₂ ≫ g₃ ≫ c))
    (hQ : rhs = a ≫ b ≫ v ≫ pr ≫ Ff.map (TT1.map (g₁ ≫ g₂ ≫ g₃) ≫ lam₃.hom ≫ c) ≫ ιf.app B)
    (hU : ∀ g : TT1.obj Z₀ ⟶ B, v ≫ pr ≫ Ff.map g ≫ ιf.app B = l ≫ η ≫ Fs.map (lam₀.inv ≫ g))
    (hlam : TT1.map (g₁ ≫ g₂ ≫ g₃) ≫ lam₃.hom = lam₀.hom ≫ g₁ ≫ g₂ ≫ g₃) :
    a ≫ b ≫ l ≫ x = rhs := by
  rw [hP, hQ, hU, reassoc_of% hlam, Iso.inv_hom_id_assoc]

/-! ### The pullback part -/

section Pushforward

variable {X T P P' : Scheme.{u}} (f : T ⟶ X) (s : X ⟶ P) (s' : T ⟶ P') (q : P' ⟶ P)
  (p₂ : P ⟶ X) (p₂' : P' ⟶ T) (h : X ⟶ X) (h' : T ⟶ T)

omit [Finite Λ] in
/-- The pushforward coefficient `f_* ψ'` after `Ls^* Lp₂^* ≅ Lh^*` is the unit of `f` at
`Ls^* Lp₂^* Rf_* M`, followed by `Rf_*` of
`Lf^* Ls^* Lp₂^* Rf_* M ≅ Ls'^* Lq^* Lp₂^* Rf_* M ⟶ Ls'^* Lp₂'^* M ≅ Lh'^* M --ψ'--> M`. -/
theorem leftDerivedUpperStarComp_inv_app_comp_graphPushforwardCoeff (wsq : f ≫ s = s' ≫ q)
    (wq₂ : q ≫ p₂ = p₂' ≫ f) (e₂ : h = s ≫ p₂) (e₂' : h' = s' ≫ p₂') (w : h' ≫ f = f ≫ h)
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (ψ' : (L((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s p₂ h e₂).inv.app
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ≫ graphPushforwardCoeff w ψ' =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app
          ((L((s)^*[ModuleCat.{u + 1} Λ])).obj ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))) ≫
        (R((f)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f s).inv.app
              ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ≫
            (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' q (f ≫ s) wsq).hom.app
              ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ≫
            (L((s')^*[ModuleCat.{u + 1} Λ])).map
              (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q p₂' p₂ f wq₂ M) ≫
            (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' p₂' h' e₂').inv.app M ≫ ψ') := by
  have hc := leftDerivedUpperStarComp_graph_coherence (Λ := Λ) f s s' q p₂ p₂' h h' wsq wq₂ e₂
    e₂' w ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
  have hn := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' p₂' h' e₂').inv.naturality
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).counit.app M)
  rw [graphPushforwardCoeff, Adjunction.homEquiv_unit, Category.assoc,
    ← (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit_naturality_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  simp only [tensorBaseChangeCounitApp, Functor.map_comp, Category.assoc]
  simp only [Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc] at hc
  rw [reassoc_of% hn, reassoc_of% hc]

end Pushforward

/-! ### The test map for arbitrary squares -/

section Main

variable {X T P P' : Scheme.{u}} (f : T ⟶ X) (s : X ⟶ P) (s' : T ⟶ P') (q : P' ⟶ P)
  (p₁ p₂ : P ⟶ X) (p₁' p₂' : P' ⟶ T) (h : X ⟶ X) (h' : T ⟶ T)
  [IsProper f] [IsProper q] [HasCompactification s] [HasCompactification s']
  [HasCompactification p₁] [HasCompactification p₁']
  [HasCompactification (s ≫ p₁)] [QuasiCompact (s ≫ p₁)] [HasCompactification (s' ≫ p₁')]
  [QuasiCompact (s' ≫ p₁')] [HasCompactification (f ≫ s)] [QuasiCompact (f ≫ s)]
  [HasCompactification (s' ≫ q)] [QuasiCompact (s' ≫ q)] [HasCompactification (q ≫ p₁)]
  [QuasiCompact (q ≫ p₁)] [HasCompactification (p₁' ≫ f)] [QuasiCompact (p₁' ≫ f)]
  [QuasiCompact s] [QuasiCompact s'] [QuasiCompact p₁] [QuasiCompact p₁']

/-- The transport along `f` of the test map `Rp₁'_!(proj) ≫ sec' ≫ k`, after the composition
law of `f ≫ s = s' ≫ q`, is the projection formula of `s` and `Rp₁_! Rs_! ≅ 𝟭`, followed by
`u₀ ⊗ 𝟙`, the projection formula of `f` and `Rf_!` of `k` and the base change counit. -/
theorem map_comp_kernelTransportOfSquares_eq (e₁ : s ≫ p₁ = 𝟙 X) (e₁' : s' ≫ p₁' = 𝟙 T)
    (wsq : f ≫ s = s' ≫ q) (wq₁ : q ≫ p₁ = p₁' ≫ f) (wq₂ : q ≫ p₂ = p₂' ≫ f)
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (u₀ : 𝟙_ _ ⟶ (R((f)_*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _))
    (k : ((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).obj (𝟙_ _)).obj
      ((L((s')^*[ModuleCat.{u + 1} Λ])).obj ((L((p₂')^*[ModuleCat.{u + 1} Λ])).obj M)) ⟶ M) :
    (R(p₁)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
            ((R(s)_![ModuleCat.{u + 1} Λ]).map u₀ ≫
              (rightDerivedLowerStarLowerShriekSquare Λ wsq).app (𝟙_ _))).app _) ≫
        kernelTransportOfSquares f q p₁ p₂ p₁' p₂' wq₁ wq₂ M
          ((R(p₁')_![ModuleCat.{u + 1} Λ]).map
              (projectionIsoApp Λ s' (𝟙_ _) ((L((p₂')^*[ModuleCat.{u + 1} Λ])).obj M)).hom ≫
            (rightDerivedLowerShriekSectionIso Λ s' p₁' e₁').hom.app _ ≫ k) =
      (R(p₁)_![ModuleCat.{u + 1} Λ]).map (projectionIsoApp Λ s (𝟙_ _)
          ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))).hom ≫
        (rightDerivedLowerShriekSectionIso Λ s p₁ e₁).hom.app _ ≫
        ((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).map (u₀ ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).inv.app
            (𝟙_ _))).app _ ≫
        (projectionIsoApp Λ f (𝟙_ _) ((L((s)^*[ModuleCat.{u + 1} Λ])).obj
          ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)))).hom ≫
        (R(f)_![ModuleCat.{u + 1} Λ]).map
          ((((-⊗ᴸ-(T)[ModuleCat.{u + 1} Λ]).obj (𝟙_ _)).map
            ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f s).inv.app
                ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ≫
              (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' q (f ≫ s) wsq).hom.app
                ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ≫
              (L((s')^*[ModuleCat.{u + 1} Λ])).map
                (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q p₂' p₂ f wq₂ M))) ≫ k) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M := by
  have hsq := projectionIsoApp_rightDerivedLowerShriekSquareIso (Λ := Λ) wsq (𝟙_ _)
    ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
  unfold kernelTransportOfSquares rightDerivedLowerStarLowerShriekSquare
  transport_exact Functor.map_comp_transport_eq_of_squares
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) q)
    (rightDerivedLowerShriekSquareIso Λ wsq) (rightDerivedLowerShriekSquareIso Λ wq₁)
    (rightDerivedLowerShriekSectionIso Λ s p₁ e₁) (rightDerivedLowerShriekSectionIso Λ s' p₁' e₁')
    (fun W L ↦ (projectionIsoApp Λ q W L).hom) (fun A L ↦ (projectionIsoApp Λ s A L).hom)
    (fun A L ↦ (projectionIsoApp Λ s' A L).hom) (fun A L ↦ (projectionIsoApp Λ f A L).hom)
    (fun φ L ↦ by transport_exact projectionIsoApp_hom_naturality_left Λ s φ L)
    (fun A _ _ ψ ↦ by transport_exact projectionIsoApp_hom_naturality_right Λ s' A ψ)
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f s).inv.app
      ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)))
    ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' q (f ≫ s) wsq).hom.app
      ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)))
    (by transport_exact hsq)
    (fun B ↦ rightDerivedLowerShriekSquareIso_sectionIso e₁ e₁' wsq wq₁ B) u₀
    (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q p₂' p₂ f wq₂ M) k

/-- **The test map of the pushforward of a graph coefficient, for arbitrary squares**: for
sections `s`, `s'` of `p₁`, `p₁'` with `h = s ≫ p₂`, `h' = s' ≫ p₂'` and squares
`f ≫ s = s' ≫ q`, `q ≫ p₁ = p₁' ≫ f`, `q ≫ p₂ = p₂' ≫ f`, the test map of `f_* ψ'` is the unit
of `f` and the composition law of `f ≫ s = s' ≫ q`, followed by the transport along `f` of the
test map `t` of `ψ'`. -/
theorem kernelTest_graphPushforwardCoeff_of_squares (e₁ : s ≫ p₁ = 𝟙 X) (e₂ : h = s ≫ p₂)
    (e₁' : s' ≫ p₁' = 𝟙 T) (e₂' : h' = s' ≫ p₂') (wsq : f ≫ s = s' ≫ q)
    (wq₁ : q ≫ p₁ = p₁' ≫ f) (wq₂ : q ≫ p₂ = p₂' ≫ f) (w : h' ≫ f = f ≫ h)
    (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (ψ' : (L((h')^*[ModuleCat.{u + 1} Λ])).obj M ⟶ M)
    (t : (R(p₁')_![ModuleCat.{u + 1} Λ]).obj
      (((-⊗ᴸ-(P')[ModuleCat.{u + 1} Λ]).obj ((R(s')_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _))).obj
        ((L((p₂')^*[ModuleCat.{u + 1} Λ])).obj M)) ⟶ M)
    (ht : t = (R(p₁')_![ModuleCat.{u + 1} Λ]).map
        (projectionIsoApp Λ s' (𝟙_ _) ((L((p₂')^*[ModuleCat.{u + 1} Λ])).obj M)).hom ≫
      (rightDerivedLowerShriekSectionIso Λ s' p₁' e₁').hom.app _ ≫
      (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _).hom ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' p₂' h' e₂').inv.app M ≫ ψ') :
    (R(p₁)_![ModuleCat.{u + 1} Λ]).map (projectionIsoApp Λ s (𝟙_ _)
          ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))).hom ≫
        (rightDerivedLowerShriekSectionIso Λ s p₁ e₁).hom.app _ ≫
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _).hom ≫
        (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s p₂ h e₂).inv.app
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ≫
        graphPushforwardCoeff w ψ' =
      (R(p₁)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).map
            ((R(s)_![ModuleCat.{u + 1} Λ]).map
                ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app (𝟙_ _) ≫
                  (R((f)_*[ModuleCat.{u + 1} Λ])).map
                    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom) ≫
              (rightDerivedLowerStarLowerShriekSquare Λ wsq).app (𝟙_ _))).app _) ≫
        kernelTransportOfSquares f q p₁ p₂ p₁' p₂' wq₁ wq₂ M t := by
  subst ht
  have hP := leftDerivedUpperStarComp_inv_app_comp_graphPushforwardCoeff f s s' q p₂ p₂' h h'
    wsq wq₂ e₂ e₂' w M ψ'
  have hQ := map_comp_kernelTransportOfSquares_eq f s s' q p₁ p₂ p₁' p₂' e₁ e₁' wsq wq₁ wq₂ M
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app (𝟙_ _) ≫
      (R((f)_*[ModuleCat.{u + 1} Λ])).map (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom)
    ((derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _).hom ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' p₂' h' e₂').inv.app M ≫ ψ')
  have hU := fun g ↦ unit_projectionIsoApp_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
    (Λ := Λ) (B := M) f ((L((s)^*[ModuleCat.{u + 1} Λ])).obj ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))) g
  have hlam := (derivedTensorLeftUnitorNatIso (ModuleCat.{u + 1} Λ) T).hom.naturality
  simp only [derivedTensorLeftUnitorNatIso, NatIso.ofComponents_hom_app, Functor.id_map] at hlam
  have key := Functor.comp_eq_of_unit_projection
    (l := (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X ((L((s)^*[ModuleCat.{u + 1} Λ])).obj
      ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)))).hom)
    (lam₀ := derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) T ((L((f)^*[ModuleCat.{u + 1} Λ])).obj
      ((L((s)^*[ModuleCat.{u + 1} Λ])).obj ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)))))
    (hP := hP) (hQ := hQ) (hU := ?hU) (hlam := ?hl)
  · transport_exact key
  case hU =>
    intro g
    have := hU g
    simp only [Category.assoc] at this ⊢
    transport_exact this
  case hl =>
    transport_exact hlam ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f s).inv.app
        ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) s' q (f ≫ s) wsq).hom.app
        ((L((p₂)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ≫
      (L((s')^*[ModuleCat.{u + 1} Λ])).map
        (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) q p₂' p₂ f wq₂ M))

end Main

end AlgebraicGeometry.Etale
