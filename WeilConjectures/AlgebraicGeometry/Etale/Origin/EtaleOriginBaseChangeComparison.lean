/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginDiagonalUnitComparison
public import WeilConjectures.CategoryTheory.Adjunction.MateCube
public import WeilConjectures.CategoryTheory.Monoidal.KernelAdjunctionClass

/-!
# The étale to pro-étale comparison and base change maps

Let `b, a : W ⟶ P` and `q, e : P ⟶ S` with `b ≫ q = a ≫ e` and `e = q`. The étale base change map
`q^* q_* M ⟶ a_* b^* M` (`CategoryTheory.Adjunction.kernelBaseChange` of the isomorphism
`q^* ⋙ a^* ≅ q^* ⋙ b^*`) and the pro-étale constant-ring base change map
`e^* q_* M ⟶ a_* b^* M` are both mates of squares of derived pullbacks. We show that the comparison
`C` from étale to pro-étale constant finite coefficients carries the first to the second, through
the commutations of `C` with derived pullbacks and direct images.

## Main statements

* `AlgebraicGeometry.ProEtale.map_leftDerivedUpperStarCompSquareIso_hom_app`: `C` carries the
  étale square `q^* ⋙ a^* ≅ q^* ⋙ b^*` to the pro-étale one.
* `AlgebraicGeometry.ProEtale.map_kernelBaseChange_comp_pushforward`: `C` carries the étale base
  change map to the pro-étale constant-ring one.

## Implementation details

The coherences are proved for abstract functors and instantiated with `transport_exact`, as in
`WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginDiagonalUnitComparison`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace CategoryTheory

variable {Cs Cp Cw Ps Pp Pw : Type*} [Category* Cs] [Category* Cp] [Category* Cw] [Category* Ps]
  [Category* Pp] [Category* Pw] {CS : Cs ⥤ Ps} {CP : Cp ⥤ Pp} {CW : Cw ⥤ Pw}
  {lq : Cs ⥤ Cp} {la lb : Cp ⥤ Cw} {lA lB : Cs ⥤ Cw}
  {pq : Ps ⥤ Pp} {pa pb : Pp ⥤ Pw} {pA pB : Ps ⥤ Pw}

/-- Let `C` be compatible with composition isomorphisms `(aq)^* ≅ q^* ⋙ a^*` and
`(bq)^* ≅ q^* ⋙ b^*` on both sides, and with transports `(aq)^* ≅ (bq)^*`. Then `C` carries the
square `q^* ⋙ a^* ≅ (aq)^* ≅ (bq)^* ≅ q^* ⋙ b^*` to the corresponding square. -/
theorem CompCoherence.map_squareIso_hom_app {eA : lA ≅ lq ⋙ la} {eB : lB ≅ lq ⋙ lb}
    {cA : pq ⋙ pa ≅ pA} {cB : pq ⋙ pb ≅ pB} {φq : lq ⋙ CP ≅ CS ⋙ pq} {φa : la ⋙ CW ≅ CP ⋙ pa}
    {φb : lb ⋙ CW ≅ CP ⋙ pb} {φA : lA ⋙ CW ≅ CS ⋙ pA} {φB : lB ⋙ CW ≅ CS ⋙ pB}
    (tE : lA ≅ lB) (tP : pA ≅ pB)
    (hA : CompCoherence eA cA.symm φq φa φA) (hB : CompCoherence eB cB.symm φq φb φB)
    (ht : ∀ V, φA.hom.app V ≫ tP.hom.app (CS.obj V) = CW.map (tE.hom.app V) ≫ φB.hom.app V)
    (V : Cs) :
    pa.map (φq.inv.app V) ≫ φa.inv.app (lq.obj V) ≫
        CW.map ((eA.symm ≪≫ tE ≪≫ eB).hom.app V) =
      (cA ≪≫ tP ≪≫ cB.symm).hom.app (CS.obj V) ≫ pb.map (φq.inv.app V) ≫
        φb.inv.app (lq.obj V) := by
  have e₁ := hA V
  have e₂ := hB V
  dsimp at e₁ e₂
  have e₁' : pa.map (φq.inv.app V) ≫ φa.inv.app (lq.obj V) ≫ CW.map (eA.inv.app V) =
      cA.hom.app (CS.obj V) ≫ φA.inv.app V := by
    rw [← cancel_mono (φA.hom.app V ≫ cA.inv.app (CS.obj V))]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [e₁, ← CW.map_comp_assoc, Iso.inv_hom_id_app]
    simp [← pa.map_comp]
  have e₂' : φB.inv.app V ≫ CW.map (eB.hom.app V) = cB.inv.app (CS.obj V) ≫
      pb.map (φq.inv.app V) ≫ φb.inv.app (lq.obj V) := by
    rw [← cancel_epi (φB.hom.app V), Iso.hom_inv_id_app_assoc, reassoc_of% e₂]
    simp
  have ht' : φA.inv.app V ≫ CW.map (tE.hom.app V) =
      tP.hom.app (CS.obj V) ≫ φB.inv.app V := by
    rw [← cancel_epi (φA.hom.app V), Iso.hom_inv_id_app_assoc, reassoc_of% (ht V),
      Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp]
  rw [reassoc_of% e₁', reassoc_of% ht', e₂']
  simp only [Category.assoc]

end CategoryTheory

namespace CategoryTheory.Adjunction

variable {DY DX DX' EY EX EX' : Type*} [Category* DY] [Category* DX] [Category* DX']
  [Category* EY] [Category* EX] [Category* EX']
  {Lf : DY ⥤ DX} {Rf : DX ⥤ DY} {Lf' : DX ⥤ DX'} {Rf' : DX' ⥤ DX}
  {Mf : EY ⥤ EX} {Sf : EX ⥤ EY} {Mf' : EX ⥤ EX'} {Sf' : EX' ⥤ EX}

/-- **Cubes of kernel base change maps.** The cube of mates `CategoryTheory.mateEquiv_app_cube`,
for the base change map `CategoryTheory.Adjunction.kernelBaseChange` of a square
`F ⋙ A ≅ F ⋙ B`. -/
lemma kernelBaseChange_cube (af : Lf ⊣ Rf) (af' : Lf' ⊣ Rf') (bf : Mf ⊣ Sf) (bf' : Mf' ⊣ Sf')
    {Hr : DX ⥤ DX'} {Gs : EY ⥤ EX} {Hs : EX ⥤ EX'} {PY : DY ⥤ EY} {PX : DX ⥤ EX}
    {PX' : DX' ⥤ EX'} (σr : Lf ⋙ Lf' ≅ Lf ⋙ Hr) (σs : Gs ⋙ Mf' ⟶ Mf ⋙ Hs)
    (αf : PY ⋙ Mf ⟶ Lf ⋙ PX) (αf' : PX ⋙ Mf' ⟶ Lf' ⋙ PX') (αg : PY ⋙ Gs ⟶ Lf ⋙ PX)
    (αg' : PX ⋙ Hs ⟶ Hr ⋙ PX')
    (h : ∀ M, Mf'.map (αg.app M) ≫ αf'.app (Lf.obj M) ≫ PX'.map (σr.hom.app M) =
      σs.app (PY.obj M) ≫ Hs.map (αf.app M) ≫ αg'.app (Lf.obj M)) (K : DX) :
    αg.app (Rf.obj K) ≫ PX.map (kernelBaseChange af af' σr K) ≫
        (mateEquiv af' bf' αf').app (Hr.obj K) =
      Gs.map ((mateEquiv af bf αf).app K) ≫ (mateEquiv bf bf' σs).app (PX.obj K) ≫
        Sf'.map (αg'.app K) := by
  rw [kernelBaseChange_eq_mateEquiv_app]
  exact mateEquiv_app_cube af af' bf bf' _ σs αf αf' αg αg' h K

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] [Finite A] {S P W : Scheme.{u}} (q e : P ⟶ S) (he : e = q)
  (b a : W ⟶ P) (w : b ≫ q = a ≫ e)

set_option hygiene false in
/-- The étale coefficient category of finite `A`-modules. -/
local notation "𝐌" => ModuleCat.{u + 1} (ULift.{u + 1, u} A)

/-- The comparison `C` carries the étale square `q^* ⋙ a^* ≅ q^* ⋙ b^*` of derived pullbacks to the
pro-étale constant-ring square `e^* ⋙ a^* ≅ (ae)^* = (bq)^* ≅ q^* ⋙ b^*`, through the
commutations of `C` with derived pullbacks. -/
theorem map_leftDerivedUpperStarCompSquareIso_hom_app
    (M : FiniteCoefficientEtaleDerivedCategory S (ULift.{u + 1, u} A)) :
    (proEtaleConstantRingDerivedPullback A a).map
        ((Functor.whiskerLeft (finiteCoefficientIntrinsicDerivedComparison S A)
          (eqToHom (congrArg (proEtaleConstantRingDerivedPullback A) he)) ≫
          (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv).app M) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A a).inv.app
        ((L(Etale.upperStar 𝐌 q)).obj M) ≫
      (finiteCoefficientIntrinsicDerivedComparison W A).map
        ((Etale.leftDerivedUpperStarCompSquareIso 𝐌 a b q (b ≫ q) (w.trans (by rw [he]))
          rfl).hom.app M) =
    (TwoSquare.mk (proEtaleConstantRingDerivedPullback A e)
        (proEtaleConstantRingDerivedPullback A q) (proEtaleConstantRingDerivedPullback A a)
        (proEtaleConstantRingDerivedPullback A b)
        (proEtaleConstantRingPullbackComposition a e A ≪≫
          eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) w.symm) ≪≫
          (proEtaleConstantRingPullbackComposition b q A).symm).hom).app
        ((finiteCoefficientIntrinsicDerivedComparison S A).obj M) ≫
      (proEtaleConstantRingDerivedPullback A b).map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv.app M) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b).inv.app
        ((L(Etale.upperStar 𝐌 q)).obj M) := by
  subst he
  have ht := fun V ↦ finiteCoefficientIntrinsicDerivedComparisonPullbackIso_hom_app_eqToIso A
    w.symm V
  have key := CompCoherence.map_squareIso_hom_app
    (eqToIso (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) w.symm))
    (eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) w.symm))
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence A a e)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence A b e)
    (fun V ↦ by transport_exact ht V) M
  have h₁ := Etale.leftDerivedUpperStarComp_hom_app_congr 𝐌 a e w (w.trans rfl) rfl M
  have h₂ : (Etale.leftDerivedUpperStarComp 𝐌 a e (b ≫ e) (w.trans rfl)).inv.app M =
      (Etale.leftDerivedUpperStarComp 𝐌 a e).inv.app M ≫
        eqToHom (congrArg (fun k ↦ (L(Etale.upperStar 𝐌 k)).obj M) w.symm) := by
    rw [← cancel_epi ((Etale.leftDerivedUpperStarComp 𝐌 a e (b ≫ e) (w.trans rfl)).hom.app M),
      Iso.hom_inv_id_app, h₁]
    simp
  have hsq : (Etale.leftDerivedUpperStarCompSquareIso 𝐌 a b e (b ≫ e) (w.trans rfl) rfl).hom.app M =
      ((Etale.leftDerivedUpperStarComp 𝐌 a e).symm ≪≫
        eqToIso (congrArg (fun k ↦ L(Etale.upperStar 𝐌 k)) w.symm) ≪≫
        Etale.leftDerivedUpperStarComp 𝐌 b e).hom.app M := by
    rw [Etale.leftDerivedUpperStarCompSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      h₂, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, NatTrans.comp_app,
      eqToIso.hom, eqToHom_app, Category.assoc]
  simp only [eqToHom_refl, Functor.whiskerLeft_id', Category.id_comp]
  rw [hsq]
  transport_exact key

/-- **The comparison `C` carries the étale base change map to the pro-étale one.** For a
commutative square `b ≫ q = a ≫ e` with `e = q`, the comparison `C` carries the étale base change
map `q^* q_* M ⟶ a_* b^* M` to the pro-étale constant-ring base change map
`e^* q_* (C M) ⟶ a_* b^* (C M)`, through the commutations of `C` with derived pullbacks and direct
images. -/
theorem map_kernelBaseChange_comp_pushforward
    (M : FiniteCoefficientEtaleDerivedCategory P (ULift.{u + 1, u} A)) :
    (Functor.whiskerLeft (finiteCoefficientIntrinsicDerivedComparison S A)
        (eqToHom (congrArg (proEtaleConstantRingDerivedPullback A) he)) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv).app
        ((Etale.lowerStar 𝐌 q).rightDerivedFunctor.obj M) ≫
      (finiteCoefficientIntrinsicDerivedComparison P A).map
        (Adjunction.kernelBaseChange (Etale.derivedUpperStarLowerStarAdjunction 𝐌 q)
          (Etale.derivedUpperStarLowerStarAdjunction 𝐌 a)
          (Etale.leftDerivedUpperStarCompSquareIso 𝐌 a b q (b ≫ q) (w.trans (by rw [he])) rfl)
          M) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPushforward A a).app
        ((L(Etale.upperStar 𝐌 b)).obj M) =
    (proEtaleConstantRingDerivedPullback A e).map
        ((finiteCoefficientIntrinsicDerivedComparisonPushforward A q).app M) ≫
      (mateEquiv (proEtaleConstantRingAdjunction A q).mapDerivedCategoryRightDerivedAdjunction
        (proEtaleConstantRingAdjunction A a).mapDerivedCategoryRightDerivedAdjunction
        (TwoSquare.mk (proEtaleConstantRingDerivedPullback A e)
          (proEtaleConstantRingDerivedPullback A q) (proEtaleConstantRingDerivedPullback A a)
          (proEtaleConstantRingDerivedPullback A b)
          (proEtaleConstantRingPullbackComposition a e A ≪≫
            eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) w.symm) ≪≫
            (proEtaleConstantRingPullbackComposition b q A).symm).hom)).app
        ((finiteCoefficientIntrinsicDerivedComparison P A).obj M) ≫
      (proEtaleConstantRingPushforward A a).rightDerivedFunctor.map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b).inv.app M) := by
  have key := Adjunction.kernelBaseChange_cube
    (Etale.derivedUpperStarLowerStarAdjunction 𝐌 q) (Etale.derivedUpperStarLowerStarAdjunction 𝐌 a)
    (proEtaleConstantRingAdjunction A q).mapDerivedCategoryRightDerivedAdjunction
    (proEtaleConstantRingAdjunction A a).mapDerivedCategoryRightDerivedAdjunction
    (Etale.leftDerivedUpperStarCompSquareIso 𝐌 a b q (b ≫ q) (w.trans (by rw [he])) rfl)
    (TwoSquare.mk (proEtaleConstantRingDerivedPullback A e)
      (proEtaleConstantRingDerivedPullback A q) (proEtaleConstantRingDerivedPullback A a)
      (proEtaleConstantRingDerivedPullback A b)
      (proEtaleConstantRingPullbackComposition a e A ≪≫
        eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback A k) w.symm) ≪≫
        (proEtaleConstantRingPullbackComposition b q A).symm).hom)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A a).inv
    (Functor.whiskerLeft (finiteCoefficientIntrinsicDerivedComparison S A)
        (eqToHom (congrArg (proEtaleConstantRingDerivedPullback A) he)) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q).inv)
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A b).inv
    (fun V ↦ by transport_exact map_leftDerivedUpperStarCompSquareIso_hom_app A q e he b a w V) M
  transport_exact key

end AlgebraicGeometry.ProEtale
