/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SmoothPurity.QbarCompactSupportExchangeModel
import all WeilConjectures.AlgebraicGeometry.Ringed.RingedOpenScalarLimitCoherence
import all WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenExchangeTransport
import all WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenExtensionZeroExchange
import all WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedExchangeCoherence
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcCompletedPullbackActualSupplement
import WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarAmbientOperations
import WeilConjectures.AlgebraicGeometry.Pbc.PbcIntrinsicTowerComplete
import WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarCompletedExchange
import WeilConjectures.AlgebraicGeometry.Cbc.CbcOrdinaryOpenExchangeMate

/-! # The open factor of the completed coefficient square

Completed open exchange respects the scalar comparisons of finite coefficient extensions.

## Main statements

- `AlgebraicGeometry.Scheme.cbcOrdinaryOpenCoefficientSquare`: the ordinary open square.
- `AlgebraicGeometry.Scheme.cbcOpenCoefficientSquare`: the completed open square.

## Implementation details

The completed square is reduced to the ordinary one by the reflection property of the
ordinary-to-completed comparison, finite scalar extension preserving quotient-tower complete
objects. The ordinary square follows from mate calculus, since the ordinary open exchange is
inverse to the mate of the pullback square (`cbcDatumOrdinaryExchange_comp_mate`) and the
scalar comparisons form a cube with the pullback squares. The exchange hypotheses of the mate
lemmas are equations of whole natural transformations: equating components of mates whose
implicit category instances come from different elaborations makes kernel checking unfold the
mates.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u w
open CategoryTheory

namespace CategoryTheory.Adjunction

/-- A scalar comparison of two adjunction squares: the exchange maps inverse to the mates of
two pullback squares are compatible with comparisons of the four functors, provided those
comparisons form a cube with the pullback squares. -/
theorem mateEquiv_scalar_square
    {AU AU' AZ AZ' BU BU' BZ BZ' : Type*} [Category AU] [Category AU'] [Category AZ]
    [Category AZ'] [Category BU] [Category BU'] [Category BZ] [Category BZ']
    {JE : AU ⥤ AZ} {RE : AZ ⥤ AU} (adjE : JE ⊣ RE)
    {JE' : AU' ⥤ AZ'} {RE' : AZ' ⥤ AU'} (adjE' : JE' ⊣ RE')
    {JF : BU ⥤ BZ} {RF : BZ ⥤ BU} (adjF : JF ⊣ RF)
    {JF' : BU' ⥤ BZ'} {RF' : BZ' ⥤ BU'} (adjF' : JF' ⊣ RF')
    {GE : AZ ⥤ AZ'} {GuE : AU ⥤ AU'} {GF : BZ ⥤ BZ'} {GuF : BU ⥤ BU'}
    {TU : AU ⥤ BU} {TU' : AU' ⥤ BU'} {TZ : AZ ⥤ BZ} {TZ' : AZ' ⥤ BZ'}
    (σg : TZ ⋙ GF ≅ GE ⋙ TZ') (σgu : TU ⋙ GuF ≅ GuE ⋙ TU')
    (σj : TZ ⋙ RF ≅ RE ⋙ TU) (σj' : TZ' ⋙ RF' ≅ RE' ⋙ TU')
    (SE : RE ⋙ GuE ≅ GE ⋙ RE') (SF : RF ⋙ GuF ≅ GF ⋙ RF')
    (exE : JE ⋙ GE ⟶ GuE ⋙ JE') (exF : JF ⋙ GF ⟶ GuF ⋙ JF')
    (hE : (mateEquiv adjE adjE').symm SE.hom ≫ exE = 𝟙 _)
    (hF : exF ≫ (mateEquiv adjF adjF').symm SF.hom = 𝟙 _)
    (hC : ∀ M, σgu.hom.app (RE.obj M) ≫ TU'.map (SE.hom.app M) ≫ σj'.inv.app (GE.obj M) =
      GuF.map (σj.inv.app M) ≫ SF.hom.app (TZ.obj M) ≫ RF'.map (σg.hom.app M))
    (K : AU) :
    exF.app (TU.obj K) ≫ JF'.map (σgu.hom.app K) ≫
        ((mateEquiv adjE' adjF').symm σj'.inv).app (GuE.obj K) =
      GF.map (((mateEquiv adjE adjF).symm σj.inv).app K) ≫ σg.hom.app (JE.obj K) ≫
        TZ'.map (exE.app K) := by
  have hE' (K : AU) : ((mateEquiv adjE adjE').symm SE.hom).app K ≫ exE.app K = 𝟙 _ := by
    simpa using NatTrans.congr_app hE K
  have hF' (K : BU) : exF.app K ≫ ((mateEquiv adjF adjF').symm SF.hom).app K = 𝟙 _ := by
    simpa using NatTrans.congr_app hF K
  have core : JF'.map (σgu.hom.app K) ≫
      ((mateEquiv adjE' adjF').symm σj'.inv).app (GuE.obj K) ≫
        TZ'.map (((mateEquiv adjE adjE').symm SE.hom).app K) =
      ((mateEquiv adjF adjF').symm SF.hom).app (TU.obj K) ≫
        GF.map (((mateEquiv adjE adjF).symm σj.inv).app K) ≫ σg.hom.app (JE.obj K) := by
    apply (adjF'.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    have h1 := adjF'.unit.naturality (σgu.hom.app K)
    have h2 := unit_mateEquiv_symm adjE' adjF' σj'.inv (GuE.obj K)
    have h3 := σj'.inv.naturality (((mateEquiv adjE adjE').symm SE.hom).app K)
    have h4 := unit_mateEquiv_symm adjE adjE' SE.hom K
    have h5 := σgu.hom.naturality (adjE.unit.app K)
    have h6 := unit_mateEquiv_symm adjF adjF' SF.hom (TU.obj K)
    have h7 := SF.hom.naturality (((mateEquiv adjE adjF).symm σj.inv).app K)
    have h8 := unit_mateEquiv_symm adjE adjF σj.inv K
    simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h3 h5 h7
    dsimp only [Functor.id_obj] at h2 h4 h6 h8
    dsimp only [Functor.comp_obj]
    rw [← reassoc_of% h1, ← reassoc_of% h2, ← h3, ← TU'.map_comp_assoc, ← h4,
      TU'.map_comp, Category.assoc, ← reassoc_of% h5, hC, ← reassoc_of% h6, ← reassoc_of% h7,
      ← GuF.map_comp_assoc, h8, GuF.map_comp]
    simp only [Category.assoc]
  calc _ = exF.app (TU.obj K) ≫ (JF'.map (σgu.hom.app K) ≫
        ((mateEquiv adjE' adjF').symm σj'.inv).app (GuE.obj K) ≫
          TZ'.map (((mateEquiv adjE adjE').symm SE.hom).app K)) ≫ TZ'.map (exE.app K) := by
        rw [Category.assoc, Category.assoc, ← TZ'.map_comp, hE' K]
        simp
    _ = _ := by
        rw [core]
        simp only [Category.assoc]
        rw [reassoc_of% (hF' (TU.obj K))]

/-- The scalar square of `mateEquiv_scalar_square`, with the comparisons and pullback squares
transported from a cube of comparisons for other presentations of the pullback functors. -/
theorem mateEquiv_scalar_square_of_cube
    {AU AU' AZ AZ' BU BU' BZ BZ' : Type*} [Category AU] [Category AU'] [Category AZ]
    [Category AZ'] [Category BU] [Category BU'] [Category BZ] [Category BZ']
    {JE : AU ⥤ AZ} {RE : AZ ⥤ AU} (adjE : JE ⊣ RE)
    {JE' : AU' ⥤ AZ'} {RE' : AZ' ⥤ AU'} (adjE' : JE' ⊣ RE')
    {JF : BU ⥤ BZ} {RF : BZ ⥤ BU} (adjF : JF ⊣ RF)
    {JF' : BU' ⥤ BZ'} {RF' : BZ' ⥤ BU'} (adjF' : JF' ⊣ RF')
    {GE : AZ ⥤ AZ'} {GuE : AU ⥤ AU'} {GF : BZ ⥤ BZ'} {GuF : BU ⥤ BU'}
    {TU : AU ⥤ BU} {TU' : AU' ⥤ BU'} {TZ : AZ ⥤ BZ} {TZ' : AZ' ⥤ BZ'}
    {aEj : AZ ⥤ AU} {aEgu : AU ⥤ AU'} {aEg : AZ ⥤ AZ'} {aEj' : AZ' ⥤ AU'}
    {aFj : BZ ⥤ BU} {aFgu : BU ⥤ BU'} {aFg : BZ ⥤ BZ'} {aFj' : BZ' ⥤ BU'}
    (τEj : aEj ≅ RE) (τEgu : aEgu ≅ GuE) (τEg : aEg ≅ GE) (τEj' : aEj' ≅ RE')
    (τFj : aFj ≅ RF) (τFgu : aFgu ≅ GuF) (τFg : aFg ≅ GF) (τFj' : aFj' ≅ RF')
    (σ'g : TZ ⋙ aFg ≅ aEg ⋙ TZ') (σ'gu : TU ⋙ aFgu ≅ aEgu ⋙ TU')
    (σ'j : TZ ⋙ aFj ≅ aEj ⋙ TU) (σ'j' : TZ' ⋙ aFj' ≅ aEj' ⋙ TU')
    (PE : aEg ⋙ aEj' ≅ aEj ⋙ aEgu) (PF : aFg ⋙ aFj' ≅ aFj ⋙ aFgu)
    (hcube : Functor.whiskerLeft _ σ'j'.hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight PE.hom _ ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _ σ'gu.inv ≫ (Functor.associator _ _ _).inv =
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight σ'g.inv _ ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ PF.hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight σ'j.hom _ ≫
        (Functor.associator _ _ _).hom)
    (σg : TZ ⋙ GF ≅ GE ⋙ TZ') (σgu : TU ⋙ GuF ≅ GuE ⋙ TU')
    (σj : TZ ⋙ RF ≅ RE ⋙ TU) (σj' : TZ' ⋙ RF' ≅ RE' ⋙ TU')
    (hσg : σg = Functor.isoWhiskerLeft _ τFg.symm ≪≫ σ'g ≪≫
      Functor.isoWhiskerRight τEg _)
    (hσgu : σgu = Functor.isoWhiskerLeft _ τFgu.symm ≪≫ σ'gu ≪≫
      Functor.isoWhiskerRight τEgu _)
    (hσj : σj = Functor.isoWhiskerLeft _ τFj.symm ≪≫ σ'j ≪≫
      Functor.isoWhiskerRight τEj _)
    (hσj' : σj' = Functor.isoWhiskerLeft _ τFj'.symm ≪≫ σ'j' ≪≫
      Functor.isoWhiskerRight τEj' _)
    (SE : RE ⋙ GuE ≅ GE ⋙ RE') (SF : RF ⋙ GuF ≅ GF ⋙ RF')
    (hSE : SE = Functor.isoWhiskerRight τEj.symm _ ≪≫
      Functor.isoWhiskerLeft _ τEgu.symm ≪≫ PE.symm ≪≫
      Functor.isoWhiskerRight τEg _ ≪≫
      Functor.isoWhiskerLeft _ τEj')
    (hSF : SF = Functor.isoWhiskerRight τFj.symm _ ≪≫
      Functor.isoWhiskerLeft _ τFgu.symm ≪≫ PF.symm ≪≫
      Functor.isoWhiskerRight τFg _ ≪≫
      Functor.isoWhiskerLeft _ τFj')
    (exE : JE ⋙ GE ⟶ GuE ⋙ JE') (exF : JF ⋙ GF ⟶ GuF ⋙ JF')
    (hE : (mateEquiv adjE adjE').symm SE.hom ≫ exE = 𝟙 _)
    (hF : exF ≫ (mateEquiv adjF adjF').symm SF.hom = 𝟙 _)
    (K : AU) :
    exF.app (TU.obj K) ≫ JF'.map (σgu.hom.app K) ≫
        ((mateEquiv adjE' adjF').symm σj'.inv).app (GuE.obj K) =
      GF.map (((mateEquiv adjE adjF).symm σj.inv).app K) ≫ σg.hom.app (JE.obj K) ≫
        TZ'.map (exE.app K) := by
  refine mateEquiv_scalar_square adjE adjE' adjF adjF' σg σgu σj σj' SE SF exE exF hE hF
    (fun M ↦ ?_) K
  subst hσg hσgu hσj hσj' hSE hSF
  have h := NatTrans.congr_app hcube M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id, Functor.comp_obj] at h
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.map_comp, Category.assoc]
  have hb : σ'gu.hom.app (aEj.obj M) ≫ TU'.map (PE.inv.app M) ≫ σ'j'.inv.app (aEg.obj M) =
      aFgu.map (σ'j.inv.app M) ≫ PF.inv.app (TZ.obj M) ≫ aFj'.map (σ'g.hom.app M) := by
    rw [← cancel_epi (σ'j'.hom.app (aEg.obj M) ≫ TU'.map (PE.hom.app M) ≫
      σ'gu.inv.app (aEj.obj M))]
    conv_rhs => rw [h]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app]
    simp
  have n1 := τEgu.hom.naturality (τEj.inv.app M)
  have n2 := σ'gu.hom.naturality (τEj.inv.app M)
  have n3 := σ'j'.inv.naturality (τEg.hom.app M)
  have n4 := τFgu.inv.naturality (TU.map (τEj.inv.app M))
  have n5 := τFgu.inv.naturality (σ'j.inv.app M)
  have n6 := τFj'.hom.naturality (τFg.hom.app (TZ.obj M))
  have n7 := τFj'.hom.naturality (σ'g.hom.app M ≫ TZ'.map (τEg.hom.app M))
  simp only [Functor.comp_obj, Functor.comp_map] at n1 n2 n3 n4 n5 n6 n7
  rw [← TU'.map_comp_assoc (τEj'.hom.app _), Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← TU'.map_comp_assoc (τEgu.hom.app _), ← TU'.map_comp_assoc, Category.assoc,
    ← reassoc_of% n1, Iso.hom_inv_id_app, Category.comp_id, ← reassoc_of% n2,
    reassoc_of% n3, ← reassoc_of% n4, reassoc_of% hb]
  rw [← GuF.map_comp_assoc (τFj.hom.app _), Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [reassoc_of% n5, reassoc_of% n6, ← RF'.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← RF'.map_comp, ← n7]
  simp only [Functor.map_comp, Category.assoc]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Scheme

section CompletedExchangeUnit

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
  {U U' Z Z' : Scheme.{u}} {j : U ⟶ Z} {j' : U' ⟶ Z'} {g : Z' ⟶ Z} {gu : U' ⟶ U}

/-- The completed open exchange on `d.completedPull` is compatible with the ordinary open
exchange and the ordinary-to-completed comparisons. -/
theorem cbcDatumCompletedExchange_ordinaryToCompleted
    (sq : OpenImmersionSquare gu j' j g) [QuasiCompact j]
    (r : ℕ) (a : Fin r → A) (ha : Ideal.span (Set.range a) = d.ideal)
    (K : d.derived U) (hK : cbcCompleteProperty d U r a ha K) :
    d.ordinaryToCompleted g ((cbcDerivedOpenShriek d j sq.isOpenImmersion).obj K) ≫
        (cbcDatumCompletedExchange d sq r a ha).app ⟨K, hK⟩ =
      (cbcDatumOrdinaryExchange d sq).app K ≫
        (cbcDerivedOpenShriek d j' sq.isOpenImmersion').map (d.ordinaryToCompleted gu K) := by
  have hβ := (cbcCompletedExchange_exists d sq r a ha).exists.choose_spec ⟨K, hK⟩
  have hg := cbcDatumCompletedTransport_unit d g
    ((cbcDerivedOpenShriek d j sq.isOpenImmersion).obj K)
  have hgu := cbcDatumCompletedTransport_unit d gu K
  rw [← cancel_epi ((cbcDatumOrdinaryTransport d g).hom.app
    ((cbcDerivedOpenShriek d j sq.isOpenImmersion).obj K)), ← reassoc_of% hg]
  dsimp only [cbcDatumCompletedExchange, cbcDatumOrdinaryExchange, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_obj, ObjectProperty.ι_obj]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp, ← hgu, Functor.map_comp]
  have hβ' := reassoc_of% hβ
  exact hβ' _

end CompletedExchangeUnit

/-- Finite scalar extension carries quotient-tower complete objects to quotient-tower
complete objects. -/
theorem pbcEmbeddingAmbientTensor_towerComplete (l : ℕ) [Fact l.Prime]
    (E F : Type u) [Field E] [Field F] [Algebra ℚ_[l] E] [Algebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] E] [FiniteDimensional ℚ_[l] F] (i : E →ₐ[ℚ_[l]] F)
    (W : Scheme.{u}) (M : PbcCompletedDerived W (pbcIntegralDatum l E))
    (hM : (pbcIntegralDatum l E).TowerComplete W M) :
    (pbcIntegralDatum l F).TowerComplete W ((pbcEmbeddingAmbientTensor l E F i W).obj M) := by
  obtain ⟨e, he⟩ := actualCompletion_quotient (pbcIntegralDatum l E) W
  have : IsIso ((pbcIntegralDatum l E).completionUnit W M) := hM
  have : IsIso ((pbcActualCompletionUnit (pbcIntegralDatum l E) W).app M) := by
    have : IsIso ((pbcActualCompletionUnit (pbcIntegralDatum l E) W).app M ≫ e.hom.app M) := by
      rw [he M]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (e.hom.app M)
  have hI : PbcIsIntrinsicallyComplete W (pbcIntegralDatum l E) M :=
    (actualComplete_iso W (pbcIntegralDatum l E)
      (asIso ((pbcActualCompletionUnit (pbcIntegralDatum l E) W).app M))).mpr
      (actualCompletion_complete (pbcIntegralDatum l E) W M)
  exact pbcIntrinsicComplete_towerComplete (pbcIntegralDatum l F) W _
    (pbcScalarPreservesComplete l E F i W ⟨M, hI⟩)

/-- Ordinary open exchange respects the canonical scalar/pullback comparisons and the
canonical open scalar mates. -/
theorem cbcOrdinaryOpenCoefficientSquare (l : ℕ) [Fact l.Prime]
    (E F : Type u) [Field E] [Field F] [Algebra ℚ_[l] E] [Algebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] E] [FiniteDimensional ℚ_[l] F] (i : E →ₐ[ℚ_[l]] F)
    {U U' Z Z' : Scheme.{u}} {j : U ⟶ Z} {j' : U' ⟶ Z'}
    {g : Z' ⟶ Z} {gu : U' ⟶ U}
    [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g)
    (K : PbcCompletedDerived U (pbcIntegralDatum l E)) :
    (cbcDatumOrdinaryExchange (pbcIntegralDatum l F) sq).app
          ((pbcEmbeddingAmbientTensor l E F i U).obj K) ≫
        (cbcDerivedOpenShriek (pbcIntegralDatum l F) j' sq.isOpenImmersion').map
          ((cbcScalarOrdinaryIso l E F i gu).hom.app K) ≫
        (cbcScalarOpenInverse l E F i j').app (((pbcIntegralDatum l E).pull gu).obj K) =
      ((pbcIntegralDatum l F).pull g).map ((cbcScalarOpenInverse l E F i j).app K) ≫
        (cbcScalarOrdinaryIso l E F i g).hom.app
          ((cbcDerivedOpenShriek (pbcIntegralDatum l E) j sq.isOpenImmersion).obj K) ≫
        (pbcEmbeddingAmbientTensor l E F i Z').map
          ((cbcDatumOrdinaryExchange (pbcIntegralDatum l E) sq).app K) := by
  exact Adjunction.mateEquiv_scalar_square_of_cube
    (cbcDerivedOpenAdjunction (pbcIntegralDatum l E) j)
    (cbcDerivedOpenAdjunction (pbcIntegralDatum l E) j')
    (cbcDerivedOpenAdjunction (pbcIntegralDatum l F) j)
    (cbcDerivedOpenAdjunction (pbcIntegralDatum l F) j')
    (cbcDatumOrdinaryTransport (pbcIntegralDatum l E) j)
    (cbcDatumOrdinaryTransport (pbcIntegralDatum l E) gu)
    (cbcDatumOrdinaryTransport (pbcIntegralDatum l E) g)
    (cbcDatumOrdinaryTransport (pbcIntegralDatum l E) j')
    (cbcDatumOrdinaryTransport (pbcIntegralDatum l F) j)
    (cbcDatumOrdinaryTransport (pbcIntegralDatum l F) gu)
    (cbcDatumOrdinaryTransport (pbcIntegralDatum l F) g)
    (cbcDatumOrdinaryTransport (pbcIntegralDatum l F) j')
    (pbcScalarOrdinaryPullIso l E F i g) (pbcScalarOrdinaryPullIso l E F i gu)
    (pbcScalarOrdinaryPullIso l E F i j) (pbcScalarOrdinaryPullIso l E F i j')
    (pbcActualCompletedPullSquareIso (pbcIntegralDatum l E) sq.toChosenCartesianSquare)
    (pbcActualCompletedPullSquareIso (pbcIntegralDatum l F) sq.toChosenCartesianSquare)
    (pbcScalarOrdinaryPullIso_pullSquare l E F i sq.toChosenCartesianSquare)
    (cbcScalarOrdinaryIso l E F i g) (cbcScalarOrdinaryIso l E F i gu)
    (cbcScalarOrdinaryIso l E F i j) (cbcScalarOrdinaryIso l E F i j') rfl rfl rfl rfl
    (cbcDatumPullSquareIso (pbcIntegralDatum l E) sq)
    (cbcDatumPullSquareIso (pbcIntegralDatum l F) sq) rfl rfl
    (cbcDatumOrdinaryExchange (pbcIntegralDatum l E) sq)
    (cbcDatumOrdinaryExchange (pbcIntegralDatum l F) sq)
    (cbcDatumOrdinaryExchange_mate_comp _ sq)
    (cbcDatumOrdinaryExchange_comp_mate _ sq) K

/-- Completed open exchange respects the canonical open scalar mates and every
unit-normalized completed pullback comparison. -/
theorem cbcOpenCoefficientSquare
    (l : ℕ) [Fact l.Prime] (Ω : Type w)
    [Field Ω] [Algebra ℚ_[l] Ω] [IsAlgClosure ℚ_[l] Ω]
    {U U' Z Z' : Scheme.{u}} {j : U ⟶ Z} {j' : U' ⟶ Z'}
    {g : Z' ⟶ Z} {gu : U' ⟶ U}
    [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) [QuasiCompact j]
    (P : CbcCompletedScalarComparison l Ω g)
    (P' : CbcCompletedScalarComparison l Ω gu)
    {E F : Padic.FiniteCoefficientFields l Ω} (h : E ≤ F)
    (r : ℕ) (a : Fin r → PbcIntegralRing l (pbcFiniteField.{u} l Ω E))
    (ha : Ideal.span (Set.range a) = (pbcStageDatum.{u} l Ω E).ideal)
    (s : ℕ) (b : Fin s → PbcIntegralRing l (pbcFiniteField.{u} l Ω F))
    (hb : Ideal.span (Set.range b) = (pbcStageDatum.{u} l Ω F).ideal)
    (K : pbcAmbientStage l Ω U E)
    (hK : cbcCompleteProperty (pbcStageDatum.{u} l Ω E) U r a ha K)
    (hCK : cbcCompleteProperty (pbcStageDatum.{u} l Ω F) U s b hb
      ((pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) U).obj K)) :
    (cbcDatumCompletedExchange (pbcStageDatum.{u} l Ω F) sq s b hb).app ⟨_, hCK⟩ ≫
        (cbcDerivedOpenShriek (pbcStageDatum.{u} l Ω F) j' sq.isOpenImmersion').map
          ((P'.map h).app K) ≫
        (cbcScalarOpenInverse l _ _ (pbcFiniteFieldInclusion l Ω h)
          j').app
          (((pbcStageDatum.{u} l Ω E).completedPull gu).obj K) =
      ((pbcStageDatum.{u} l Ω F).completedPull g).map
          ((cbcScalarOpenInverse l _ _ (pbcFiniteFieldInclusion l Ω h)
            j).app K) ≫
        (P.map h).app ((cbcDerivedOpenShriek (pbcStageDatum.{u} l Ω E) j
          sq.isOpenImmersion).obj K) ≫
        (pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Z').map
          ((cbcDatumCompletedExchange (pbcStageDatum.{u} l Ω E) sq r a ha).app
            ⟨K, hK⟩) := by
  have := quasiCompact_of_square sq
  have hc := pbcEmbeddingAmbientTensor_towerComplete l _ _ (pbcFiniteFieldInclusion l Ω h) Z' _
    (cbcDerivedOpenShriek_towerComplete (pbcStageDatum.{u} l Ω E) j' sq.isOpenImmersion' _
      (((pbcStageDatum.{u} l Ω E).completedPull_reflection gu).1 K))
  refine (((pbcStageDatum.{u} l Ω F).completedPull_reflection g).2 _ _ hc).1 ?_
  dsimp only [Functor.comp_obj, ObjectProperty.ι_obj]
  have hn := (cbcScalarOpenInverse l _ _ (pbcFiniteFieldInclusion l Ω h) j').naturality
    ((pbcStageDatum.{u} l Ω E).ordinaryToCompleted gu K)
  dsimp only [Functor.comp_map] at hn
  rw [reassoc_of% (cbcDatumCompletedExchange_ordinaryToCompleted _ sq s b hb _ hCK),
    ← Functor.map_comp_assoc, P'.unit h K, Functor.map_comp_assoc, hn,
    ← reassoc_of% (ordinaryToCompleted_naturality _ g
      ((cbcScalarOpenInverse l _ _ (pbcFiniteFieldInclusion l Ω h) j).app K)),
    reassoc_of% (P.unit h _), ← Functor.map_comp,
    cbcDatumCompletedExchange_ordinaryToCompleted _ sq r a ha _ hK, Functor.map_comp]
  rw [reassoc_of% (cbcOrdinaryOpenCoefficientSquare l _ _ (pbcFiniteFieldInclusion l Ω h) sq K)]

end AlgebraicGeometry.Scheme
