/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SmoothPurity.QbarCompactSupportExchangeModel
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarAmbientOperations
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcActualRingedExchange
import all WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedBaseChangeMap
import all WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedExchangeCoherence
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcCompletedPullbackActualSupplement
import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedPullbackReflection
import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedOrdinaryBaseChange
import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedDirectImageLimits
import WeilConjectures.AlgebraicGeometry.Pbc.PbcIntrinsicTowerComplete
import WeilConjectures.AlgebraicGeometry.Pbc.PbcDatumActualExchange
import WeilConjectures.AlgebraicGeometry.Pbc.PbcScalarCompletedExchange

/-! # The proper factor of the completed coefficient square

The comparison at the upper horizontal map of a cartesian square is obtained from the completed
pullback reflection: finite scalar extension preserves quotient-tower completeness, so the
ordinary scalar comparison followed by the completion map extends uniquely through the
completion map. The square of completed exchanges then reduces, by the same reflection, to the
square of ordinary integral exchanges, which is the scalar ambient exchange equation transported
along the canonical comparison between datum and actual pullbacks.

## Implementation details

`pbcStageDatum` is an abbreviation of `pbcIntegralDatum`, but comparing components of exchange
transformations stated for the two forms makes kernel checking unfold the exchanges. The stage
form `cbcStageIntegralExchange` therefore rewrites with equations of whole transformations proved
by `rfl`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u w
open CategoryTheory
namespace AlgebraicGeometry.Scheme

/-- Quotient-tower completeness implies intrinsic Koszul completeness. -/
theorem pbcTowerComplete_intrinsicComplete
    {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
    (T : Scheme.{u}) (K : PbcCompletedDerived T d) (hK : d.TowerComplete T K) :
    PbcIsIntrinsicallyComplete T d K := by
  obtain ⟨r, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp d.finitelyGenerated
  exact (wfComplete_iff_presentation T d r a ha K).mp
    ((d.towerComplete_iff_intrinsic T K).1 hK r a ha _ _)

/-- Finite scalar extension of coefficients preserves quotient-tower completeness. -/
theorem pbcScalarPreservesTowerComplete (l : ℕ) [Fact l.Prime]
    (E F : Type u) [Field E] [Field F] [Algebra ℚ_[l] E] [Algebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] E] [FiniteDimensional ℚ_[l] F] (i : E →ₐ[ℚ_[l]] F)
    (W : Scheme.{u}) (K : PbcCompletedDerived W (pbcIntegralDatum l E))
    (hK : (pbcIntegralDatum l E).TowerComplete W K) :
    (pbcIntegralDatum l F).TowerComplete W ((pbcEmbeddingAmbientTensor l E F i W).obj K) :=
  pbcIntrinsicComplete_towerComplete _ W _
    (pbcScalarPreservesComplete l E F i W ⟨K, pbcTowerComplete_intrinsicComplete _ W K hK⟩)

/-- A natural transformation out of an ordinary pullback into complete objects extends
through the completion map to the completed pullback. -/
theorem AdicCoefficientDatum.exists_completedPull_lift
    {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
    {U V : Scheme.{u}} (q : U ⟶ V) {C : Type*} [Category C]
    (F : C ⥤ d.derived V) (G : C ⥤ d.derived U) (hG : ∀ c, d.TowerComplete U (G.obj c))
    (α : F ⋙ d.pull q ⟶ G) :
    ∃ β : F ⋙ d.completedPull q ⟶ G,
      ∀ c, d.ordinaryToCompleted q (F.obj c) ≫ β.app c = α.app c := by
  have hb (c : C) : ∃ b, d.ordinaryToCompleted q (F.obj c) ≫ b = α.app c :=
    ((d.completedPull_reflection q).2 (F.obj c) (G.obj c) (hG c)).2 (α.app c)
  refine ⟨{ app := fun c ↦ (hb c).choose, naturality := ?_ }, fun c ↦ (hb c).choose_spec⟩
  intro c c' a
  apply ((d.completedPull_reflection q).2 (F.obj c) (G.obj c') (hG c')).1
  dsimp only [Functor.comp_obj, Functor.comp_map]
  rw [← Category.assoc, ← ordinaryToCompleted_naturality, Category.assoc, (hb c').choose_spec,
    ← Category.assoc, (hb c).choose_spec]
  exact α.naturality a

-- The scalar ambient exchange equation, solved for the target ambient exchange.
private theorem scalarAmbientExchange_inv (l : ℕ) [Fact l.Prime]
    (E F : Type u) [Field E] [Field F] [Algebra ℚ_[l] E] [Algebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] E] [FiniteDimensional ℚ_[l] F] (i : E →ₐ[ℚ_[l]] F)
    {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : ChosenCartesianSquare g' f' f g) (K : PbcCompletedDerived X (pbcIntegralDatum l E)) :
    (pbcActualCompletedAmbientExchange (pbcIntegralDatum l F) sq).app
        ((pbcEmbeddingAmbientTensor l E F i X).obj K) ≫
      (pbcActualDerivedPush f' (pbcIntegralDatum l F)).map
        ((pbcScalarOrdinaryPullIso l E F i g').hom.app K) ≫
      (pbcScalarDirectImageIso l E F i f').inv.app
        ((pbcActualDerivedPull g' (pbcIntegralDatum l E)).obj K) =
    (pbcActualDerivedPull g (pbcIntegralDatum l F)).map
        ((pbcScalarDirectImageIso l E F i f).inv.app K) ≫
      (pbcScalarOrdinaryPullIso l E F i g).hom.app
        ((pbcActualDerivedPush f (pbcIntegralDatum l E)).obj K) ≫
      (pbcEmbeddingAmbientTensor l E F i Y').map
        ((pbcActualCompletedAmbientExchange (pbcIntegralDatum l E) sq).app K) := by
  have hA := pbcScalarAmbientExchange l E F i sq K
  rw [← cancel_epi ((pbcScalarOrdinaryPullIso l E F i g).inv.app
      ((pbcActualDerivedPush f (pbcIntegralDatum l E)).obj K) ≫
    (pbcActualDerivedPull g (pbcIntegralDatum l F)).map
      ((pbcScalarDirectImageIso l E F i f).hom.app K))]
  simp only [Category.assoc]
  rw [← reassoc_of% hA, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp

/-- Finite scalar extension carries the ordinary integral exchange at the source coefficients
to the ordinary integral exchange at the target coefficients, through the scalar direct-image
and ordinary pullback comparisons. -/
theorem cbcScalarIntegralExchange (l : ℕ) [Fact l.Prime]
    (E F : Type u) [Field E] [Field F] [Algebra ℚ_[l] E] [Algebra ℚ_[l] F]
    [FiniteDimensional ℚ_[l] E] [FiniteDimensional ℚ_[l] F] (i : E →ₐ[ℚ_[l]] F)
    {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : ChosenCartesianSquare g' f' f g) (K : (pbcIntegralDatum l E).derived X) :
    ((pbcIntegralDatum l F).integralExchange sq).app
        ((pbcEmbeddingAmbientTensor l E F i X).obj K) ≫
      ((pbcIntegralDatum l F).push f').map ((cbcScalarOrdinaryIso l E F i g').hom.app K) ≫
      (pbcScalarDirectImageIso l E F i f').inv.app (((pbcIntegralDatum l E).pull g').obj K) =
    ((pbcIntegralDatum l F).pull g).map ((pbcScalarDirectImageIso l E F i f).inv.app K) ≫
      (cbcScalarOrdinaryIso l E F i g).hom.app (((pbcIntegralDatum l E).push f).obj K) ≫
      (pbcEmbeddingAmbientTensor l E F i Y').map
        (((pbcIntegralDatum l E).integralExchange sq).app K) := by
  have hcbc {U V : Scheme.{u}} (q : U ⟶ V) (N : (pbcIntegralDatum l E).derived V) :
      (cbcScalarOrdinaryIso l E F i q).hom.app N =
        (pbcPullComparison q (pbcIntegralDatum l F)).app
            ((pbcEmbeddingAmbientTensor l E F i V).obj N) ≫
          (pbcScalarOrdinaryPullIso l E F i q).hom.app N ≫
          (pbcEmbeddingAmbientTensor l E F i U).map
            ((cbcDatumOrdinaryTransport (pbcIntegralDatum l E) q).hom.app N) := by
    rw [pbcPullComparison_eq_transport_inv]
    rfl
  have hF := pbcPullComparison_integralExchange (pbcIntegralDatum l F) sq
    ((pbcEmbeddingAmbientTensor l E F i X).obj K)
  have hE := pbcPullComparison_integralExchange (pbcIntegralDatum l E) sq K
  rw [pbcPullComparison_eq_transport_inv, pbcPullComparison_eq_transport_inv] at hE
  have hE' : (cbcDatumOrdinaryTransport (pbcIntegralDatum l E) g).hom.app
        (((pbcIntegralDatum l E).push f).obj K) ≫
        ((pbcIntegralDatum l E).integralExchange sq).app K =
      (pbcActualCompletedAmbientExchange (pbcIntegralDatum l E) sq).app K ≫
        ((pbcIntegralDatum l E).push f').map
          ((cbcDatumOrdinaryTransport (pbcIntegralDatum l E) g').hom.app K) := by
    rw [← cancel_mono (((pbcIntegralDatum l E).push f').map
      ((cbcDatumOrdinaryTransport (pbcIntegralDatum l E) g').inv.app K)), Category.assoc,
      Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, hE, Iso.hom_inv_id_app_assoc,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hT := congrArg (pbcEmbeddingAmbientTensor l E F i Y').map hE'
  rw [Functor.map_comp, Functor.map_comp] at hT
  have hK1 : (pbcActualCompletedAmbientExchange (pbcIntegralDatum l F) sq).app
        ((pbcEmbeddingAmbientTensor l E F i X).obj K) ≫
      ((pbcIntegralDatum l F).push f').map ((pbcScalarOrdinaryPullIso l E F i g').hom.app K) ≫
      (pbcScalarDirectImageIso l E F i f').inv.app
        ((pbcActualDerivedPull g' (pbcIntegralDatum l E)).obj K) =
    (pbcActualDerivedPull g (pbcIntegralDatum l F)).map
        ((pbcScalarDirectImageIso l E F i f).inv.app K) ≫
      (pbcScalarOrdinaryPullIso l E F i g).hom.app (((pbcIntegralDatum l E).push f).obj K) ≫
      (pbcEmbeddingAmbientTensor l E F i Y').map
        ((pbcActualCompletedAmbientExchange (pbcIntegralDatum l E) sq).app K) :=
    scalarAmbientExchange_inv l E F i sq K
  have hn : ((pbcIntegralDatum l F).push f').map
        ((pbcEmbeddingAmbientTensor l E F i X').map
          ((cbcDatumOrdinaryTransport (pbcIntegralDatum l E) g').hom.app K)) ≫
      (pbcScalarDirectImageIso l E F i f').inv.app (((pbcIntegralDatum l E).pull g').obj K) =
      (pbcScalarDirectImageIso l E F i f').inv.app
        ((pbcActualDerivedPull g' (pbcIntegralDatum l E)).obj K) ≫
      (pbcEmbeddingAmbientTensor l E F i Y').map (((pbcIntegralDatum l E).push f').map
        ((cbcDatumOrdinaryTransport (pbcIntegralDatum l E) g').hom.app K)) :=
    (pbcScalarDirectImageIso l E F i f').inv.naturality _
  have hc : ((pbcIntegralDatum l F).pull g).map ((pbcScalarDirectImageIso l E F i f).inv.app K) ≫
      (pbcPullComparison g (pbcIntegralDatum l F)).app
        ((pbcEmbeddingAmbientTensor l E F i Y).obj (((pbcIntegralDatum l E).push f).obj K)) =
      (pbcPullComparison g (pbcIntegralDatum l F)).app
        (((pbcIntegralDatum l F).push f).obj ((pbcEmbeddingAmbientTensor l E F i X).obj K)) ≫
      (pbcActualDerivedPull g (pbcIntegralDatum l F)).map
        ((pbcScalarDirectImageIso l E F i f).inv.app K) :=
    (pbcPullComparison g (pbcIntegralDatum l F)).naturality _
  rw [hcbc g', hcbc g]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hF, hn, reassoc_of% hK1, reassoc_of% hc, hT]

/-- `cbcScalarIntegralExchange` for the finite coefficient stages inside `Ω`. -/
theorem cbcStageIntegralExchange (l : ℕ) [Fact l.Prime] (Ω : Type w)
    [Field Ω] [Algebra ℚ_[l] Ω] [IsAlgClosure ℚ_[l] Ω]
    {E F : Padic.FiniteCoefficientFields l Ω} (h : E ≤ F)
    {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : ChosenCartesianSquare g' f' f g) (K : pbcAmbientStage l Ω X E) :
    ((pbcStageDatum.{u} l Ω F).integralExchange sq).app
        ((pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) X).obj K) ≫
      ((pbcStageDatum.{u} l Ω F).push f').map
        ((cbcScalarOrdinaryIso l _ _ (pbcFiniteFieldInclusion l Ω h) g').hom.app K) ≫
      (pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) f').inv.app
        (((pbcStageDatum.{u} l Ω E).pull g').obj K) =
    ((pbcStageDatum.{u} l Ω F).pull g).map
        ((pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) f).inv.app K) ≫
      (cbcScalarOrdinaryIso l _ _ (pbcFiniteFieldInclusion l Ω h) g).hom.app
        (((pbcStageDatum.{u} l Ω E).push f).obj K) ≫
      (pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Y').map
        (((pbcStageDatum.{u} l Ω E).integralExchange sq).app K) := by
  have eF : (pbcStageDatum.{u} l Ω F).integralExchange sq =
      (pbcIntegralDatum l (pbcFiniteField.{u} l Ω F)).integralExchange sq := rfl
  have eE : (pbcStageDatum.{u} l Ω E).integralExchange sq =
      (pbcIntegralDatum l (pbcFiniteField.{u} l Ω E)).integralExchange sq := rfl
  rw [eF, eE]
  exact cbcScalarIntegralExchange l _ _ (pbcFiniteFieldInclusion l Ω h) sq K

/-- The proper exchange commutes with the unit-normalized scalar comparisons.
The comparison at the upper horizontal map is constructed at the same time; its
unit fixes it uniquely. No constructibility condition on the proper source is used. -/
theorem cbcProperCoefficientSquare
    (l : ℕ) [Fact l.Prime] (Ω : Type w)
    [Field Ω] [Algebra ℚ_[l] Ω] [IsAlgClosure ℚ_[l] Ω]
    {Z Z' Y Y' : Scheme.{u}} {p : Z ⟶ Y} {p' : Z' ⟶ Y'}
    {g : Y' ⟶ Y} {gb : Z' ⟶ Z} [IsProper p]
    (sq : ChosenCartesianSquare gb p' p g)
    (P : CbcCompletedScalarComparison l Ω g) :
    ∃ Q : CbcCompletedScalarComparison l Ω gb,
      ∀ {E F : Padic.FiniteCoefficientFields l Ω} (h : E ≤ F)
        (M : pbcAmbientStage l Ω Z E),
        (pbcStageDatum.{u} l Ω E).TowerComplete Z M →
        (pbcStageDatum.{u} l Ω F).completedExchange sq
            ((pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Z).obj M) ≫
          ((pbcStageDatum.{u} l Ω F).push p').map ((Q.map h).app M) ≫
          (pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) p').inv.app
            (((pbcStageDatum.{u} l Ω E).completedPull gb).obj M) =
        ((pbcStageDatum.{u} l Ω F).completedPull g).map
            ((pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) p).inv.app M) ≫
          (P.map h).app (((pbcStageDatum.{u} l Ω E).push p).obj M) ≫
          (pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Y').map
            ((pbcStageDatum.{u} l Ω E).completedExchange sq M) := by
  have hQ {E F : Padic.FiniteCoefficientFields l Ω} (h : E ≤ F) :=
    (pbcStageDatum.{u} l Ω F).exists_completedPull_lift gb
      (pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Z)
      ((pbcStageDatum.{u} l Ω E).completedPull gb ⋙
        pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Z')
      (fun N ↦ pbcScalarPreservesTowerComplete l _ _ _ Z' _
        (((pbcStageDatum.{u} l Ω E).completedPull_reflection gb).1 N))
      ((cbcScalarOrdinaryIso l _ _ (pbcFiniteFieldInclusion l Ω h) gb).hom ≫
        Functor.whiskerRight (ordinaryToCompletedNat (pbcStageDatum.{u} l Ω E) gb)
          (pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Z'))
  refine ⟨⟨fun h ↦ (hQ h).choose, fun h K ↦ (hQ h).choose_spec K⟩, ?_⟩
  intro E F h M hM
  have hc := pbcScalarPreservesTowerComplete l _ _ (pbcFiniteFieldInclusion l Ω h) Y' _
    ((pbcStageDatum.{u} l Ω E).push_complete p' _
      (((pbcStageDatum.{u} l Ω E).completedPull_reflection gb).1 M))
  apply ((pbcStageDatum.{u} l Ω F).completedPull_reflection g).2 _ _ hc |>.1
  dsimp only
  have hu := (hQ h).choose_spec M
  have hP := P.unit h (((pbcStageDatum.{u} l Ω E).push p).obj M)
  have hn : ((pbcStageDatum.{u} l Ω F).push p').map
        ((pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Z').map
          ((pbcStageDatum.{u} l Ω E).ordinaryToCompleted gb M)) ≫
      (pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) p').inv.app
        (((pbcStageDatum.{u} l Ω E).completedPull gb).obj M) =
      (pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) p').inv.app
        (((pbcStageDatum.{u} l Ω E).pull gb).obj M) ≫
      (pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Y').map
        (((pbcStageDatum.{u} l Ω E).push p').map
          ((pbcStageDatum.{u} l Ω E).ordinaryToCompleted gb M)) :=
    (pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) p').inv.naturality _
  have hO := cbcStageIntegralExchange l Ω h sq M
  dsimp only [Functor.comp_obj, Functor.comp_map, NatTrans.comp_app,
    Functor.whiskerRight_app, ordinaryToCompletedNat] at hu hn
  have hN : ((pbcStageDatum.{u} l Ω F).pull g).map
        ((pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) p).inv.app M) ≫
      (pbcStageDatum.{u} l Ω F).ordinaryToCompleted g
        ((pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Y).obj
          (((pbcStageDatum.{u} l Ω E).push p).obj M)) =
      (pbcStageDatum.{u} l Ω F).ordinaryToCompleted g
        (((pbcStageDatum.{u} l Ω F).push p).obj
          ((pbcEmbeddingAmbientTensor l _ _ (pbcFiniteFieldInclusion l Ω h) Z).obj M)) ≫
      ((pbcStageDatum.{u} l Ω F).completedPull g).map
        ((pbcScalarDirectImageIso l _ _ (pbcFiniteFieldInclusion l Ω h) p).inv.app M) :=
    ordinaryToCompleted_naturality _ g _
  rw [← reassoc_of% hN, reassoc_of% hP, ← Functor.map_comp,
    (pbcStageDatum.{u} l Ω E).ordinaryToCompleted_comp_completedExchange sq, Functor.map_comp,
    ← Category.assoc, (pbcStageDatum.{u} l Ω F).ordinaryToCompleted_comp_completedExchange sq,
    Category.assoc, ← Functor.map_comp_assoc, hu, Functor.map_comp, Category.assoc, hn]
  rw [reassoc_of% hO]

end AlgebraicGeometry.Scheme
