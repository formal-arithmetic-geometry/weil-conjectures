/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ExchangeFormalism.MorphismShriekBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeFormalism
public import WeilConjectures.SmoothPurity.UpperShriekBaseChangeReduction
public import WeilConjectures.TraceFormula.IntegralReductionLowerShriek

/-!
# The chosen reduction comparisons are compatible with compact-support base change

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the small
étale site. The comparisons `Rf_! ⋙ red_Y ≅ red_X ⋙ Rf_!` along the chosen compactifications
(`ProEtale.CondensedRing.etaleReductionChosenShriekIso`) are compatible with compact-support base
change
(`ProEtale.CondensedRing.etaleReductionLowerShriekBaseChangeCompatible_chosenShriekIso`).

The reduction is a morphism of exchange formalisms
(`ProEtale.CondensedRing.etaleReductionExchangeFormalismMorphism`), hence compatible with the
compact-support exchange maps attached to compactifications
(`CategoryTheory.ExchangeFormalism.Morphism.squareCompatible_shriekBaseChange`). Both
compact-support base change maps are such exchange maps for the chosen compactification of `f` and
its base change, followed by the independence isomorphisms of the compactification, with which the
reduction is compatible
(`ProEtale.CondensedRing.squareCompatible_etaleReductionShriekIso_shriekIso`). The diagram chase
is carried out for abstract categories and functors
(`CategoryTheory.map_app_comp_hom_app_comp_map_eq_of_squareCompatible`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace CategoryTheory

variable {IX IY IX' IY' EX EY EX' EY' : Type*} [Category* IX] [Category* IY] [Category* IX']
  [Category* IY'] [Category* EX] [Category* EY] [Category* EX'] [Category* EY']
  {S : IX ⥤ IY} {C₁ S' : IX' ⥤ IY'} {gI : IY ⥤ IY'} {g'I : IX ⥤ IX'}
  {redX : IX ⥤ EX} {redY : IY ⥤ EY} {redX' : IX' ⥤ EX'} {redY' : IY' ⥤ EY'}
  {Sc Sch : EX ⥤ EY} {C₁e Sce' Sch' : EX' ⥤ EY'} {gD gL : EY ⥤ EY'} {g'D g'L : EX ⥤ EX'}

/-- **An abstract compact-support base change compatibility**: let `ExI = ExP₀ ≫ I₁` be a base
change map followed by an isomorphism `I₁ : C₁ ≅ S'`, and `ExE` the conjugate of a base change map
`Ex𝔼` by the isomorphisms `σ`, `I₁e ≪≫ σ'` and identifications `ιg : gL ≅ gD`,
`ιg' : g'L ≅ g'D`. If the commutation squares `ρ`, `ρ₁`, `ρ'` and `υD = υ ≪≫ ιg`,
`υD' = υ' ≪≫ ιg'` are compatible with `ExP₀`, `Ex𝔼` and with `I₁`, `I₁e`, then comparisons
`γ`, `γ'` with the components of `ρ ≪≫ σ` and `ρ' ≪≫ σ'` are compatible with `ExI` and `ExE`
through `υ` and `υ'`. -/
theorem map_app_comp_hom_app_comp_map_eq_of_squareCompatible
    (γ : S ⋙ redY ≅ redX ⋙ Sch) (γ' : S' ⋙ redY' ≅ redX' ⋙ Sch')
    (υ : gI ⋙ redY' ≅ redY ⋙ gL) (υ' : g'I ⋙ redX' ≅ redX ⋙ g'L)
    (ExI : S ⋙ gI ⟶ g'I ⋙ S') (ExE : Sch ⋙ gL ⟶ g'L ⋙ Sch')
    (υD : gI ⋙ redY' ≅ redY ⋙ gD) (υD' : g'I ⋙ redX' ≅ redX ⋙ g'D)
    (ρ : S ⋙ redY ≅ redX ⋙ Sc) (ρ₁ : C₁ ⋙ redY' ≅ redX' ⋙ C₁e) (ρ' : S' ⋙ redY' ≅ redX' ⋙ Sce')
    (I₁ : C₁ ≅ S') (ExP₀ : S ⋙ gI ⟶ g'I ⋙ C₁)
    (Ex𝔼 : Sc ⋙ gD ⟶ g'D ⋙ C₁e) (I₁e : C₁e ≅ Sce') (σ : Sc ≅ Sch) (σ' : Sce' ≅ Sch')
    (ιg : gL ≅ gD) (ιg' : g'L ≅ g'D)
    (hExI : ExI = ExP₀ ≫ Functor.whiskerLeft g'I I₁.hom)
    (hExE : ExE = Functor.whiskerLeft Sch ιg.hom ≫ Functor.whiskerRight σ.inv gD ≫ Ex𝔼 ≫
      Functor.whiskerLeft g'D I₁e.hom ≫ Functor.whiskerLeft g'D σ'.hom ≫
      Functor.whiskerRight ιg'.inv Sch')
    (hυD : υD = υ ≪≫ Functor.isoWhiskerLeft redY ιg)
    (hυD' : υD' = υ' ≪≫ Functor.isoWhiskerLeft redX ιg')
    (hM : NatTrans.SquareCompatible (Functor.pasteSquareIso ρ υD)
      (Functor.pasteSquareIso υD' ρ₁) ExP₀ Ex𝔼)
    (hI : NatTrans.SquareCompatible ρ₁ ρ' I₁.hom I₁e.hom)
    (hγ : ∀ K, γ.hom.app K = ρ.hom.app K ≫ σ.hom.app (redX.obj K))
    (hγ' : ∀ K, γ'.hom.app K = ρ'.hom.app K ≫ σ'.hom.app (redX'.obj K)) (K : IX) :
    redY'.map (ExI.app K) ≫ γ'.hom.app (g'I.obj K) ≫ Sch'.map (υ'.hom.app K) =
      υ.hom.app (S.obj K) ≫ gL.map (γ.hom.app K) ≫ ExE.app (redX.obj K) := by
  subst hExI hExE hυD hυD'
  rw [hγ, hγ']
  have hM' := hM K
  have hI' := hI (g'I.obj K)
  simp only [Functor.comp_obj, Functor.pasteSquareIso_hom_app, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.map_comp,
    Category.assoc] at hM' hI'
  have n₁ := (I₁e.hom ≫ σ'.hom).naturality (υ'.hom.app K)
  have n₂ := (I₁e.hom ≫ σ'.hom).naturality (ιg'.inv.app (redX.obj K))
  have n₃ := ιg.hom.naturality (ρ.hom.app K)
  have n₄ := ιg.hom.naturality (σ.hom.app (redX.obj K))
  simp only [NatTrans.comp_app, Functor.comp_obj, Category.assoc] at n₁ n₂ n₃ n₄
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% hI', ← n₁, reassoc_of% n₄, ← gD.map_comp_assoc, Iso.hom_inv_id_app, gD.map_id,
    Category.id_comp, reassoc_of% n₃, ← n₂]
  rw [← reassoc_of% hM']
  rw [← C₁e.map_comp_assoc (ιg'.hom.app _), Iso.hom_inv_id_app,
    C₁e.map_id, Category.id_comp]

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
  [IsSeparated X'.hom] [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The compact support formalism of the étale sheaves of `𝒪_E ⧸ ℓⁿ`-modules. -/
local notation "𝔼" => Etale.unboundedCompactSupportFormalism (integersModPowCoeff ℓ E.val n)

/-- **The chosen reduction comparisons are compatible with compact-support base change**: the
comparisons `etaleReductionChosenShriekIso` of `f` and of its base change `f'` satisfy
`EtaleReductionLowerShriekBaseChangeCompatible`. -/
theorem etaleReductionLowerShriekBaseChangeCompatible_chosenShriekIso
    (sq : IsPullback g' f' f g) [HasCompactification f.left] [HasCompactification f'.left] :
    EtaleReductionLowerShriekBaseChangeCompatible ℓ E.val n sq
      (etaleReductionChosenShriekIso ℓ E n f) (etaleReductionChosenShriekIso ℓ E n f') := by
  have := quasiCompact_left_of_over f
  have := quasiCompact_left_of_over f'
  let P := padicIntegersPushforwardData ℓ k E.val
  have hP : P.IsIsoRefinementPushforward :=
    isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val
  -- the chosen compactification `c` of `f` and its base change `c₁` along `g`
  have hi := (compactificationOverField f).overBaseChange_isPullback_i sq
  have hp := (compactificationOverField f).overBaseChange_isPullback_g sq
  have := P.isIso_baseChange_exchangeFormalism hi
  have : IsIso (((𝔼).toSepFinType k).baseChange (SepFinType.homMk g')
      (SepFinType.homMk ((compactificationOverField f).ofIsPullback sq.overLeft).overI)
      (SepFinType.homMk (compactificationOverField f).overI)
      (SepFinType.homMk ((compactificationOverField f).overBaseChangeFst sq))
      (SepFinType.homMk_comp_homMk hi.w)) :=
    CompactSupportFormalism.HasBaseChange.isIso_baseChange (F := 𝔼)
      ((compactificationOverField f).isPullback_i_ofIsPullback sq.overLeft)
  -- the reduction is compatible with the exchange maps of `c` and `c₁`
  have hM := (etaleReductionExchangeFormalismMorphism ℓ k E n).squareCompatible_shriekBaseChange
    (SepFinType.homMk (compactificationOverField f).overI)
    (SepFinType.homMk (compactificationOverField f).overG)
    (SepFinType.homMk ((compactificationOverField f).ofIsPullback sq.overLeft).overI)
    (SepFinType.homMk ((compactificationOverField f).ofIsPullback sq.overLeft).overG)
    (SepFinType.homMk g') (SepFinType.homMk ((compactificationOverField f).overBaseChangeFst sq))
    (SepFinType.homMk g) (SepFinType.homMk_comp_homMk hi.w) (SepFinType.homMk_comp_homMk hp.w)
  -- and with the independence isomorphisms from `c₁` to the chosen compactification of `f'`
  have hI := squareCompatible_etaleReductionShriekIso_shriekIso ℓ E n
    ((compactificationOverField f).ofIsPullback sq.overLeft) (compactificationOverField f')
  have hExI : boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E.val sq =
      P.exchangeFormalism.shriekBaseChange (SepFinType.homMk (compactificationOverField f).overI)
          (SepFinType.homMk (compactificationOverField f).overG)
          (SepFinType.homMk ((compactificationOverField f).ofIsPullback sq.overLeft).overI)
          (SepFinType.homMk ((compactificationOverField f).ofIsPullback sq.overLeft).overG)
          (SepFinType.homMk g')
          (SepFinType.homMk ((compactificationOverField f).overBaseChangeFst sq))
          (SepFinType.homMk g) (SepFinType.homMk_comp_homMk hi.w)
          (SepFinType.homMk_comp_homMk hp.w) ≫
        Functor.whiskerLeft
          (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g')
          (BoundedConstructiblePushforwardData.lowerShriekOfCompactificationIso hP
            ((compactificationOverField f).ofIsPullback sq.overLeft)
            (compactificationOverField f')).hom := by
    rw [boundedConstructibleLowerShriekBaseChange_padicIntegers_eq_pushforwardData,
      BoundedConstructiblePushforwardData.lowerShriekBaseChange,
      P.lowerShriekOfCompactificationBaseChangePasting_eq_baseChange]
    rfl
  have hExE := Etale.rightDerivedLowerShriekBaseChangeMap_eq_shriekBaseChange
    (integersModPowCoeff.{u} ℓ E.val n) sq.overLeft (compactificationOverField f)
    (compactificationOverField f')
  intro K
  have key := map_app_comp_hom_app_comp_map_eq_of_squareCompatible
    (etaleReductionChosenShriekIso ℓ E n f) (etaleReductionChosenShriekIso ℓ E n f')
    (etaleReductionUpperStarIso ℓ E.val n g) (etaleReductionUpperStarIso ℓ E.val n g')
    (boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E.val sq)
    (Etale.rightDerivedLowerShriekBaseChangeMap (integersModPowCoeff.{u} ℓ E.val n) sq.overLeft)
    (etaleReductionMapDerivedUpperStarIso ℓ E.val n g)
    (etaleReductionMapDerivedUpperStarIso ℓ E.val n g')
    (etaleReductionShriekIso ℓ E n (compactificationOverField f))
    (etaleReductionShriekIso ℓ E n ((compactificationOverField f).ofIsPullback sq.overLeft))
    (etaleReductionShriekIso ℓ E n (compactificationOverField f'))
    _ _ _ _ _ _ _ _ hExI hExE rfl rfl hM hI
    (fun _ ↦ by
      simp only [etaleReductionChosenShriekIso, Iso.trans_hom, NatTrans.comp_app,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app])
    (fun _ ↦ by
      simp only [etaleReductionChosenShriekIso, Iso.trans_hom, NatTrans.comp_app,
        Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]) K
  -- `key` and the goal differ only in the spelling of the ring structure of the coefficients
  -- (`ULift.ring` and `CommRing.toRing`) inside some objects: compare them structurally
  convert key using 3
end AlgebraicGeometry.ProEtale.CondensedRing
