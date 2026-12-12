/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ExchangeFormalism.Morphism
public import WeilConjectures.SixFunctors.Etale.Derived.CompactificationRefinementLowerStar
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoExchangeCompatible
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
public import WeilConjectures.SixFunctors.LowerShriek.Formalism.Canonical
public import WeilConjectures.SixFunctors.LowerShriek.Formalism.SepFinType
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.PushforwardDataCoherence
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.PushforwardDataComposition
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.PushforwardDataProper
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.PushforwardDataRings
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionMates
public import WeilConjectures.SixFunctors.Etale.Derived.UnboundedCompactSupportFormalism
public import WeilConjectures.TraceFormula.IntegersToPadicAlgClLowerShriek
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionLowerShriek

/-!
# The reduction modulo `ℓⁿ` and the compactly supported direct images

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the small
étale site (`ProEtale.CondensedRing.etaleReduction`). For a compactification
`c = (X ⟶[i] P ⟶[p] Y)` of `f`, the commutations of `red` with `i_!` and `Rp_*`
(`ProEtale.CondensedRing.etaleReductionOpenImmersionLowerShriekIso`,
`ProEtale.CondensedRing.etaleReductionLowerStarMateIso`), the mates of the commutation with
pullback, give the comparison `Rf_!^c ⋙ red_Y ≅ red_X ⋙ Rf_!(c)`
(`ProEtale.CondensedRing.etaleReductionShriekIso`). This file shows that these comparisons are
compatible with the structure isomorphisms of the compactly supported direct images on both
sides:

* with the independence of the compactification
  (`ProEtale.CondensedRing.etaleReduction_map_lowerShriekOfCompactificationIso_hom_app`);
* with the composition isomorphisms `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!`
  (`ProEtale.CondensedRing.etaleReduction_map_lowerShriekComp_hom_app`), for the comparisons
  `ProEtale.CondensedRing.etaleReductionChosenLowerShriekIso` along the chosen
  compactifications;
* with the identification `Rf_! ≅ Rf_*` of a proper `f`
  (`ProEtale.CondensedRing.etaleReduction_map_lowerShriekIsoLowerStar_inv_app`).

## Implementation details

The reduction is a morphism of exchange formalisms
(`CategoryTheory.ExchangeFormalism.Morphism`) from the exchange formalism of bounded constructible
`𝒪_E`-complexes to the restriction to `SepFinType k` of the compact support formalism of the
unbounded derived categories of étale sheaves of `𝒪_E ⧸ ℓⁿ`-modules, in which the structure
isomorphisms of the compactly supported direct images on both sides are computed. The latter
formalism is private to the file
`WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement`;
the declarations involving it are private.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)

section

variable {k}

/-- The comparison `Rf_!^c ⋙ red_Y ≅ red_X ⋙ Rf_!(c)` of the reduction modulo `ℓⁿ` with the
compactly supported direct images attached to a compactification `c = (X ⟶[i] P ⟶[p] Y)` of `f`:
the pasting of the commutations of `red` with `i_!` and with `Rp_*`. -/
noncomputable def etaleReductionShriekIso {X Y : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] {f : X ⟶ Y}
    (c : Compactification f.left) :
    PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.val c ⋙
        etaleReduction ℓ E.val n Y ≅
      etaleReduction ℓ E.val n X ⋙
        Etale.rightDerivedLowerShriekOfCompactification
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) c :=
  Functor.pasteSquareIso (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n c.overI)
    (etaleReductionLowerStarMateIso ℓ E.val n c.overG)

end

-- The comparisons of the reduction with the six operations are compared through their
-- defining properties only; unfolding them in unification problems is very expensive.
attribute [local irreducible] etaleReductionMapDerivedUpperStarIso
  etaleReductionOpenImmersionLowerShriekIso etaleReductionLowerStarMateIso
  boundedConstructibleUpperStarComp Etale.unboundedEtaleUpperStarCompIso
  boundedConstructibleUpperStarId Etale.unboundedEtaleUpperStarIdIso

/-- **The reduction modulo `ℓⁿ` as a morphism of exchange formalisms**, from the exchange formalism
of bounded constructible `𝒪_E`-complexes to the compact support formalism of the unbounded derived
categories of étale sheaves of `𝒪_E ⧸ ℓⁿ`-modules, restricted to separated `k`-schemes of finite
type: the commutations of `red` with the pullbacks, the extensions by zero and the pushforwards. -/
noncomputable def etaleReductionExchangeFormalismMorphism :
    (padicIntegersPushforwardData ℓ k E.val).exchangeFormalism.Morphism
      ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).toSepFinType k)
    where
  functor X := etaleReduction ℓ E.val n X.obj
  pbIso f := etaleReductionMapDerivedUpperStarIso ℓ E.val n f.hom
  squareCompatible_pbComp f g :=
    squareCompatible_etaleReductionMapDerivedUpperStarIso_comp ℓ E.val n f.hom g.hom
  squareCompatible_pbId X := squareCompatible_etaleReductionMapDerivedUpperStarIso_id ℓ E.val n
  shIso j _ := etaleReductionOpenImmersionLowerShriekIso ℓ E.val n j.hom
  isMateSquare_shIso j _ := by
    rw [Adjunction.isMateSquare_iff, etaleReductionOpenImmersionLowerShriekIso_inv]
    exact Equiv.apply_symm_apply _ _
  pfIso f := etaleReductionLowerStarMateIso ℓ E.val n f.hom
  isMateSquare_pfIso f := by
    rw [Adjunction.isMateSquare_iff, etaleReductionLowerStarMateIso_hom]
    rfl

section Independence

variable {k} {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {f : X ⟶ Y}

/-- The comparisons `etaleReductionShriekIso` are compatible with the comparisons along a
refinement of compactifications. -/
lemma squareCompatible_etaleReductionShriekIso_overRefinement {c c₁ : Compactification f.left}
    (r : Compactification.OverRefinement c c₁) :
    NatTrans.SquareCompatible (etaleReductionShriekIso ℓ E n c₁) (etaleReductionShriekIso ℓ E n c)
      (BoundedConstructiblePushforwardData.lowerShriekOverRefinementIso
        (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val) r).hom
      (Etale.rightDerivedLowerShriekOfCompactificationComparison
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) r.toRefinement
        r.isPullback_left.flip) := by
  have := r.isProper
  have := isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val r.isPullback
  have := (padicIntegersPushforwardData ℓ k E.val).isIso_baseChange_exchangeFormalism_id
    r.isPullback
  have : IsIso (((Etale.unboundedCompactSupportFormalism
      (integersModPowCoeff.{u} ℓ E.val n)).toSepFinType k).baseChange (𝟙 (SepFinType.mk X))
      (SepFinType.homMk c.overI) (SepFinType.homMk c₁.overI) (SepFinType.homMk r.hom)
      (SepFinType.homMk_comp_homMk (a := 𝟙 X) r.isPullback.w)) :=
    CompactSupportFormalism.HasBaseChange.isIso_baseChange
      (F := Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n))
      r.isPullback_left
  have h := (etaleReductionExchangeFormalismMorphism ℓ k E n).squareCompatible_refinementComparison
    (SepFinType.homMk c.overI) (SepFinType.homMk c.overG) (SepFinType.homMk c₁.overI)
    (SepFinType.homMk c₁.overG) (SepFinType.homMk r.hom)
    (SepFinType.homMk_comp_homMk (a := 𝟙 X) r.isPullback.w)
    (ObjectProperty.hom_ext _ r.hom_overG)
  refine NatTrans.SquareCompatible.of_eq_natTrans h ?_ ?_
  · exact ((padicIntegersPushforwardData ℓ k E.val).lowerShriekRefinementIso_hom_eq r.isPullback
      r.hom_overG).symm
  · exact Etale.unboundedCompactSupportFormalism_refinementComparison _ r.toRefinement
      r.isPullback_left.flip

/-- **The comparisons `etaleReductionShriekIso` are compatible with the independence of the
compactification** on both sides. -/
lemma squareCompatible_etaleReductionShriekIso_lowerShriekOfCompactificationIso
    [QuasiCompact f.left] (c c₁ : Compactification f.left) :
    NatTrans.SquareCompatible (etaleReductionShriekIso ℓ E n c) (etaleReductionShriekIso ℓ E n c₁)
      (BoundedConstructiblePushforwardData.lowerShriekOfCompactificationIso
        (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val) c c₁).hom
      (Etale.rightDerivedLowerShriekOfCompactificationIso (integersModPowCoeff.{u} ℓ E.val n)
        c c₁).hom := by
  let r₁ := (Compactification.exists_overRefinement c c₁).choose_spec.1.some
  let r₂ := (Compactification.exists_overRefinement c c₁).choose_spec.2.some
  have h₁ := squareCompatible_etaleReductionShriekIso_overRefinement ℓ E n r₁
  have h₂ := squareCompatible_etaleReductionShriekIso_overRefinement ℓ E n r₂
  have := Etale.isIso_rightDerivedLowerShriekOfCompactificationComparison r₂.toRefinement
    (integersModPowCoeff.{u} ℓ E.val n) r₂.isPullback_left.flip
  have h₂' := NatTrans.SquareCompatible.inv (e :=
      BoundedConstructiblePushforwardData.lowerShriekOverRefinementIso
      (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val) r₂)
    (e' := asIso (Etale.rightDerivedLowerShriekOfCompactificationComparison
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) r₂.toRefinement
        r₂.isPullback_left.flip)) h₂
  refine NatTrans.SquareCompatible.of_eq_natTrans (h₁.comp h₂') ?_ ?_
  · simp only
      [BoundedConstructiblePushforwardData.lowerShriekOfCompactificationIso_eq_overRefinementIso,
      Iso.trans_hom, Iso.symm_hom]
    rfl
  · have e := (Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val
      n)).shriekIso_eq
      r₁.toRefinement r₂.toRefinement r₁.isPullback_left.flip r₂.isPullback_left.flip
    rw [Etale.unboundedCompactSupportFormalism_shriekIso] at e
    have e₁ := congrArg Iso.hom e
    simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv,
      Etale.unboundedCompactSupportFormalism_refinementComparison] at e₁
    exact e₁.symm

/-- `squareCompatible_etaleReductionShriekIso_lowerShriekOfCompactificationIso`, with the
comparison of compactifications of the compact support formalism of the étale `Rf_!`. -/
lemma squareCompatible_etaleReductionShriekIso_shriekIso [QuasiCompact f.left]
    (c c₁ : Compactification f.left) :
    NatTrans.SquareCompatible (etaleReductionShriekIso ℓ E n c) (etaleReductionShriekIso ℓ E n c₁)
      (BoundedConstructiblePushforwardData.lowerShriekOfCompactificationIso
        (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val) c c₁).hom
      ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).shriekIso
        c c₁).hom :=
  NatTrans.SquareCompatible.of_eq_natTrans
    (squareCompatible_etaleReductionShriekIso_lowerShriekOfCompactificationIso ℓ E n c c₁) rfl
    (congrArg Iso.hom (Etale.unboundedCompactSupportFormalism_shriekIso _ c c₁).symm)

end Independence

section Chosen

variable {k} {X Y S : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]

/-- **The reduction modulo `ℓⁿ` commutes with `Rf_!`**: the comparison
`Rf_! ⋙ red_Y ≅ red_X ⋙ Rf_!` for the chosen compactifications of both sides, the comparison
`etaleReductionShriekIso` of `compactificationOverField f` followed by the independence of the
compactification of the étale `Rf_!`. -/
noncomputable def etaleReductionChosenShriekIso (f : X ⟶ Y) [HasCompactification f.left] :
    PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val f ⋙ etaleReduction ℓ E.val n Y ≅
      etaleReduction ℓ E.val n X ⋙
        Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
            f.left :=
  have := quasiCompact_left_of_over f
  etaleReductionShriekIso ℓ E n (compactificationOverField f) ≪≫
    Functor.isoWhiskerLeft _
      ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).shriekIso
        (compactificationOverField f) (HasCompactification.compactification f.left))

end Chosen

section Composition

variable {k} {X Y S : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]

/-- **The reduction modulo `ℓⁿ` is compatible with the composition isomorphisms of `Rf_!`**: for
`f : X ⟶ Y` and `g : Y ⟶ S`, under the comparisons `etaleReductionChosenShriekIso`, the reduction of
the composition isomorphism `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` of bounded constructible `𝒪_E`-complexes is
the composition isomorphism of the étale `Rf_!`. -/
theorem squareCompatible_etaleReductionChosenShriekIso_comp (f : X ⟶ Y) (g : Y ⟶ S)
    [HasCompactification f.left] [HasCompactification g.left]
    [HasCompactification (f ≫ g).left] :
    NatTrans.SquareCompatible (etaleReductionChosenShriekIso ℓ E n (f ≫ g))
      (Functor.pasteSquareIso (etaleReductionChosenShriekIso ℓ E n f)
        (etaleReductionChosenShriekIso ℓ E n g))
      (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g).hom
      (Etale.rightDerivedLowerShriekCompIsoOfEq (integersModPowCoeff.{u} ℓ E.val n) f.left g.left
        (f ≫ g).left rfl).hom := by
  have := quasiCompact_left_of_over f
  have := quasiCompact_left_of_over g
  have : QuasiCompact (f ≫ g).left := quasiCompact_left_of_over (f ≫ g)
  have hd := (Compactification.exists_isPullback_overG_overI (compactificationOverField f)
    (compactificationOverField g)).choose_spec
  have := isIso_padicIntegersPushforwardData_lowerStarOpenImmersionLowerShriekExchange ℓ E k hd
  have := isIso_padicIntegersPushforwardData_lowerStarOpenImmersionLowerShriekExchange ℓ E k
    (Compactification.Triangle.isPullback_over (triangleOfCompactifications _ _ _ hd))
  have := (padicIntegersPushforwardData ℓ k E.val).isIso_baseChange_triangleShriekTriangle
    (triangleOfCompactifications _ _ _ hd)
  have := (padicIntegersPushforwardData ℓ k E.val).isIso_exchange_triangleShriekTriangle
    (triangleOfCompactifications _ _ _ hd)
  have hbG : IsIso (((Etale.unboundedCompactSupportFormalism
      (integersModPowCoeff.{u} ℓ E.val n)).toSepFinType k).baseChange
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).p₁
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).q
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).i₂
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).r
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).w) :=
    CompactSupportFormalism.HasBaseChange.isIso_baseChange
      (F := Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n))
      (triangleOfCompactifications _ _ _ hd).isPullback
  have hxG : IsIso (((Etale.unboundedCompactSupportFormalism
      (integersModPowCoeff.{u} ℓ E.val n)).toSepFinType k).exchange
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).p₁
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).q
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).i₂
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).r
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)).w) :=
    CompactSupportFormalism.HasProperExchange.isIso_exchange
      (F := Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n))
      (triangleOfCompactifications _ _ _ hd).isPullback
  have hTsc : NatTrans.SquareCompatible
      (Functor.pasteSquareIso (etaleReductionShriekIso ℓ E n (compactificationOverField f))
        (etaleReductionShriekIso ℓ E n (compactificationOverField g)))
      (etaleReductionShriekIso ℓ E n
        ((compactificationOverField f).overComp (compactificationOverField g) _))
      ((padicIntegersPushforwardData ℓ k E.val).exchangeFormalism.compIso
        (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd))).hom
      ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).compIso
        (triangleOfCompactifications _ _ _ hd)).hom :=
    (etaleReductionExchangeFormalismMorphism ℓ k E n).squareCompatible_compIso
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd))
  have h₂ := squareCompatible_etaleReductionShriekIso_shriekIso ℓ E n
    (compactificationOverField (f ≫ g))
    ((compactificationOverField f).overComp (compactificationOverField g)
      (Compactification.exists_isPullback_overG_overI (compactificationOverField f)
        (compactificationOverField g)).choose)
  have h₀ := h₂.comp (NatTrans.SquareCompatible.inv
    (e := (padicIntegersPushforwardData ℓ k E.val).exchangeFormalism.compIso
      (triangleShriekTriangle (triangleOfCompactifications _ _ _ hd)))
    (e' := (Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).compIso
      (triangleOfCompactifications _ _ _ hd)) hTsc)
  have h₁ := h₀.trans_isoWhiskerLeft
    ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).shriekIso
      (compactificationOverField (f ≫ g)) (HasCompactification.compactification (f ≫ g).left))
    (NatIso.hcomp
      ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).shriekIso
        (compactificationOverField f) (HasCompactification.compactification f.left))
      ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).shriekIso
        (compactificationOverField g) (HasCompactification.compactification g.left)))
  have hint := boundedConstructibleLowerShriekComp_padicIntegers_eq_pushforwardData ℓ E k f g
  have hC0 := (padicIntegersPushforwardData ℓ k E.val).lowerShriekCompOfCompactifications_hom_eq
    _ _ _ hd (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val)
  refine NatTrans.SquareCompatible.of_eq (NatTrans.SquareCompatible.of_eq_natTrans h₁ ?_ ?_)
    rfl ?_
  · rw [hint, hC0]
  · have key := (Etale.rightDerivedLowerShriekCompIsoOfEq_hom_eq_compIso
      (integersModPowCoeff.{u} ℓ E.val n) f.left g.left
      (f ≫ g).left rfl (triangleOfCompactifications _ _ _ hd)
      (compactificationOverField (f ≫ g))).symm
    simp only [Category.assoc] at key ⊢
    exact key
  · exact (Functor.pasteSquareIso_trans_isoWhiskerLeft _ _ _ _).symm

end Composition

end AlgebraicGeometry.ProEtale.CondensedRing
