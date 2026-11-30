/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.EtaleReductionProperBaseChange

/-!
# Smooth base change for `Rf^!` with `𝒪_E`-coefficients

For a cartesian square of separated `k`-schemes of finite type
```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```
with `f` smooth of relative dimension `d` and `g` arbitrary, the exceptional base change map
`Lg'^* Rf^! P ⟶ Rf'^! Lg^* P` with `𝒪_E`-coefficients
(`ProEtale.CondensedRing.PadicIntegersRingObj.upperShriekBaseChange`) is an isomorphism
(`PadicIntegersRingObj.isIso_upperShriekBaseChange_of_smoothOfRelativeDimension`).

## The argument

Let `f = j ≫ p` be the chosen compactification of `f` (`compactificationOverField`), with `j` an
open immersion and `p` proper, and let `f' = j' ≫ p'` be its base change along the square. By
definition, `Rf_! = j_! ⋙ Rp_*` and compact-support base change `Ex_!` for `f` is the pasting of the
base change of the extension by zero along `j` with proper base change for `p`, followed by the
comparison of the lower shrieks of the two compactifications of `f'`. Through `Rp_! ≅ Rp_*`, the
abstract pasting law `CategoryTheory.Adjunction.exceptionalBaseChange_paste` writes the exceptional
base change map for `f` as the one for the open immersion `j`, which is invertible, followed by
`Lj'^*` of the one for `p`
(`ProEtale.CondensedRing.PadicIntegersRingObj.isIso_upperShriekBaseChange_iff_isIso_upperStar_map`).

The latter is invertible after reduction modulo `ℓ`, read on the étale site: the canonical
comparisons of the reduction with `Rp_!` and `Rp'_!` are compatible with compact-support base change
(`ProEtale.CondensedRing.etaleReductionLowerShriekBaseChangeCompatible_of_isProper`), so the
reduction of the map is the étale exceptional base change map of `p`, which is invertible after
restriction along `j'` by smooth base change with finite coefficients
(`Etale.isIso_leftDerivedUpperStar_map_rightDerivedUpperShriekBaseChangeMap_of_isOpenImmersion`).
The reduction modulo `ℓ` reflects isomorphisms.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace CategoryTheory

variable {B C D B' C' D' : Type*} [Category* B] [Category* C] [Category* D] [Category* B']
  [Category* C'] [Category* D'] {J : B ⥤ C} {Ps Pl : C ⥤ D} {J' : B' ⥤ C'} {Ps' Pl' : C' ⥤ D'}
  {F' : B' ⥤ D'} {w : B ⥤ B'} {u : C ⥤ C'} {v : D ⥤ D'}

/-- A compact-support base change `J ⋙ Ps ⋙ v ⟶ w ⋙ F'` pasted from a base change
`BC : Ps ⋙ v ⟶ u ⋙ Ps'` and a base change `bcO : J ⋙ u ⟶ w ⋙ J'`, followed by an isomorphism
`ι : J' ⋙ Ps' ≅ F'`, is the pasting of `Ex : Pl ⋙ v ⟶ u ⋙ Pl'` and `bcO` through
`κ : Pl ≅ Ps`, `κ' : Pl' ≅ Ps'` and `ι`, provided `Ex` is `BC` through `κ` and `κ'`. -/
lemma comp_app_eq_map_comp_app_comp_map_of_whiskerLeft_eq (κ : Pl ≅ Ps) (κ' : Pl' ≅ Ps')
    (ι : J' ⋙ Ps' ≅ F') (BC : Ps ⋙ v ⟶ u ⋙ Ps') (bcO : J ⋙ u ⟶ w ⋙ J') (Ex : Pl ⋙ v ⟶ u ⋙ Pl')
    (hEx : Ex ≫ Functor.whiskerLeft u κ'.hom = Functor.whiskerRight κ.hom v ≫ BC) (M : B) :
    (((Functor.associator J Ps v).hom ≫ Functor.whiskerLeft J BC ≫
        (Functor.associator J u Ps').inv ≫ Functor.whiskerRight bcO Ps' ≫
        (Functor.associator w J' Ps').hom) ≫ Functor.whiskerLeft w ι.hom).app M ≫
      (ι.symm ≪≫ Functor.isoWhiskerLeft J' κ'.symm).hom.app (w.obj M) =
    v.map ((Functor.isoWhiskerLeft J κ.symm).hom.app M) ≫ Ex.app (J.obj M) ≫
      Pl'.map (bcO.app M) := by
  have h := NatTrans.congr_app hEx (J.obj M)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  have h' : Ex.app (J.obj M) = v.map (κ.hom.app (J.obj M)) ≫ BC.app (J.obj M) ≫
      κ'.inv.app (u.obj (J.obj M)) := by
    rw [← reassoc_of% h, Iso.hom_inv_id_app, Category.comp_id]
  simp [h', ← Functor.map_comp_assoc]

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

/-- **The exceptional base change map of the extension by zero is an isomorphism**: for a
cartesian square `a ≫ j = j' ≫ q` with `j` and `j'` open immersions, the exceptional base change
`La^* Lj^* N ⟶ Lj'^* Lq^* N` of the base change isomorphism `j_! ⋙ Lq^* ≅ La^* ⋙ j'_!` under the
adjunctions `j_! ⊣ Lj^*` and `j'_! ⊣ Lj'^*` is an isomorphism: it is the pullback comparison. -/
theorem isIso_exceptionalBaseChange_openImmersionLowerShriekBaseChangeIso
    {U Z U' Z' : Over (Spec (.of k))} [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [IsSeparated U.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [LocallyOfFiniteType U'.hom] [QuasiCompact U'.hom] [IsSeparated U'.hom]
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
    {j : U ⟶ Z} {q : Z' ⟶ Z} {j' : U' ⟶ Z'} {a : U' ⟶ U} [IsOpenImmersion j.left]
    [IsOpenImmersion j'.left] (sq : IsPullback a j' j q) (N : Dᵇc(Z.left)⟦Λ⟧) :
    IsIso (Adjunction.exceptionalBaseChange
      (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j)
      (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j')
      (boundedConstructibleOpenImmersionLowerShriekBaseChangeIso Λ ℓ sq).hom N) := by
  rw [Adjunction.exceptionalBaseChange_eq_of_exchangeLeft
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j')
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ j')
    (Iso.refl _) (Iso.refl _) _ (boundedConstructiblePullbackSquareComparison Λ ℓ sq.toCommSq.flip)
    (boundedConstructibleOpenImmersionLowerShriekBaseChange Λ ℓ sq.toCommSq)
    (boundedConstructibleOpenImmersionLowerShriekBaseChange_eq_exchangeLeft Λ ℓ sq.toCommSq)
    (fun K ↦ by simp [boundedConstructibleOpenImmersionLowerShriekBaseChangeIso]) N]
  infer_instance

namespace PadicIntegersRingObj

variable (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The exceptional base change map with `𝒪_E`-coefficients is the abstract exceptional base
change `Adjunction.exceptionalBaseChange` of the adjunctions `Rf_! ⊣ Rf^!` and `Rf'_! ⊣ Rf'^!`. -/
lemma upperShriekBaseChange_app_eq_exceptionalBaseChange (sq : IsPullback g' f' f g)
    (P : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq
    (PadicIntegersRingObj.upperShriekBaseChange ℓ E sq).app P =
      Adjunction.exceptionalBaseChange
        (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
        (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f')
        (boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq) P :=
  haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq
  (Adjunction.exceptionalBaseChange_eq_mateEquiv_app _ _ _ P).symm

/-- **The exceptional base change map and the chosen compactification**: let `f = j ≫ p` be the
chosen compactification of `f` and `f' = j' ≫ p'` its base change along the cartesian square
`sq`. Then the exceptional base change map `Lg'^* Rf^! P ⟶ Rf'^! Lg^* P` with `𝒪_E`-coefficients
is an isomorphism if and only if `Lj'^*` of the one of the proper square of `p` is. -/
theorem isIso_upperShriekBaseChange_iff_isIso_upperStar_map (sq : IsPullback g' f' f g)
    (P : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    IsIso ((PadicIntegersRingObj.upperShriekBaseChange ℓ E sq).app P) ↔
      IsIso ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ
        ((compactificationOverField f).ofIsPullback sq.overLeft).overI).map
        ((PadicIntegersRingObj.upperShriekBaseChange ℓ E
          ((compactificationOverField f).overBaseChange_isPullback_g sq)).app P)) := by
  have sqo := (compactificationOverField f).overBaseChange_isPullback_i sq
  have sqp := (compactificationOverField f).overBaseChange_isPullback_g sq
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sqp
  have h := Adjunction.exceptionalBaseChange_paste
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      (Profinite.padicIntegersRingObj ℓ E) ℓ (compactificationOverField f).overI)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E
      (compactificationOverField f).overG)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      (Profinite.padicIntegersRingObj ℓ E) ℓ
      ((compactificationOverField f).ofIsPullback sq.overLeft).overI)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E
      ((compactificationOverField f).ofIsPullback sq.overLeft).overG)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f')
    (Functor.isoWhiskerLeft _ (boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E
      (compactificationOverField f).overG).symm)
    ((boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers ℓ E
      ((compactificationOverField f).ofIsPullback sq.overLeft)
      (compactificationOverField f')).symm ≪≫
      Functor.isoWhiskerLeft _ (boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E
        ((compactificationOverField f).ofIsPullback sq.overLeft).overG).symm)
    (boundedConstructibleOpenImmersionLowerShriekBaseChangeIso
      (Profinite.padicIntegersRingObj ℓ E) ℓ sqo).hom
    (boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sqp)
    (boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq) (fun M ↦ ?_) P
  · have := isIso_exceptionalBaseChange_openImmersionLowerShriekBaseChangeIso
      (Profinite.padicIntegersRingObj ℓ E) ℓ sqo
      ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E
        (compactificationOverField f).overG).obj P)
    rw [upperShriekBaseChange_app_eq_exceptionalBaseChange,
      upperShriekBaseChange_app_eq_exceptionalBaseChange, ← isIso_comp_right_iff _
        ((conjugateIsoEquiv _ _ _).hom.app _), h, isIso_comp_left_iff, isIso_comp_left_iff]
  · rw [boundedConstructibleLowerShriekBaseChange_padicIntegers_eq,
      boundedConstructibleLowerShriekOfCompactificationBaseChangePasting_eq]
    exact comp_app_eq_map_comp_app_comp_map_of_whiskerLeft_eq _ _ _ _ _ _
      (boundedConstructibleLowerShriekBaseChange_padicIntegers_of_isProper ℓ E sqp) M

/-- **Smooth base change for `Rf^!` with `𝒪_E`-coefficients**: for a cartesian square
`g' ≫ f = f' ≫ g` of separated `k`-schemes of finite type with `f` smooth of relative dimension
`d` and `g` arbitrary, the exceptional base change map `Lg'^* Rf^! P ⟶ Rf'^! Lg^* P` with
`𝒪_E`-coefficients is an isomorphism. Through the chosen compactification `f = j ≫ p`, it is
`Lj'^*` of the map for the proper `p` (`isIso_upperShriekBaseChange_iff_isIso_upperStar_map`),
whose reduction modulo `ℓ` is the étale exceptional base change map of `p`, invertible after
restriction to the open part by smooth base change with finite coefficients. -/
theorem isIso_upperShriekBaseChange_of_smoothOfRelativeDimension (sq : IsPullback g' f' f g)
    (d : ℕ) [SmoothOfRelativeDimension d f.left]
    (P : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    IsIso ((PadicIntegersRingObj.upperShriekBaseChange ℓ E sq).app P) := by
  rw [isIso_upperShriekBaseChange_iff_isIso_upperStar_map]
  have sqo := (compactificationOverField f).overBaseChange_isPullback_i sq
  have sqp := (compactificationOverField f).overBaseChange_isPullback_g sq
  have := isNoetherian_of_locallyOfFiniteType Y.hom
  have := isNoetherian_of_locallyOfFiniteType (compactificationOverField f).overObj.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E 1) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have := HasCompactification.of_over (compactificationOverField f).overI
  have := HasCompactification.of_over (compactificationOverField f).overG
  have := HasCompactification.of_over
    ((compactificationOverField f).overI ≫ (compactificationOverField f).overG)
  have := HasCompactification.of_over ((compactificationOverField f).ofIsPullback sq.overLeft).overI
  have := HasCompactification.of_over ((compactificationOverField f).ofIsPullback sq.overLeft).overG
  have := HasCompactification.of_over
    (((compactificationOverField f).ofIsPullback sq.overLeft).overI ≫
      ((compactificationOverField f).ofIsPullback sq.overLeft).overG)
  have : SmoothOfRelativeDimension d
      ((compactificationOverField f).overI.left ≫ (compactificationOverField f).overG.left) := by
    rw [← Over.comp_left, (compactificationOverField f).overI_overG]
    infer_instance
  have hét :=
    Etale.isIso_leftDerivedUpperStar_map_rightDerivedUpperShriekBaseChangeMap_of_isOpenImmersion
    (integersModPowCoeff.{u} ℓ E 1) (compactificationOverField f).overI.left
    (compactificationOverField f).overG.left d sqp.overLeft sqo.overLeft
    ((etaleReduction ℓ E 1 Y).obj P)
  refine isIso_of_isIso_etaleReduction_map ℓ E one_ne_zero _
    ((NatIso.isIso_map_iff (etaleReductionUpperStarIso ℓ E 1
      ((compactificationOverField f).ofIsPullback sq.overLeft).overI) _).2 ?_)
  exact isIso_map_etaleReduction_map_upperShriekBaseChange_integral ℓ E sqp
    (etaleReductionLowerShriekIso ℓ E 1 (compactificationOverField f).overG)
    (etaleReductionLowerShriekIso ℓ E 1
      ((compactificationOverField f).ofIsPullback sq.overLeft).overG)
    (isIso_mateEquiv_etaleReductionLowerShriekIso ℓ E 1 (compactificationOverField f).overG)
    (isIso_mateEquiv_etaleReductionLowerShriekIso ℓ E 1
      ((compactificationOverField f).ofIsPullback sq.overLeft).overG)
    (etaleReductionLowerShriekBaseChangeCompatible_of_isProper ℓ E 1 sqp) P
    (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E 1))
      ((compactificationOverField f).ofIsPullback sq.overLeft).overI.left)) hét

end PadicIntegersRingObj

end AlgebraicGeometry.ProEtale.CondensedRing
