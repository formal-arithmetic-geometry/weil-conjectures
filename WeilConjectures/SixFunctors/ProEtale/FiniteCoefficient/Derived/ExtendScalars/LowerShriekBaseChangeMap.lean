/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerShriekBaseChange
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekBaseChange

/-!
# Derived scalar extension of the compact-support exchange map

Let `R ⟶ S` be a map of commutative rings and write `Ψ = - ⊗ᴸ_R S` for the derived extension of
scalars `L(sheafExtendScalars (algebraMap R S) X)` of pro-étale sheaves. For a cartesian square
`g' ≫ f = f' ≫ g` and a compactification `c` of `f`, the image under `Ψ` of the pro-étale
compact-support exchange map `Ex_!(c) : Lg^* Rf_!(c) ⟶ Rf'_!(c ×_Y Y') Lg'^*` with coefficients
`R` (`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekOfCompactificationBaseChangeMap`) at `K`
is isomorphic, as an arrow, to the exchange map with coefficients `S` at `Ψ K`, provided the base
change maps `Ψ R(c.g)_* ⟶ R(c.g)_* Ψ` and `Ψ R(c'.g)_* ⟶ R(c'.g)_* Ψ`
(`AlgebraicGeometry.ProEtale.rightDerivedLowerStarExtendScalarsMap`) are invertible at the
relevant objects. This follows from the commutative cube
`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekOfCompactificationBaseChange_extendScalars_app`.

No exactness of `Ψ` is needed: the statement applies for instance to `R ⟶ R ⧸ (ϖⁿ)`.

## Main results

- `AlgebraicGeometry.ProEtale.rightDerivedLowerShriekOfCompactificationBaseChangeMap_eq`: the
  exchange map `Ex_!(c)` is the exchange map along the compatible compactifications `c` and
  `c ×_Y Y'`.
- `nonempty_arrowIso_extendScalars_rightDerivedLowerShriekOfCompactificationBaseChange`:
  the arrow comparison for compatible compactifications.
- `nonempty_arrowIso_extendScalars_rightDerivedLowerShriekOfCompactificationBaseChangeMap`:
  the arrow comparison for `Ex_!(c)`.
-/

@[expose] public section

universe u' u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The exchange map `Ex_!(c)` along a cartesian square and a compactification `c` is the
compact-support exchange map along the compatible compactifications `c` and `c ×_Y Y'`
(`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekOfCompactificationBaseChange`). -/
lemma rightDerivedLowerShriekOfCompactificationBaseChangeMap_eq
    (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
    [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
    [Abelian.HasFunctorialFlatResolution A] (sq : IsPullback g' f' f g) (c : Compactification f) :
    rightDerivedLowerShriekOfCompactificationBaseChangeMap A sq c =
      rightDerivedLowerShriekOfCompactificationBaseChange A c (c.ofIsPullback sq)
        (c.isPullback_i_ofIsPullback sq) (c.isPullback_g_ofIsPullback sq).flip.toCommSq := by
  ext K
  simp [rightDerivedLowerShriekOfCompactificationBaseChangeMap,
    rightDerivedLowerShriekOfCompactificationBaseChange,
    rightDerivedLowerShriekOfCompactificationBaseChangeIso,
    leftDerivedUpperStarOpenImmersionLowerShriekBaseChangeIso]

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S]

/-- **Derived scalar extension of the compact-support exchange map**, for compatible
compactifications `c` of `f` and `c'` of `f'`: if the base change maps
`Ψ R(c.g)_* ⟶ R(c.g)_* Ψ` at `(c.i)_! K` and `Ψ R(c'.g)_* ⟶ R(c'.g)_* Ψ` at `(c'.i)_! Lg'^* K`
are isomorphisms, then `Ψ (Ex_! K)` and `Ex_! (Ψ K)` are isomorphic arrows. -/
theorem nonempty_arrowIso_extendScalars_rightDerivedLowerShriekOfCompactificationBaseChange
    (c : Compactification f) (c' : Compactification f') {gZ : c'.Z ⟶ c.Z}
    (hi : IsPullback g' c'.i c.i gZ) (hg : CommSq gZ c'.g c.g g)
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} R)))
    (h : IsIso ((rightDerivedLowerStarExtendScalarsMap R S c.g).app
      (D((c.i)_!open[ModuleCat.{u + 1} R]).obj K)))
    (h' : IsIso ((rightDerivedLowerStarExtendScalarsMap R S c'.g).app
      (D((c'.i)_!open[ModuleCat.{u + 1} R]).obj (L((g')^*[ModuleCat.{u + 1} R]).obj K)))) :
    Nonempty (Arrow.mk ((L(sheafExtendScalars (algebraMap R S) Y')).map
        ((rightDerivedLowerShriekOfCompactificationBaseChange (ModuleCat.{u + 1} R) c c' hi
          hg).app K)) ≅
      Arrow.mk ((rightDerivedLowerShriekOfCompactificationBaseChange (ModuleCat.{u + 1} S) c c'
        hi hg).app ((L(sheafExtendScalars (algebraMap R S) X)).obj K))) := by
  have : IsIso ((rightDerivedLowerShriekOfCompactificationExtendScalarsMap R S c).app K) := by
    rw [rightDerivedLowerShriekOfCompactificationExtendScalarsMap_app]
    infer_instance
  have : IsIso ((rightDerivedLowerShriekOfCompactificationExtendScalarsMap R S c').app
      (L((g')^*[ModuleCat.{u + 1} R]).obj K)) := by
    rw [rightDerivedLowerShriekOfCompactificationExtendScalarsMap_app]
    infer_instance
  refine ⟨Arrow.isoMk
    (((leftDerivedUpperStarExtendScalarsIso R S g).app _).symm ≪≫
      L((g)^*[ModuleCat.{u + 1} S]).mapIso
        (asIso ((rightDerivedLowerShriekOfCompactificationExtendScalarsMap R S c).app K)))
    (asIso ((rightDerivedLowerShriekOfCompactificationExtendScalarsMap R S c').app
        (L((g')^*[ModuleCat.{u + 1} R]).obj K)) ≪≫
      Rf_!(c')[ModuleCat.{u + 1} S].mapIso
        ((leftDerivedUpperStarExtendScalarsIso R S g').app K).symm) ?_⟩
  have hc := rightDerivedLowerShriekOfCompactificationBaseChange_extendScalars_app R S c c' hi hg K
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Iso.app_inv,
    Arrow.mk_hom, Category.assoc]
  rw [← cancel_epi ((leftDerivedUpperStarExtendScalarsIso R S g).hom.app _),
    ← cancel_mono (Rf_!(c')[ModuleCat.{u + 1} S].map
      ((leftDerivedUpperStarExtendScalarsIso R S g').hom.app K))]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact hc.symm

/-- **Derived scalar extension of the compact-support exchange map** `Ex_!(c)`: for a cartesian
square `g' ≫ f = f' ≫ g` and a compactification `c` of `f` with base change `c' = c ×_Y Y'`, if
the base change maps `Ψ R(c.g)_* ⟶ R(c.g)_* Ψ` at `(c.i)_! K` and `Ψ R(c'.g)_* ⟶ R(c'.g)_* Ψ`
at `(c'.i)_! Lg'^* K` are isomorphisms, then `Ψ (Ex_!(c) K)` and `Ex_!(c) (Ψ K)` are isomorphic
arrows. -/
theorem nonempty_arrowIso_extendScalars_rightDerivedLowerShriekOfCompactificationBaseChangeMap
    (sq : IsPullback g' f' f g) (c : Compactification f)
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} R)))
    (h : IsIso ((rightDerivedLowerStarExtendScalarsMap R S c.g).app
      (D((c.i)_!open[ModuleCat.{u + 1} R]).obj K)))
    (h' : IsIso ((rightDerivedLowerStarExtendScalarsMap R S (c.ofIsPullback sq).g).app
      (D(((c.ofIsPullback sq).i)_!open[ModuleCat.{u + 1} R]).obj
        (L((g')^*[ModuleCat.{u + 1} R]).obj K)))) :
    Nonempty (Arrow.mk ((L(sheafExtendScalars (algebraMap R S) Y')).map
        ((rightDerivedLowerShriekOfCompactificationBaseChangeMap (ModuleCat.{u + 1} R) sq c).app
          K)) ≅
      Arrow.mk ((rightDerivedLowerShriekOfCompactificationBaseChangeMap (ModuleCat.{u + 1} S) sq
        c).app ((L(sheafExtendScalars (algebraMap R S) X)).obj K))) := by
  rw [rightDerivedLowerShriekOfCompactificationBaseChangeMap_eq,
    rightDerivedLowerShriekOfCompactificationBaseChangeMap_eq]
  exact nonempty_arrowIso_extendScalars_rightDerivedLowerShriekOfCompactificationBaseChange
    R S c _ _ _ K h h'

end AlgebraicGeometry.ProEtale
