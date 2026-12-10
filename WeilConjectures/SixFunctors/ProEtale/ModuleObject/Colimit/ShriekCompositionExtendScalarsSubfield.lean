/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ConjugateIsoComp
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangeSubfield
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.ShriekCompositionPushforwardData

/-!
# The coefficient comparisons along `E ≤ F` for `Rf_!` and `f^!` and the composition of morphisms

For finite subextensions `E ≤ F` of `ℚ̄_ℓ / ℚ_ℓ`, the extension of scalars `T` along `E ⟶ F` and
composable morphisms `f : X ⟶ Y`, `g : Y ⟶ S` of separated schemes of finite type over `k`:

* the (Shriek) comparisons `Rf_! ⋙ T ≅ T ⋙ Rf_!`
  (`ProEtale.CondensedRing.boundedConstructibleLowerShriekExtendScalarsSubfieldIso`) are
  compatible with the composition isomorphisms `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!`
  (`squareCompatible_boundedConstructibleLowerShriekComp_extendScalarsSubfield`);
* consequently, the comparisons `f^! ⋙ T ⟶ T ⋙ f^!`
  (`ProEtale.CondensedRing.boundedConstructibleUpperShriekExtendScalarsSubfield`), the mates of
  the inverses of (Shriek), are compatible with the composition isomorphisms
  `R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!`, the conjugates of the former
  (`ProEtale.CondensedRing.boundedConstructibleUpperShriekComp_extendScalarsSubfield`).

The first statement is the instance, for the coefficient change
`ProEtale.CondensedRing.extendScalarsSubfieldCoefficientChange`, of the general compatibility
`ProEtale.CondensedRing.BoundedConstructibleCoefficientChange.squareCompatible_lowerShriekComp`,
the second follows from it by `CategoryTheory.mateEquiv_inv_app_comp_conjugateIsoEquiv'`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F) {k : Type u}
  [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] {X Y S : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
  [IsSeparated S.hom] (f : X ⟶ Y) (g : Y ⟶ S)

/-- **The (Shriek) comparison along `E ≤ F` is compatible with the composition of morphisms.**
For the extension of scalars `T` along `E ⟶ F`, the comparison
`R(f ≫ g)_! ⋙ T ≅ T ⋙ R(f ≫ g)_!` corresponds, under the composition isomorphisms
`R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` over `E` and over `F`, to the comparison pasted from those for `f`
and for `g`. -/
theorem squareCompatible_boundedConstructibleLowerShriekComp_extendScalarsSubfield :
    NatTrans.SquareCompatible
      (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h (f ≫ g))
      (Functor.pasteSquareIso (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f)
        (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h g))
      (boundedConstructibleLowerShriekComp ℓ E f g).hom
      (boundedConstructibleLowerShriekComp ℓ F f g).hom := by
  have H := (extendScalarsSubfieldCoefficientChange ℓ h k).squareCompatible_lowerShriekComp
    (isIsoRefinementPushforward_continuousMapPushforwardData ℓ k E)
    (isIsoExchange_continuousMapPushforwardData ℓ E k)
    (isIsoRefinementPushforward_continuousMapPushforwardData ℓ k F)
    (isIsoExchange_continuousMapPushforwardData ℓ F k) f g
  exact NatTrans.SquareCompatible.of_eq_natTrans (NatTrans.SquareCompatible.of_eq H
    (boundedConstructibleLowerShriekExtendScalarsSubfieldIso_eq_shriekOfCompactification ℓ h k
      (f ≫ g)).symm
    (congrArg₂ Functor.pasteSquareIso
      (boundedConstructibleLowerShriekExtendScalarsSubfieldIso_eq_shriekOfCompactification ℓ h k
        f).symm
      (boundedConstructibleLowerShriekExtendScalarsSubfieldIso_eq_shriekOfCompactification ℓ h k
        g).symm))
    (congrArg Iso.hom (boundedConstructibleLowerShriekComp_eq_lowerShriekComp ℓ E f g).symm)
    (congrArg Iso.hom (boundedConstructibleLowerShriekComp_eq_lowerShriekComp ℓ F f g).symm)

/-- The comparison for `f^!` along `E ≤ F` as the mate of the inverse of a two-square. -/
lemma boundedConstructibleUpperShriekExtendScalarsSubfield_eq_mateEquiv :
    boundedConstructibleUpperShriekExtendScalarsSubfield ℓ h f =
      mateEquiv (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
        (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F f)
        (TwoSquare.mk _ _ _ _
          (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f).inv) :=
  rfl

/-- **The `f^!` comparison along `E ≤ F` is compatible with the composition of morphisms.** For
the extension of scalars `T` along `E ⟶ F`, the comparison `R(f ≫ g)^! ⋙ T ⟶ T ⋙ R(f ≫ g)^!`
followed by the composition isomorphism `R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` over `F` equals the
composition isomorphism over `E` followed by the comparisons for `g` and for `f`. -/
theorem boundedConstructibleUpperShriekComp_extendScalarsSubfield
    (K : Dᵇc(S.left)⟦Profinite.continuousMapRingObj E⟧) :
    (boundedConstructibleExtendScalarsSubfield X.left ℓ h).map
        ((boundedConstructibleUpperShriekComp ℓ E f g).hom.app K) ≫
      (boundedConstructibleUpperShriekExtendScalarsSubfield ℓ h f).app
        ((ContinuousMapRingObj.boundedConstructibleUpperShriek ℓ E g).obj K) ≫
      (ContinuousMapRingObj.boundedConstructibleUpperShriek ℓ F f).map
        ((boundedConstructibleUpperShriekExtendScalarsSubfield ℓ h g).app K) =
    (boundedConstructibleUpperShriekExtendScalarsSubfield ℓ h (f ≫ g)).app K ≫
      (boundedConstructibleUpperShriekComp ℓ F f g).hom.app
        ((boundedConstructibleExtendScalarsSubfield S.left ℓ h).obj K) :=
  mateEquiv_inv_app_comp_conjugateIsoEquiv'
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E g)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E (f ≫ g))
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F f)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F g)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ F (f ≫ g))
    (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f)
    (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h g)
    (boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h (f ≫ g))
    (boundedConstructibleLowerShriekComp ℓ E f g) (boundedConstructibleLowerShriekComp ℓ F f g)
    (squareCompatible_boundedConstructibleLowerShriekComp_extendScalarsSubfield ℓ h f g)
    (boundedConstructibleUpperShriekExtendScalarsSubfield_eq_mateEquiv ℓ h f)
    (boundedConstructibleUpperShriekExtendScalarsSubfield_eq_mateEquiv ℓ h g)
    (boundedConstructibleUpperShriekExtendScalarsSubfield_eq_mateEquiv ℓ h (f ≫ g)) rfl rfl K

end AlgebraicGeometry.ProEtale.CondensedRing
