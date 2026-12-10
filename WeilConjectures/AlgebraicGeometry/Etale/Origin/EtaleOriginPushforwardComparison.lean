/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginPullbackComparison
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerStarComparisonMate
public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Mates
public import WeilConjectures.CategoryTheory.Adjunction.MateCompCoherence

/-!
# The étale to pro-étale comparison and derived direct image

Let `C` be the comparison from étale to pro-étale constant finite coefficients `A`
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparison`). For `g : Z ⟶ Y`, the
comparison intertwines the derived pullbacks
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPullbackIso`). We define
the corresponding comparison `C (Rg_* M) ⟶ Rg_* (C M)` of derived direct images as its mate under
the derived adjunctions `Lg^* ⊣ Rg_*`, so that it is compatible with the units and counits of these
adjunctions, and show that it is invertible on bounded below complexes when `g` is quasi-compact
and quasi-separated.

## Main definitions

* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPushforward`: the
  comparison of derived direct images.
* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPushforwardPlusIso`: the
  comparison on bounded below complexes, as an isomorphism.

## Main statements

* `AlgebraicGeometry.ProEtale.unit_comp_finiteCoefficientIntrinsicDerivedComparisonPushforward_app`
  and `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPushforward_counit`:
  compatibility with the units and counits.
* `AlgebraicGeometry.ProEtale.isIso_finiteCoefficientIntrinsicDerivedComparisonPushforward_app`:
  invertibility on bounded below complexes.

## Implementation details

The comparison `C` is the derived functor of the comparison `ν^*` from étale to pro-étale sheaves
followed by the realization of pro-étale sheaves of `A`-modules as modules over the constant ring
sheaf, an equivalence. Accordingly, the commutation with pullbacks is the horizontal composite of
the commutation for `ν^*` (`AlgebraicGeometry.ProEtale.derivedComparisonUpperStarUpperStarIso`)
and of a commutation for the realization, up to the identification of pro-étale pullbacks
`AlgebraicGeometry.Scheme.openSquareDerivedPullbackModel`. The mate of the first one is inverse
to the comparison of derived direct images on bounded below complexes
(`AlgebraicGeometry.ProEtale.rightDerivedLowerStarComparisonIso_inv_app`); the mate of the second
one is invertible, since its horizontal functors are equivalences
(`CategoryTheory.isIso_mateEquiv_of_isEquivalence`).
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor CategoryTheory.TwoSquare

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] [Finite A] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The comparison `C (Rg_* M) ⟶ Rg_* (C M)` of the étale and the pro-étale constant-ring derived
direct images along `g`: the mate of the inverse of
`finiteCoefficientIntrinsicDerivedComparisonPullbackIso` under the derived adjunctions
`Lg^* ⊣ Rg_*`. -/
def finiteCoefficientIntrinsicDerivedComparisonPushforward :
    (Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g).rightDerivedFunctor ⋙
        finiteCoefficientIntrinsicDerivedComparison Y A ⟶
      finiteCoefficientIntrinsicDerivedComparison Z A ⋙
        (proEtaleConstantRingPushforward A g).rightDerivedFunctor :=
  mateEquiv (Etale.derivedUpperStarLowerStarAdjunction _ g)
    (proEtaleConstantRingAdjunction A g).mapDerivedCategoryRightDerivedAdjunction
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A g).inv

/-- The comparison of derived direct images carries the unit `K ⟶ Rg_* Lg^* K` of the étale
adjunction to the unit of the pro-étale constant-ring adjunction. -/
@[reassoc]
theorem unit_comp_finiteCoefficientIntrinsicDerivedComparisonPushforward_app
    (K : FiniteCoefficientEtaleDerivedCategory Y (ULift.{u + 1, u} A)) :
    (finiteCoefficientIntrinsicDerivedComparison Y A).map
        ((Etale.derivedUpperStarLowerStarAdjunction _ g).unit.app K) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPushforward A g).app
        ((L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g)).obj K) =
      (proEtaleConstantRingAdjunction A g).mapDerivedCategoryRightDerivedAdjunction.unit.app
          ((finiteCoefficientIntrinsicDerivedComparison Y A).obj K) ≫
        (proEtaleConstantRingPushforward A g).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A g).inv.app K) :=
  unit_mateEquiv _ _ _ K

/-- The comparison of derived direct images carries the counit `Lg^* Rg_* M ⟶ M` of the étale
adjunction to the counit of the pro-étale constant-ring adjunction. -/
@[reassoc]
theorem finiteCoefficientIntrinsicDerivedComparisonPushforward_counit
    (M : FiniteCoefficientEtaleDerivedCategory Z (ULift.{u + 1, u} A)) :
    (proEtaleConstantRingDerivedPullback A g).map
        ((finiteCoefficientIntrinsicDerivedComparisonPushforward A g).app M) ≫
      (proEtaleConstantRingAdjunction A g).mapDerivedCategoryRightDerivedAdjunction.counit.app
        ((finiteCoefficientIntrinsicDerivedComparison Z A).obj M) =
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A g).inv.app
          ((Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g).rightDerivedFunctor.obj M) ≫
        (finiteCoefficientIntrinsicDerivedComparison Z A).map
          ((Etale.derivedUpperStarLowerStarAdjunction _ g).counit.app M) :=
  mateEquiv_counit _ _ _ M

/-- The commutation of the realization of pro-étale sheaves of `A`-modules as modules over the
constant ring sheaf with the derived pullbacks. -/
private def realizationPullbackSquare :
    TwoSquare (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory
      (L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g))
      (sfIntrinsicDerivedPullback A g)
      (sfIntrinsicModuleEquivalence Z A).functor.mapDerivedCategory :=
  (sfIntrinsicDerivedPullbackSquare A g).inv ≫
    Functor.whiskerRight
      (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g).inv
      (sfIntrinsicModuleEquivalence Z A).functor.mapDerivedCategory

private theorem finiteCoefficientIntrinsicDerivedComparisonPullbackIso_inv_eq :
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A g).inv =
      Functor.whiskerLeft _ (openSquareDerivedPullbackModel A g).hom ≫
      (((derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g).hom ≫ₕ
        realizationPullbackSquare A g).whiskerTop
          (Functor.mapDerivedCategoryCompIso _ _).inv).whiskerBottom
        (Functor.mapDerivedCategoryCompIso _ _).hom := by
  ext K
  simp [finiteCoefficientIntrinsicDerivedComparisonPullbackIso, realizationPullbackSquare,
    TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom]
  rfl

/-- The comparison `C (Rg_* M) ⟶ Rg_* (C M)` of derived direct images is invertible on bounded
below complexes `M` when `g` is quasi-compact and quasi-separated. -/
theorem isIso_finiteCoefficientIntrinsicDerivedComparisonPushforward_app [QuasiCompact g]
    [QuasiSeparated g]
    (M : DerivedCategory.Plus
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))) :
    IsIso ((finiteCoefficientIntrinsicDerivedComparisonPushforward A g).app M.obj) := by
  have : IsIso ((mateEquiv (Etale.derivedUpperStarLowerStarAdjunction _ g)
      (derivedUpperStarLowerStarAdjunction _ g)
      (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g).hom).app
        M.obj) := by
    rw [← rightDerivedLowerStarComparisonIso_inv_app]
    infer_instance
  have : IsIso (realizationPullbackSquare A g) := by
    unfold realizationPullbackSquare
    infer_instance
  have : (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.IsEquivalence :=
    inferInstanceAs (sfIntrinsicDerivedEquivalence Y A).functor.IsEquivalence
  have : (sfIntrinsicModuleEquivalence Z A).functor.mapDerivedCategory.IsEquivalence :=
    inferInstanceAs (sfIntrinsicDerivedEquivalence Z A).functor.IsEquivalence
  have := isIso_mateEquiv_of_isEquivalence (derivedUpperStarLowerStarAdjunction _ g)
    ((proEtaleConstantRingAdjunction A g).mapDerivedCategoryRightDerivedAdjunction.ofNatIsoLeft
      (openSquareDerivedPullbackModel A g)) (realizationPullbackSquare A g)
  unfold finiteCoefficientIntrinsicDerivedComparisonPushforward
  rw [finiteCoefficientIntrinsicDerivedComparisonPullbackIso_inv_eq]
  erw [← mateEquiv_ofNatIsoLeft_right]
  rw [mateEquiv_whiskerTop_whiskerBottom,
    mateEquiv_vcomp _ (derivedUpperStarLowerStarAdjunction _ g)]
  simp only [TwoSquare.whiskerLeft, TwoSquare.whiskerRight, TwoSquare.vComp, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app]
  infer_instance

/-- The comparison `C (Rg_* M) ≅ Rg_* (C M)` of derived direct images on bounded below complexes,
for `g` quasi-compact and quasi-separated. -/
def finiteCoefficientIntrinsicDerivedComparisonPushforwardPlusIso [QuasiCompact g]
    [QuasiSeparated g] :
    DerivedCategory.Plus.ι ⋙
        (Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g).rightDerivedFunctor ⋙
          finiteCoefficientIntrinsicDerivedComparison Y A ≅
      DerivedCategory.Plus.ι ⋙ finiteCoefficientIntrinsicDerivedComparison Z A ⋙
        (proEtaleConstantRingPushforward A g).rightDerivedFunctor :=
  NatIso.ofComponents
    (fun M ↦ haveI := isIso_finiteCoefficientIntrinsicDerivedComparisonPushforward_app A g M
      asIso ((finiteCoefficientIntrinsicDerivedComparisonPushforward A g).app M.obj))
    (fun f ↦ (finiteCoefficientIntrinsicDerivedComparisonPushforward A g).naturality f.hom)

@[simp]
theorem finiteCoefficientIntrinsicDerivedComparisonPushforwardPlusIso_hom_app [QuasiCompact g]
    [QuasiSeparated g]
    (M : DerivedCategory.Plus
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))) :
    (finiteCoefficientIntrinsicDerivedComparisonPushforwardPlusIso A g).hom.app M =
      (finiteCoefficientIntrinsicDerivedComparisonPushforward A g).app M.obj :=
  rfl

end AlgebraicGeometry.ProEtale
