/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OrdinaryProperUnitInverseExchange
public import WeilConjectures.AlgebraicGeometry.Ordinary.OrdinarySupportedKummerBoundarySupplement
public import WeilConjectures.AlgebraicGeometry.EtaleExactExchangeComparison
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMateSingle

/-!
# The abelian closed exchange on the constant sheaf is the derived proper exchange

Let `w : D' ⟶ D`, `i' : D' ⟶ T'`, `i : D ⟶ T`, `v : T' ⟶ T` be a pullback square with `i` a
closed immersion. The abelian base change map `v^* i_* Λ_D ⟶ i'_* Λ_{D'}` on the constant sheaf
(`AlgebraicGeometry.Etale.supportedConstantExchange`), placed in degree zero, is the derived
proper base change isomorphism `Lv^* R i_* ≅ R i'_* Lw^*` on the constant complex.

## Main statements

- `AlgebraicGeometry.Etale.properExchange_inv_app_comp_supportedConstantExchange`
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

/-- The derived base change map of a square with closed immersions as vertical arrows is the
abelian base change map on sheaves placed in degree zero, through the single-degree
comparisons. -/
theorem derivedBaseChangeMap_app_singleFunctor (A : Type (u + 1)) [CommRing A]
    {D D' T T' : Scheme.{u}} {i : D ⟶ T} {i' : D' ⟶ T'} {v : T' ⟶ T} {w : D' ⟶ D}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq w i' i v)
    (M : Sheaf D.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    (derivedBaseChangeMap (ModuleCat.{u + 1} A) sq).app
        ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      (ordinaryFinitePushforward A i').map ((ordinaryFiniteSinglePullbackIso A w).hom.app M) ≫
      (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.app
        ((upperStar (ModuleCat.{u + 1} A) w).obj M) =
    (ordinaryFinitePullback A v).map
        ((lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso.hom.app M) ≫
      (ordinaryFiniteSinglePullbackIso A v).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map ((baseChangeMap (ModuleCat.{u + 1} A) sq).app M) := by
  have h := Adjunction.mateEquiv_mapDerivedCategory_app_singleFunctor
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) i')
    (squareUpperStarIso (ModuleCat.{u + 1} A) sq) M
  rw [derivedBaseChangeMap_eq_exact]
  simp only [ordinaryFiniteSinglePullbackIso, ordinaryFiniteSingleExactPullbackIso,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    ordinaryFinitePushforward, ordinaryFinitePullback, Functor.map_comp, Category.assoc]
  have hn := (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} A) v).hom.naturality
    ((lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso.hom.app M)
  erw [← Functor.map_comp_assoc (lowerStar (ModuleCat.{u + 1} A) i').rightDerivedFunctor,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hn]
  exact congrArg (_ ≫ ·) h

/-- The abelian base change map on the constant sheaf of a closed immersion, placed in degree
zero, is the derived proper base change isomorphism on the constant complex, through the
single-degree comparisons of `R i_*`, `R i'_*` and `Lv^*`. -/
theorem properExchange_inv_app_comp_supportedConstantExchange (A : Type (u + 1)) [CommRing A]
    [Finite A] {D D' T T' : Scheme.{u}} {i : D ⟶ T} {i' : D' ⟶ T'} {v : T' ⟶ T} {w : D' ⟶ D}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback w i' i v) :
    (ordinaryFinitePushforward A i').map (ordinaryFiniteUnitPullback A w).inv ≫
        (SfP1Transport.properExchange A sq).inv.app (ordinaryFiniteUnit A D) ≫
        (ordinaryFinitePullback A v).map
          ((lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso.hom.app
            (ordinaryFiniteConstant A D)) ≫
        (ordinaryFiniteSinglePullbackIso A v).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map
          (supportedConstantExchange A i i' v w sq.toCommSq) =
      (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.app
        (ordinaryFiniteConstant A D') := by
  rw [← cancel_epi ((SfP1Transport.properExchange A sq).hom.app (ordinaryFiniteUnit A D) ≫
    (ordinaryFinitePushforward A i').map (ordinaryFiniteUnitPullback A w).hom)]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
  have hρ :=
    (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.naturality
    ((Scheme.upperStarConstantSheafIso (ModuleCat.{u + 1} A) w).app (ModuleCat.of A A)).hom
  have hG := derivedBaseChangeMap_app_singleFunctor A sq.toCommSq (ordinaryFiniteConstant A D)
  rw [ordinaryFiniteUnitPullback_eq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, SfP1Transport.properExchange,
    asIso_hom, supportedConstantExchange, Functor.map_comp, Category.assoc]
  simp only [Iso.app_hom, Functor.comp_map] at hρ
  rw [← reassoc_of% hG]
  erw [hρ]
  rfl

end AlgebraicGeometry.Etale
