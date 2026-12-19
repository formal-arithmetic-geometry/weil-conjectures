/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteP1Arrows
public import WeilConjectures.SixFunctors.Etale.Derived.Shift

/-!
# Derived inverse images of Ext classes

For `f : X ⟶ Y` and an Ext class `c ∈ Ext²(P, Q)` of étale sheaves of `A`-modules on `Y`, the
derived inverse image `Lf^*` of the derived map of `c` is the derived map of the abelian image
`c.mapExactFunctor f^*`, through the single-degree comparison
`AlgebraicGeometry.Etale.ordinaryFiniteSinglePullbackIso`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace AlgebraicGeometry.Etale

-- Elaborate with the instances cached in `DerivedCategoryModule`, as `ordinaryFinitePullback`
-- and `ordinaryFiniteSinglePullbackIso` are: the kernel then compares the derived functors term
-- for term instead of unfolding them.
attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian

/-- `Lf^*` of the derived map of an Ext class is the derived map of its abelian inverse image,
through the single-degree comparison `Lf^* (P[0]) ≅ (f^* P)[0]`. -/
theorem ordinaryFinitePullback_map_ext_hom (A : Type (u + 1)) [CommRing A]
    {X Y : Scheme.{u}} (f : X ⟶ Y) {P Q : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)}
    (c : Ext P Q 2) :
    (ordinaryFinitePullback A f).map c.hom ≫
        ((upperStar (ModuleCat.{u + 1} A) f).leftDerivedFunctor.commShiftIso (2 : ℤ)).hom.app _ ≫
        ((ordinaryFiniteSinglePullbackIso A f).hom.app Q)⟦(2 : ℤ)⟧' =
      (ordinaryFiniteSinglePullbackIso A f).hom.app P ≫
        (c.mapExactFunctor (upperStar (ModuleCat.{u + 1} A) f)).hom := by
  have : NatTrans.CommShift
      (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} A) f).hom ℤ := by
    have := Functor.CommShift.ofIso_compatibility
      (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} A) f).symm ℤ
    infer_instance
  have hc := NatTrans.shift_app_comm
    (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} A) f).hom (2 : ℤ)
    ((DerivedCategory.singleFunctor _ 0).obj Q)
  rw [Abelian.Ext.mapExactFunctor_hom]
  simp only [ordinaryFiniteSinglePullbackIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.map_comp]
  rw [ordinaryFiniteSingleExactPullbackIso_eq, Category.assoc, Iso.hom_inv_id_app_assoc,
    ShiftedHom.map, Category.assoc]
  have h1 :=
    (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} A) f).hom.naturality_assoc
      c.hom (((upperStar (ModuleCat.{u + 1} A) f).mapDerivedCategory.commShiftIso
        (2 : ℤ)).hom.app _ ≫ (((upperStar (ModuleCat.{u + 1} A) f).mapDerivedCategorySingleFunctor
          0).hom.app Q)⟦(2 : ℤ)⟧')
  erw [reassoc_of% hc]
  exact h1

end AlgebraicGeometry.Etale
