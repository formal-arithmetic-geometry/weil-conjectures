/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.BaseChange.UnboundedComparisonBaseChange
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar
public import WeilConjectures.SixFunctors.ProEtale.Comparison.UpperStarUnit
public import WeilConjectures.AlgebraicGeometry.ProEtale.Proper.ProEtaleProperOpenComparison
public import WeilConjectures.AlgebraicGeometry.SmoothPurity.FixSiteOpenExchange
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekBaseChange
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.OpenLowerShriekBaseChangeMate
import WeilConjectures.AlgebraicGeometry.Open.OpenComparisonUnitNormalization
import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# Transport of units along the site comparison

For finite coefficients `B = ModuleCat Λ` we record how the comparison `ν^*` from the étale to the
pro-étale site intertwines the units of the derived adjunctions on unbounded derived categories.

* `leftDerivedUpperStarComparisonIsoUnbounded_unit`: for `g : Z ⟶ Y`, `ν_Y^*` of the étale unit
  of `Lg^* ⊣ Rg_*` followed by `unboundedDirectImageComparisonMap` is the pro-étale unit followed
  by `Rg_*` of the pullback comparison.
* `leftDerivedUpperStarComparisonIsoUnbounded_eq`: the pullback comparison
  `leftDerivedUpperStarComparisonIsoUnbounded` is the inverse of
  `derivedComparisonUpperStarUpperStarIso`.
* `ι_map_properOpenSiteExtensionIso_hom_app`: the bounded below extension comparison
  `properOpenSiteExtensionIso` is the restriction of the unbounded `fixSiteOpenComparison`.
* `comparisonUpperStar_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit`: for an
  open immersion `j`, `ν^*` intertwines the units of `D(j_!) ⊣ Lj^*` through
  `leftDerivedUpperStarComparisonIsoUnbounded` and `fixSiteOpenComparison`.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- Unit compatibility of the unbounded comparison of direct images: for `L ∈ D(Y_ét, Λ)`, the
composite `ν_Y^* L ⟶ ν_Y^* Rg_* Lg^* L ⟶ Rg_* ν_Z^* Lg^* L` of `ν_Y^*` of the étale unit with
`unboundedDirectImageComparisonMap` is the pro-étale unit `ν_Y^* L ⟶ Rg_* Lg^* ν_Y^* L` followed
by `Rg_*` of the pullback comparison `Lg^* ν_Y^* ≅ ν_Z^* Lg^*`. -/
theorem leftDerivedUpperStarComparisonIsoUnbounded_unit {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    D(ν^*(Y)[ModuleCat.{u + 1} Λ]).map
        ((Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app L) ≫
      unboundedDirectImageComparisonMap Λ g
        ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) g)).obj L) =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app
        (D(ν^*(Y)[ModuleCat.{u + 1} Λ]).obj L) ≫
      (ProEtale.lowerStar (ModuleCat.{u + 1} Λ) g).rightDerivedFunctor.map
        ((leftDerivedUpperStarComparisonIsoUnbounded Λ g).inv.app L) := by
  let adj := derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g
  let adjE := Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g
  let β := leftDerivedUpperStarComparisonIsoUnbounded Λ g
  apply (adj.homEquiv _ _).symm.injective
  have hc (K : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) g).map
          (unboundedDirectImageComparisonMap Λ g K) ≫
        adj.counit.app (D(ν^*(Z)[ModuleCat.{u + 1} Λ]).obj K) =
      β.inv.app _ ≫ D(ν^*(Z)[ModuleCat.{u + 1} Λ]).map (adjE.counit.app K) := by
    rw [← leftDerivedUpperStarComparisonIsoUnbounded_counit]
    exact (β.inv_hom_id_app_assoc _ _).symm
  simp only [Adjunction.homEquiv_counit, Functor.id_obj]
  rw [Functor.map_comp, Category.assoc, hc, Functor.map_comp, Category.assoc,
    adj.counit_naturality, adj.left_triangle_components_assoc]
  have hβ := β.inv.naturality (adjE.unit.app L)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hβ
  rw [← Category.assoc, hβ, Category.assoc, ← Functor.map_comp]
  erw [adjE.left_triangle_components]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The unbounded pullback comparison `Lg^* ν_Y^* ≅ ν_Z^* Lg^*`
(`leftDerivedUpperStarComparisonIsoUnbounded`) is the inverse of
`derivedComparisonUpperStarUpperStarIso`. -/
theorem leftDerivedUpperStarComparisonIsoUnbounded_eq {Z Y : Scheme.{u}} (g : Z ⟶ Y) :
    leftDerivedUpperStarComparisonIsoUnbounded Λ g =
      (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).symm := by
  ext M
  simp [leftDerivedUpperStarComparisonIsoUnbounded, derivedComparisonUpperStarUpperStarIso,
    comparisonUpperStarCompUpperStarIso_eq, Functor.mapDerivedCategoryNatIso_symm]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The bounded below site comparison for extension by zero `properOpenSiteExtensionIso` is the
restriction to `D⁺` of the unbounded one `fixSiteOpenComparison`. -/
theorem ι_map_properOpenSiteExtensionIso_hom_app [Finite Λ] {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j]
    (K : DerivedCategory.Plus (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    DerivedCategory.Plus.ι.map ((properOpenSiteExtensionIso Λ j).hom.app K) =
      (fixSiteOpenComparison Λ j).hom.app (DerivedCategory.Plus.ι.obj K) := by
  let R := Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) j
  let G := comparisonUpperStar (ModuleCat.{u + 1} Λ) X
  have hi : DerivedCategory.Plus.ι.map
      ((Functor.mapDerivedCategoryPlusCompIso R G).inv.app K) =
      (Functor.mapDerivedCategoryCompIso R G).hom.app (DerivedCategory.Plus.ι.obj K) := by
    apply (cancel_mono ((Functor.mapDerivedCategoryCompIso R G).inv.app
      (DerivedCategory.Plus.ι.obj K))).mp
    rw [← Functor.ι_map_mapDerivedCategoryPlusCompIso_hom_app R G K, ← Functor.map_comp,
      Functor.ι_map_mapDerivedCategoryPlusCompIso_hom_app]
    simp
    rfl
  simp only [properOpenSiteExtensionIso, fixSiteOpenComparison, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.map_comp, Functor.ι_map_mapDerivedCategoryPlusNatIso_hom_app,
    Functor.ι_map_mapDerivedCategoryPlusCompIso_hom_app]
  erw [hi]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The sheaf-level open unit compatibility: `ν_U^*` of the étale unit of `j_! ⊣ j^*`, followed by
the pullback comparison and `j^*` of the extension comparison, is the pro-étale unit. -/
private theorem comparisonUpperStar_openImmersionLowerShriekUpperStarAdjunction_unit
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (comparisonUpperStar (ModuleCat.{u + 1} Λ) U).map
      ((Etale.openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1} Λ) j).unit.app F) ≫
    (comparisonUpperStarCompUpperStarIso (ModuleCat.{u + 1} Λ) j).inv.app
      ((Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) j).obj F) ≫
    (upperStar (ModuleCat.{u + 1} Λ) j).map
      ((openImmersionLowerShriekComparisonUpperStarIso
        (ModuleCat.{u + 1} Λ) j).hom.app F) =
    (openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app
      ((comparisonUpperStar (ModuleCat.{u + 1} Λ) U).obj F) := by
  have h := (openComparison_unit_normalization Λ j).2 F
  change _ ≫ (openComparisonRestrictionIso Λ j).hom.app _ ≫ _ = _ at h
  simp only [openComparisonRestrictionIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  let B := ModuleCat.{u + 1} Λ
  have he : (Etale.openImmersionLowerShriekUpperStarAdjunction B j).unit.app F =
      (Etale.openImmersionLowerShriekAdjunction B j).unit.app F ≫
      (Etale.upperStarIsoOpenImmersionRestriction B j).inv.app
        ((Etale.openImmersionLowerShriek B j).obj F) := rfl
  have hp : (openImmersionLowerShriekUpperStarAdjunction B j).unit.app
      ((comparisonUpperStar B U).obj F) =
      (openImmersionLowerShriekAdjunction B j).unit.app
        ((comparisonUpperStar B U).obj F) ≫
      (upperStarIsoOpenImmersionRestriction B j).inv.app _ := rfl
  rw [he, hp, Functor.map_comp]
  rw [← cancel_mono ((upperStarIsoOpenImmersionRestriction B j).hom.app _)]
  dsimp only [B, Functor.comp_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hn := (upperStarIsoOpenImmersionRestriction B j).hom.naturality
    ((openImmersionLowerShriekComparisonUpperStarIso B j).hom.app F)
  dsimp only [B, Functor.comp_obj] at hn
  erw [hn]
  simp only [Category.assoc] at h
  refine Eq.trans ?_ (Eq.trans h ?_) <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The derived open unit compatibility for the adjunctions `D(j_!) ⊣ D(j^*)`: `ν_U^*` of the
étale unit, followed by the pullback comparison and `D(j^*)` of `fixSiteOpenComparison`, is the
pro-étale unit. -/
private theorem comparisonUpperStar_mapDerivedCategoryAdjunction_unit [Finite Λ]
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (comparisonUpperStar (ModuleCat.{u + 1} Λ) U).mapDerivedCategory.map
      ((Etale.openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1} Λ) j).mapDerivedCategoryAdjunction.unit.app K) ≫
    (Functor.mapDerivedCategorySquareIso
        (comparisonUpperStarCompUpperStarIso (ModuleCat.{u + 1} Λ) j).symm).hom.app
      ((Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) j).mapDerivedCategory.obj K) ≫
    (upperStar (ModuleCat.{u + 1} Λ) j).mapDerivedCategory.map
      ((fixSiteOpenComparison Λ j).hom.app K) =
    (openImmersionLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1} Λ) j).mapDerivedCategoryAdjunction.unit.app
      ((comparisonUpperStar (ModuleCat.{u + 1} Λ) U).mapDerivedCategory.obj K) := by
  let B := ModuleCat.{u + 1} Λ
  let e := openImmersionLowerShriekComparisonUpperStarIso B j
  let a := (comparisonUpperStarCompUpperStarIso B j).symm
  have hu (F : Sheaf U.smallEtaleTopology B) :
      (openImmersionLowerShriekUpperStarAdjunction B j).unit.app
          ((comparisonUpperStar B U).obj F) ≫
        (upperStar B j).map (e.inv.app F) =
      (comparisonUpperStar B U).map
          ((Etale.openImmersionLowerShriekUpperStarAdjunction B j).unit.app F) ≫
        a.hom.app ((Etale.openImmersionLowerShriek B j).obj F) := by
    rw [← comparisonUpperStar_openImmersionLowerShriekUpperStarAdjunction_unit Λ j F]
    dsimp only [B, e, a]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have h := Adjunction.mapDerivedCategoryAdjunction_mate
    (Etale.openImmersionLowerShriekUpperStarAdjunction B j)
    (openImmersionLowerShriekUpperStarAdjunction B j) a e.symm hu K
  have hs : Functor.mapDerivedCategorySquareIso e.symm =
      (Functor.mapDerivedCategorySquareIso e).symm := by
    apply Iso.ext
    simp only [Functor.mapDerivedCategorySquareIso, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, Functor.mapDerivedCategoryNatIso_symm, Category.assoc]
  rw [hs] at h
  dsimp only [B, e, a] at h
  rw [← reassoc_of% h, ← Functor.map_comp]
  simp only [Iso.symm_hom]
  erw [Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Unbounded open unit compatibility, in the form of the adjunctions `D(j_!) ⊣ Lj^*`: for
`K ∈ D(U_ét, Λ)`, `ν_U^*` of the étale unit `K ⟶ Lj^* j_! K`, followed by the pullback comparison
`ν_U^* Lj^* ⟶ Lj^* ν_X^*` (`leftDerivedUpperStarComparisonIsoUnbounded`) and `Lj^*` of the
extension comparison `ν_X^* j_! ≅ j_! ν_U^*` (`fixSiteOpenComparison`), is the pro-étale unit
`ν_U^* K ⟶ Lj^* j_! ν_U^* K`. -/
theorem comparisonUpperStar_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit
    [Finite Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    D(ν^*(U)[ModuleCat.{u + 1} Λ]).map
        ((Etale.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ j).unit.app K) ≫
      (leftDerivedUpperStarComparisonIsoUnbounded Λ j).hom.app
        (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) j).obj K) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) j).map ((fixSiteOpenComparison Λ j).hom.app K) =
    (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ)
        j).unit.app (D(ν^*(U)[ModuleCat.{u + 1} Λ]).obj K) := by
  simp only [Etale.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction,
    derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction, Adjunction.ofNatIsoRight_unit,
    NatTrans.comp_app, Functor.whiskerLeft_app, Iso.symm_hom,
    leftDerivedUpperStarComparisonIsoUnbounded, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc _ ((Etale.leftDerivedUpperStarIsoMapDerivedCategory
      (ModuleCat.{u + 1} Λ) j).inv.app _), Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [← (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) j).inv.naturality
    ((fixSiteOpenComparison Λ j).hom.app K)]
  simp only [Etale.derivedOpenImmersionLowerShriekUpperStarAdjunction,
    derivedOpenImmersionLowerShriekUpperStarAdjunction]
  rw [← comparisonUpperStar_mapDerivedCategoryAdjunction_unit]
  simp [Functor.mapDerivedCategorySquareIso]

end AlgebraicGeometry.ProEtale
