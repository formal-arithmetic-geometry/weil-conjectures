/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleLowerShriekCompactification
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUnitTransport
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportProperSquareCounit
public import WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedDirectImageComparisonMap

/-!
# Transport of the étale compactification unit to the pro-étale site

Let `e : X ⟶ Y` be étale with a compactification `c = (X ⟶[j] Z ⟶[p] Y)`, `W = Z ×_Y X` with
projections `q_Z : W ⟶ Z`, `q : W ⟶ X`, and finite coefficients `Λ`. We show that the comparison
`ν^*` from the étale to the pro-étale site carries the étale candidate unit
`K ⟶ Le^* Rf_!(c) K` (`AlgebraicGeometry.Etale.compactificationEtaleUnit`) to the pro-étale one
(`AlgebraicGeometry.ProEtale.compactificationEtaleUnit`), for `K` bounded below, modulo the
pullback comparison `leftDerivedUpperStarComparisonIsoUnbounded` and the compact-support site
comparison `compactSupportSiteComparison`. The proof treats the pieces of the unit separately:

* the unit of `Lq^* ⊣ Rq_*` (`leftDerivedUpperStarComparisonIsoUnbounded_unit`);
* the graph map, through `CategoryTheory.Adjunction.ambiTransfer_transport`
  (`AlgebraicGeometry.ProEtale.compactificationEtaleGraphMap_app_comparisonUpperStar`);
* proper base change
  (`inv_comparisonUpperStar_map_derivedBaseChangeMap_app_compactification`);
* the compact-support site comparison
  (`AlgebraicGeometry.ProEtale.compactSupportSiteComparison_inv_app_eq`).

## Main statements

- `AlgebraicGeometry.ProEtale.comparisonUpperStar_map_compactificationEtaleUnit_app`
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace ProEtale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- The inverse of the compact-support site comparison at `K` bounded below is the comparison
`ν^* Rp_* Dj_! K ⟶ Rp_* ν^* Dj_! K` (`unboundedDirectImageComparisonMap`) followed by `Rp_*` of
the extension comparison `ν^* Dj_! K ≅ Dj_! ν^* K` (`fixSiteOpenComparison`). -/
theorem compactSupportSiteComparison_inv_app_eq {X Y : Scheme.{u}} {f : X ⟶ Y}
    (c : Compactification f)
    (K₀ : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (compactSupportSiteComparison Λ c).inv.app K₀ =
      unboundedDirectImageComparisonMap Λ c.g
          (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) c.i).obj K₀.obj) ≫
        R(ProEtale.lowerStar (ModuleCat.{u + 1} Λ) c.g).map
          ((fixSiteOpenComparison Λ c.i).hom.app K₀.obj) := by
  rw [← Iso.app_inv, compactSupportSiteComparison_inv_app,
    fixedComparisonDirectImageMateι_app_eq, ι_map_properOpenSiteExtensionIso_hom_app]
  rfl

/-- The diagram chase behind `compactificationEtaleGraphIso_hom_app_comparisonUpperStar`, over
abstract morphisms, so that it is checked without unfolding the derived functors. -/
private lemma compactificationEtaleGraphIso_chase {C : Type*} [Category C]
    {x₀ x₁ x₂ x₃ x₄ y₁ y₂ z₁ z₂ z₃ z₄ w₁ w₂ : C}
    {S : x₀ ⟶ x₁} {U : x₁ ⟶ x₂} {G : x₂ ⟶ x₃} {H : x₃ ⟶ x₄} {P : y₁ ⟶ x₀} {Q : x₀ ⟶ y₁}
    {A : y₁ ⟶ y₂} {E₁ : y₂ ⟶ x₁} {E₂ : x₁ ⟶ z₁} {I : z₁ ⟶ z₂} {φ : z₂ ⟶ x₂} {G' : z₂ ⟶ z₃}
    {φ' : z₃ ⟶ x₃} {H' : z₃ ⟶ z₄} {φ'' : z₄ ⟶ x₄} {E₃ : z₁ ⟶ w₁} {B : w₁ ⟶ w₂} {J : w₂ ⟶ z₄}
    (h₁ : P ≫ S = A ≫ E₁) (h₂ : E₂ ≫ I ≫ φ = U) (h₃ : I ≫ G' ≫ H' = E₃ ≫ B ≫ J)
    (n₁ : φ ≫ G = G' ≫ φ') (n₂ : φ' ≫ H = H' ≫ φ'') (hQP : Q ≫ P = 𝟙 x₀) :
    S ≫ U ≫ G ≫ H = Q ≫ A ≫ E₁ ≫ E₂ ≫ E₃ ≫ B ≫ J ≫ φ'' := by
  rw [← h₂, ← Category.id_comp S, ← hQP]
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% n₁, n₂, reassoc_of% h₃]

variable {X Y : Scheme.{u}} (e : X ⟶ Y)
  (c : Compactification e)

/-- **`ν^*` carries the étale graph isomorphism to the pro-étale one**: the isomorphism
`Lσ^* Lq^* ≅ Lσ^* Lq_Z^* Dj_!` (`AlgebraicGeometry.ProEtale.compactificationEtaleGraphIso`) at
`ν^* K` is `ν^*` of the étale one at `K`
(`AlgebraicGeometry.Etale.compactificationEtaleGraphIso`), read through the pullback comparisons
`ν^* Lg^* ≅ Lg^* ν^*` (`leftDerivedUpperStarComparisonIsoUnbounded`) and the extension comparison
`ν^* Dj_! ≅ Dj_! ν^*` (`fixSiteOpenComparison`). -/
theorem compactificationEtaleGraphIso_hom_app_comparisonUpperStar
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (compactificationEtaleGraphIso Λ e c).hom.app (D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K) =
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) c.selfGraph).map
          ((leftDerivedUpperStarComparisonIsoUnbounded Λ (pullback.snd c.g e)).inv.app K) ≫
        (leftDerivedUpperStarComparisonIsoUnbounded Λ c.selfGraph).inv.app _ ≫
        D(ν^*(X)[ModuleCat.{u + 1} Λ]).map
          ((Etale.compactificationEtaleGraphIso Λ e c).hom.app K) ≫
        (leftDerivedUpperStarComparisonIsoUnbounded Λ c.selfGraph).hom.app _ ≫
        L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) c.selfGraph).map
          ((leftDerivedUpperStarComparisonIsoUnbounded Λ (pullback.fst c.g e)).hom.app
            (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) c.i).obj K) ≫
          L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) (pullback.fst c.g e)).map
            ((fixSiteOpenComparison Λ c.i).hom.app K)) := by
  have h1 := derivedComparisonUpperStarUpperStarIso_inv_app_compSectionIso (ModuleCat.{u + 1} Λ)
    c.selfGraph (pullback.snd c.g e) c.selfGraph_snd K
  have h2 := comparisonUpperStar_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit
    Λ c.i K
  have h3 := derivedComparisonUpperStarUpperStarIso_inv_app_comp (ModuleCat.{u + 1} Λ)
    c.selfGraph (pullback.fst c.g e) c.i c.selfGraph_fst.symm
    (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) c.i).obj K)
  simp only [leftDerivedUpperStarComparisonIsoUnbounded_eq, Iso.symm_hom, Iso.symm_inv] at h2 ⊢
  simp only [compactificationEtaleGraphIso, Etale.compactificationEtaleGraphIso, Iso.trans_hom,
    NatTrans.comp_app, asIso_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Iso.symm_hom, Functor.associator_inv_app, Category.comp_id, Functor.map_comp,
    Category.assoc]
  have n1 : L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) c.i).map
        ((fixSiteOpenComparison Λ c.i).hom.app K) ≫
      (leftDerivedUpperStarCongr (ModuleCat.{u + 1} Λ) c.selfGraph_fst.symm).hom.app
        (D((c.i)_!open[ModuleCat.{u + 1} Λ]).obj (D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K)) =
      (leftDerivedUpperStarCongr (ModuleCat.{u + 1} Λ) c.selfGraph_fst.symm).hom.app
        (D(ν^*(c.Z)[ModuleCat.{u + 1} Λ]).obj
          (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) c.i).obj K)) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) (c.selfGraph ≫ pullback.fst c.g e)).map
        ((fixSiteOpenComparison Λ c.i).hom.app K) :=
    (leftDerivedUpperStarCongr (ModuleCat.{u + 1} Λ) c.selfGraph_fst.symm).hom.naturality
      ((fixSiteOpenComparison Λ c.i).hom.app K)
  have n2 : L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) (c.selfGraph ≫ pullback.fst c.g e)).map
        ((fixSiteOpenComparison Λ c.i).hom.app K) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c.selfGraph (pullback.fst c.g e)).hom.app
        (D((c.i)_!open[ModuleCat.{u + 1} Λ]).obj (D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K)) =
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c.selfGraph (pullback.fst c.g e)).hom.app
        (D(ν^*(c.Z)[ModuleCat.{u + 1} Λ]).obj
          (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) c.i).obj K)) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) c.selfGraph).map
        (L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) (pullback.fst c.g e)).map
          ((fixSiteOpenComparison Λ c.i).hom.app K)) :=
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c.selfGraph
      (pullback.fst c.g e)).hom.naturality ((fixSiteOpenComparison Λ c.i).hom.app K)
  have hQP : L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) c.selfGraph).map
        ((derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) (pullback.snd c.g e)).hom.app
          K) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) c.selfGraph).map
        ((derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) (pullback.snd c.g e)).inv.app
          K) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  exact compactificationEtaleGraphIso_chase h1 h2 h3 n1 n2 hQP

/-- **`ν^*` carries the étale graph map to the pro-étale one**: for `K` on `X_ét`, `ν^*` of the
étale map `Lq^* K ⟶ Lq_Z^* Dj_! K` (`AlgebraicGeometry.Etale.compactificationEtaleGraphMap`),
read through the pullback comparisons and the extension comparison `fixSiteOpenComparison`, is
the pro-étale map at `ν^* K` (`AlgebraicGeometry.ProEtale.compactificationEtaleGraphMap`). This
is `CategoryTheory.Adjunction.ambiTransfer_transport`, with
`AlgebraicGeometry.ProEtale.compactificationEtaleGraphIso_hom_app_comparisonUpperStar`. -/
theorem compactificationEtaleGraphMap_app_comparisonUpperStar
    [_root_.AlgebraicGeometry.Etale e]
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComparisonIsoUnbounded Λ (pullback.snd c.g e)).inv.app K ≫
        D(ν^*(pullback c.g e)[ModuleCat.{u + 1} Λ]).map
          ((Etale.compactificationEtaleGraphMap Λ e c).app K) ≫
        (leftDerivedUpperStarComparisonIsoUnbounded Λ (pullback.fst c.g e)).hom.app
          (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) c.i).obj K) ≫
        L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) (pullback.fst c.g e)).map
          ((fixSiteOpenComparison Λ c.i).hom.app K) =
      (compactificationEtaleGraphMap Λ e c).app (D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K) := by
  have hT := Adjunction.ambiTransfer_transport
    (adj₁ := Etale.clopenUpperStarLowerShriekAdjunction Λ c.selfGraph)
    (adj₂ := Etale.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ c.selfGraph)
    (adj₁' := clopenUpperStarLowerShriekAdjunction Λ c.selfGraph)
    (adj₂' := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ c.selfGraph)
    (leftDerivedUpperStarComparisonIsoUnbounded Λ c.selfGraph)
    (fixSiteOpenComparison Λ c.selfGraph)
    (comparisonUpperStar_derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction_unit
      Λ c.selfGraph)
    (fun S ↦ by rw [Etale.clopenUpperStarLowerShriekAdjunction_counit_app, IsIso.inv_hom_id])
    (fun S ↦ by rw [clopenUpperStarLowerShriekAdjunction_counit_app, IsIso.hom_inv_id])
    ((Etale.compactificationEtaleGraphIso Λ e c).hom.app K)
  have h := Adjunction.ambiTransfer_comp (clopenUpperStarLowerShriekAdjunction Λ c.selfGraph)
    (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ c.selfGraph)
    ((leftDerivedUpperStarComparisonIsoUnbounded Λ (pullback.snd c.g e)).inv.app K)
    ((leftDerivedUpperStarComparisonIsoUnbounded Λ c.selfGraph).inv.app _ ≫
      D(ν^*(X)[ModuleCat.{u + 1} Λ]).map
        ((Etale.compactificationEtaleGraphIso Λ e c).hom.app K) ≫
      (leftDerivedUpperStarComparisonIsoUnbounded Λ c.selfGraph).hom.app _)
    ((leftDerivedUpperStarComparisonIsoUnbounded Λ (pullback.fst c.g e)).hom.app
        (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) c.i).obj K) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) (pullback.fst c.g e)).map
        ((fixSiteOpenComparison Λ c.i).hom.app K))
  simp only [Category.assoc] at h
  have hE : (Etale.compactificationEtaleGraphMap Λ e c).app K = Adjunction.ambiTransfer
      (Etale.clopenUpperStarLowerShriekAdjunction Λ c.selfGraph)
      (Etale.derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction Λ c.selfGraph)
      ((Etale.compactificationEtaleGraphIso Λ e c).hom.app K) := rfl
  rw [hE, hT, ← h, ← compactificationEtaleGraphIso_hom_app_comparisonUpperStar]
  rfl

/-- **Proper base change commutes with `ν^*`**, in the square `W = Z ×_Y X` of a
compactification: for `M` on `Z_ét`, the inverse of `ν^*` of the étale base change map
`Le^* Rp_* M ⟶ Rq_* Lq_Z^* M`, followed by the comparisons with `ν^*` and the pro-étale base change
map, is the comparison `ν^* Rq_* Lq_Z^* M ⟶ Rq_* Lq_Z^* ν^* M`. -/
theorem inv_comparisonUpperStar_map_derivedBaseChangeMap_app_compactification
    (M : _root_.DerivedCategory (Sheaf c.Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    inv (D(ν^*(X)[ModuleCat.{u + 1} Λ]).map ((Etale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
        (IsPullback.of_hasPullback c.g e).toCommSq).app M)) ≫
      (leftDerivedUpperStarComparisonIsoUnbounded Λ e).hom.app
        (R(Etale.lowerStar (ModuleCat.{u + 1} Λ) c.g).obj M) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) e).map
        (unboundedDirectImageComparisonMap Λ c.g M) ≫
      (derivedBaseChangeMap (ModuleCat.{u + 1} Λ) (IsPullback.of_hasPullback c.g e).toCommSq).app
        (D(ν^*(c.Z)[ModuleCat.{u + 1} Λ]).obj M) =
    unboundedDirectImageComparisonMap Λ (pullback.snd c.g e)
        (L(Etale.upperStar (ModuleCat.{u + 1} Λ) (pullback.fst c.g e)).obj M) ≫
      R(ProEtale.lowerStar (ModuleCat.{u + 1} Λ) (pullback.snd c.g e)).map
        ((leftDerivedUpperStarComparisonIsoUnbounded Λ (pullback.fst c.g e)).hom.app M) := by
  rw [IsIso.inv_comp_eq]
  exact (comparison_derivedBaseChangeMap_unbounded Λ (IsPullback.of_hasPullback c.g e) M).symm

/-- **`ν^*` carries the étale compactification unit to the pro-étale one.** For `K` bounded
below on `X_ét`, `ν^*` of the étale unit `K ⟶ Le^* Rf_!(c) K`
(`AlgebraicGeometry.Etale.compactificationEtaleUnit`), followed by the pullback comparison
`ν^* Le^* ≅ Le^* ν^*` and `Le^*` of the compact-support site comparison
`ν^* Rf_!(c) K ≅ Rf_!(c) ν^* K` (`AlgebraicGeometry.ProEtale.compactSupportSiteComparison`), is
the pro-étale unit `ν^* K ⟶ Le^* Rf_!(c) ν^* K`
(`AlgebraicGeometry.ProEtale.compactificationEtaleUnit`). -/
theorem comparisonUpperStar_map_compactificationEtaleUnit_app
    [_root_.AlgebraicGeometry.Etale e]
    (K₀ : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    D(ν^*(X)[ModuleCat.{u + 1} Λ]).map ((Etale.compactificationEtaleUnit Λ e c).app K₀.obj) ≫
        (leftDerivedUpperStarComparisonIsoUnbounded Λ e).hom.app
          ((Etale.rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} Λ) c).obj K₀.obj) ≫
        L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) e).map
          ((compactSupportSiteComparison Λ c).inv.app K₀) =
      (compactificationEtaleUnit Λ e c).app
        ⟨D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K₀.obj,
          DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj K₀.property⟩ := by
  have hB := compactSupportSiteComparison_inv_app_eq Λ c K₀
  have hA := compactificationEtaleGraphMap_app_comparisonUpperStar Λ e c K₀.obj
  have hC := inv_comparisonUpperStar_map_derivedBaseChangeMap_app_compactification Λ e c
    (D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ) c.i).obj K₀.obj)
  have hU := leftDerivedUpperStarComparisonIsoUnbounded_unit Λ (pullback.snd c.g e) K₀.obj
  have hN := unboundedDirectImageComparisonMap_naturality Λ (pullback.snd c.g e)
    ((Etale.compactificationEtaleGraphMap Λ e c).app K₀.obj)
  have hBC := (derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
    (IsPullback.of_hasPullback c.g e).toCommSq).naturality
      ((fixSiteOpenComparison Λ c.i).hom.app K₀.obj)
  simp only [Etale.compactificationEtaleUnit, compactificationEtaleUnit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_inv_app, NatIso.isIso_inv_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Functor.map_inv, Category.assoc]
  rw [hB]
  erw [Category.comp_id]
  have : IsIso ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
      (IsPullback.of_hasPullback c.g e).toCommSq).app
        (D((c.i)_!open[ModuleCat.{u + 1} Λ]).obj (D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K₀.obj))) :=
    isIso_derivedBaseChangeMap_app_of_isProper Λ (IsPullback.of_hasPullback c.g e) _
      (plusEtaleOrigin_mapDerivedCategory_openImmersionLowerShriek c.i
        (DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj K₀.property))
  rw [← cancel_mono ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
    (IsPullback.of_hasPullback c.g e).toCommSq).app
      (D((c.i)_!open[ModuleCat.{u + 1} Λ]).obj (D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K₀.obj)))]
  simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, Functor.map_comp] at hBC hN ⊢
  simp only [hBC, reassoc_of% hC]
  erw [IsIso.inv_hom_id, Category.comp_id]
  simp only [reassoc_of% hN, reassoc_of% hU, ← Functor.map_comp, hA]
  rfl

end ProEtale

end AlgebraicGeometry
