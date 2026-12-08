/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleLowerShriekCompactificationTransport
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleLowerShriekComparisonDerived
public import WeilConjectures.SixFunctors.Etale.Derived.EtaleLowerShriekCompactificationIso

/-!
# The pro-étale compactly supported direct image along an étale morphism

Let `e : X ⟶ Y` be étale with a compactification `c`, and let `Λ` be finite. On complexes
bounded below of étale origin, the pro-étale comparison `De_! ⟶ Rf_!(c)`
(`AlgebraicGeometry.ProEtale.compactificationEtaleComparison`) is an isomorphism
(`AlgebraicGeometry.ProEtale.isIso_compactificationEtaleComparison`): at `ν^* K₀` it is `ν^*` of
the étale comparison, up to site comparisons
(`AlgebraicGeometry.ProEtale.compactificationEtaleComparison_app_comparisonUpperStar`), and the
étale comparison is an isomorphism
(`AlgebraicGeometry.Etale.isIso_compactificationEtaleComparison`).

We also show that the candidate unit does not depend, up to an automorphism of the source, on
the choice of the isomorphism `Lσ^* Lq^* K ≅ Lσ^* Lq_Z^* Dj_! K` used to build the graph map
(`AlgebraicGeometry.ProEtale.compactificationEtaleUnitOfGraphIso_eq`), so that its transpose is
always an isomorphism
(`AlgebraicGeometry.ProEtale.isIso_homEquiv_symm_compactificationEtaleUnitOfGraphIso`).

## Main statements

- `AlgebraicGeometry.ProEtale.compactificationEtaleComparison_app_comparisonUpperStar`
- `AlgebraicGeometry.ProEtale.isIso_compactificationEtaleComparison`
- `AlgebraicGeometry.ProEtale.isIso_homEquiv_symm_compactificationEtaleUnitOfGraphIso`
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace ProEtale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {X Y : Scheme.{u}} (e : X ⟶ Y)
  [_root_.AlgebraicGeometry.Etale e] (c : Compactification e)

/-- The pro-étale comparison `De_! K ⟶ Rf_!(c) K` is the adjoint transpose of the candidate unit
under `De_! ⊣ Le^*`. -/
lemma compactificationEtaleComparison_app_eq
    (K : (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).FullSubcategory) :
    (compactificationEtaleComparison Λ e c).app K =
      ((derivedWeaklyEtaleLowerShriekAdjunction Λ e).homEquiv _ _).symm
        ((compactificationEtaleUnit Λ e c).app K) := by
  simp [compactificationEtaleComparison, Adjunction.homEquiv_counit]

/-- The étale comparison `De_! K ⟶ Rf_!(c) K` is the adjoint transpose of the étale candidate
unit under `De_! ⊣ Le^*`. -/
lemma _root_.AlgebraicGeometry.Etale.compactificationEtaleComparison_app_eq
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (Etale.compactificationEtaleComparison Λ e c).app K =
      ((Etale.derivedEtaleLowerShriekAdjunction (ModuleCat.{u + 1} Λ) e).homEquiv _ _).symm
        ((Etale.compactificationEtaleUnit Λ e c).app K) := by
  simp [Etale.compactificationEtaleComparison, Adjunction.homEquiv_counit]

/-- **`ν^*` carries the étale comparison to the pro-étale one**: for `K₀` bounded below on
`X_ét`, the pro-étale comparison `De_! ν^* K₀ ⟶ Rf_!(c) ν^* K₀` is `ν^*` of the étale comparison
`De_! K₀ ⟶ Rf_!(c) K₀`, read through the extension comparison
`ν^* De_! ≅ De_! ν^*` (`AlgebraicGeometry.ProEtale.fixSiteEtaleComparison`) and the
compact-support site comparison (`AlgebraicGeometry.ProEtale.compactSupportSiteComparison`). -/
theorem compactificationEtaleComparison_app_comparisonUpperStar
    (K₀ : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (compactificationEtaleComparison Λ e c).app
        ⟨D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K₀.obj,
          DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj K₀.property⟩ =
      (fixSiteEtaleComparison Λ e).inv.app K₀.obj ≫
        D(ν^*(Y)[ModuleCat.{u + 1} Λ]).map
          ((Etale.compactificationEtaleComparison Λ e c).app K₀.obj) ≫
        (compactSupportSiteComparison Λ c).inv.app K₀ := by
  rw [Etale.compactificationEtaleComparison_app_eq,
    comparisonUpperStar_derivedEtaleLowerShriekAdjunction_homEquiv_symm,
    compactificationEtaleComparison_app_eq, ← comparisonUpperStar_map_compactificationEtaleUnit_app,
    ← Category.assoc (D(ν^*(X)[ModuleCat.{u + 1} Λ]).map _),
    Adjunction.homEquiv_naturality_right_symm]
  simp only [Functor.id_obj, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

/-- **The pro-étale comparison is invertible on complexes bounded below of étale origin**: for
an étale `e` with a compactification `c` and `K` bounded below of étale origin, the comparison
`De_! K ⟶ Rf_!(c) K` is an isomorphism. Writing `K ≅ ν^* K₀`, it is `ν^*` of the étale comparison
up to isomorphisms (`compactificationEtaleComparison_app_comparisonUpperStar`), which is
invertible (`AlgebraicGeometry.Etale.isIso_compactificationEtaleComparison`). -/
theorem isIso_compactificationEtaleComparison_app
    (K : (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).FullSubcategory) :
    IsIso ((compactificationEtaleComparison Λ e c).app K) := by
  obtain ⟨K', hK', ⟨φ⟩⟩ := K.property
  rw [← NatTrans.isIso_app_iff_of_iso _ (ObjectProperty.isoMk _ φ :
    (⟨_, DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj hK'⟩ :
      (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).FullSubcategory) ≅ K)]
  have := Etale.isIso_compactificationEtaleComparison Λ e c
  rw [compactificationEtaleComparison_app_comparisonUpperStar Λ e c ⟨K', hK'⟩]
  infer_instance

/-- **The pro-étale comparison `De_! ⟶ Rf_!(c)` is an isomorphism** on complexes bounded below
of étale origin. -/
instance isIso_compactificationEtaleComparison :
    IsIso (compactificationEtaleComparison Λ e c) :=
  (NatTrans.isIso_iff_isIso_app _).2 (isIso_compactificationEtaleComparison_app Λ e c)

section GraphChoice

variable (K : (DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).FullSubcategory)
  (ψ : (L((pullback.snd c.g e)^*[ModuleCat.{u + 1} Λ]) ⋙
      L((c.selfGraph)^*[ModuleCat.{u + 1} Λ])).obj K.obj ≅
    ((D((c.i)_!open[ModuleCat.{u + 1} Λ]) ⋙ L((pullback.fst c.g e)^*[ModuleCat.{u + 1} Λ])) ⋙
      L((c.selfGraph)^*[ModuleCat.{u + 1} Λ])).obj K.obj)

/-- Pro-étale proper base change along `p` at `Dj_! K`, for `K` bounded below of étale origin. -/
instance isIso_derivedBaseChangeMap_app_compactification :
    IsIso ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
      (IsPullback.of_hasPullback c.g e).toCommSq).app
        (D((c.i)_!open[ModuleCat.{u + 1} Λ]).obj K.obj)) :=
  NatIso.isIso_app_of_isIso (Functor.whiskerLeft
      ((DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X).ι ⋙
        D((c.i)_!open[ModuleCat.{u + 1} Λ]))
      (derivedBaseChangeMap (ModuleCat.{u + 1} Λ) (IsPullback.of_hasPullback c.g e).toCommSq)) K

/-- The candidate unit `K ⟶ Le^* Rf_!(c) K` built from an arbitrary isomorphism
`ψ : Lσ^* Lq^* K ≅ Lσ^* Lq_Z^* Dj_! K` in place of
`AlgebraicGeometry.ProEtale.compactificationEtaleGraphIso`:
`K ⟶ Rq_* Lq^* K ⟶ Rq_* Lq_Z^* Dj_! K ≅ Le^* Rp_* Dj_! K`, the middle map being the
`CategoryTheory.Adjunction.ambiTransfer` of `ψ`. -/
def compactificationEtaleUnitOfGraphIso :
    K.obj ⟶ L((e)^*[ModuleCat.{u + 1} Λ]).obj
      ((rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1} Λ) c).obj K.obj) :=
  (derivedUpperStarLowerStarAdjunction _ (pullback.snd c.g e)).unit.app K.obj ≫
    R((pullback.snd c.g e)_*[ModuleCat.{u + 1} Λ]).map
      (Adjunction.ambiTransfer (clopenUpperStarLowerShriekAdjunction Λ c.selfGraph)
        (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ c.selfGraph) ψ.hom) ≫
    inv ((derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
      (IsPullback.of_hasPullback c.g e).toCommSq).app
        (D((c.i)_!open[ModuleCat.{u + 1} Λ]).obj K.obj))

/-- With the graph isomorphism `AlgebraicGeometry.ProEtale.compactificationEtaleGraphIso`, the
unit of `compactificationEtaleUnitOfGraphIso` is `compactificationEtaleUnit`. -/
lemma compactificationEtaleUnitOfGraphIso_graphIso :
    compactificationEtaleUnitOfGraphIso Λ e c K ((compactificationEtaleGraphIso Λ e c).app K.obj) =
      (compactificationEtaleUnit Λ e c).app K := by
  simp [compactificationEtaleUnitOfGraphIso, compactificationEtaleUnit,
    compactificationEtaleGraphMap]

/-- The automorphism `θ` of `K` comparing a graph isomorphism `ψ` with
`AlgebraicGeometry.ProEtale.compactificationEtaleGraphIso`: the automorphism
`ψ ≫ graphIso⁻¹` of `Lσ^* Lq^* K`, read on `K` through `Lσ^* Lq^* ≅ 𝟭`
(`AlgebraicGeometry.ProEtale.leftDerivedUpperStarCompSectionIso`). -/
def compactificationEtaleGraphAut : K.obj ≅ K.obj :=
  ((leftDerivedUpperStarCompSectionIso _ c.selfGraph (pullback.snd c.g e)
      c.selfGraph_snd).app K.obj).symm ≪≫ ψ ≪≫
    ((compactificationEtaleGraphIso Λ e c).app K.obj).symm ≪≫
    (leftDerivedUpperStarCompSectionIso _ c.selfGraph (pullback.snd c.g e)
      c.selfGraph_snd).app K.obj

omit [Finite Λ] [_root_.AlgebraicGeometry.Etale e] in
/-- `Lσ^* Lq^*` of the automorphism `compactificationEtaleGraphAut` is `ψ ≫ graphIso⁻¹`. -/
lemma map_compactificationEtaleGraphAut_hom :
    L((c.selfGraph)^*[ModuleCat.{u + 1} Λ]).map
        (L((pullback.snd c.g e)^*[ModuleCat.{u + 1} Λ]).map
          (compactificationEtaleGraphAut Λ e c K ψ).hom) =
      ψ.hom ≫ (compactificationEtaleGraphIso Λ e c).inv.app K.obj := by
  have h := (leftDerivedUpperStarCompSectionIso (ModuleCat.{u + 1} Λ) c.selfGraph
    (pullback.snd c.g e) c.selfGraph_snd).hom.naturality
      (compactificationEtaleGraphAut Λ e c K ψ).hom
  rw [← cancel_mono ((leftDerivedUpperStarCompSectionIso (ModuleCat.{u + 1} Λ) c.selfGraph
    (pullback.snd c.g e) c.selfGraph_snd).hom.app K.obj)]
  simpa [compactificationEtaleGraphAut] using h

/-- **Independence of the graph isomorphism**: the unit built from any graph isomorphism `ψ`
is the unit `compactificationEtaleUnit` precomposed with the automorphism
`compactificationEtaleGraphAut` of `K`. -/
theorem compactificationEtaleUnitOfGraphIso_eq :
    compactificationEtaleUnitOfGraphIso Λ e c K ψ =
      (compactificationEtaleGraphAut Λ e c K ψ).hom ≫ (compactificationEtaleUnit Λ e c).app K := by
  rw [← compactificationEtaleUnitOfGraphIso_graphIso]
  have hψ : ψ.hom = L((c.selfGraph)^*[ModuleCat.{u + 1} Λ]).map
      (L((pullback.snd c.g e)^*[ModuleCat.{u + 1} Λ]).map
        (compactificationEtaleGraphAut Λ e c K ψ).hom) ≫
      (compactificationEtaleGraphIso Λ e c).hom.app K.obj := by
    rw [map_compactificationEtaleGraphAut_hom]
    simp
  simp only [compactificationEtaleUnitOfGraphIso, Iso.app_hom]
  rw [hψ, Adjunction.ambiTransfer_comp_left, Functor.map_comp, Category.assoc,
    Adjunction.unit_naturality_assoc]

/-- The transpose `De_! K ⟶ Rf_!(c) K` of the unit built from a graph isomorphism `ψ` is
`De_!` of the automorphism `compactificationEtaleGraphAut`, followed by the comparison
`compactificationEtaleComparison`. -/
theorem homEquiv_symm_compactificationEtaleUnitOfGraphIso :
    ((derivedWeaklyEtaleLowerShriekAdjunction Λ e).homEquiv _ _).symm
        (compactificationEtaleUnitOfGraphIso Λ e c K ψ) =
      D(weaklyEtaleLowerShriek (ModuleCat.{u + 1} Λ) e).map
          (compactificationEtaleGraphAut Λ e c K ψ).hom ≫
        (compactificationEtaleComparison Λ e c).app K := by
  rw [compactificationEtaleUnitOfGraphIso_eq, Adjunction.homEquiv_naturality_left_symm,
    compactificationEtaleComparison_app_eq]
  rfl

/-- **The transpose of the unit is invertible for every choice of graph isomorphism**: for `K`
bounded below of étale origin and any isomorphism `ψ : Lσ^* Lq^* K ≅ Lσ^* Lq_Z^* Dj_! K`, the
transpose `De_! K ⟶ Rf_!(c) K` of `compactificationEtaleUnitOfGraphIso` is an isomorphism. -/
theorem isIso_homEquiv_symm_compactificationEtaleUnitOfGraphIso :
    IsIso (((derivedWeaklyEtaleLowerShriekAdjunction Λ e).homEquiv _ _).symm
        (compactificationEtaleUnitOfGraphIso Λ e c K ψ)) := by
  rw [homEquiv_symm_compactificationEtaleUnitOfGraphIso]
  have := isIso_compactificationEtaleComparison_app Λ e c K
  infer_instance

end GraphChoice

end ProEtale

end AlgebraicGeometry
