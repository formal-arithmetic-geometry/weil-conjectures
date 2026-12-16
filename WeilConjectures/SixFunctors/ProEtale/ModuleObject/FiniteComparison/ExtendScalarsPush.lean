/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ExchangeCube
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerStarFiniteType
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.RestrictScalarsMate
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.DerivedBaseChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ExtendScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullCube
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.RestrictScalarsMate
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.RestrictScalarsCube

/-!
# (Push) for finite coefficient maps in the two models of finite coefficients

Let `ρ : T →+* T'` be a homomorphism of finite discrete commutative rings, `a : T̲ ⟶ T̲'` the
induced morphism of condensed rings and `h : X ⟶ Y` a morphism of schemes. The comparison
`(Rh_* K)_{T'} ⟶ Rh_*(K_{T'})` of module objects
(`ProEtale.CondensedRing.derivedUpperStarExtendScalarsPushHom`) and the comparison of pro-étale
sheaves of modules (`ProEtale.rightDerivedLowerStarExtendScalarsMap`) are both mates of the
commutations (Pull) of the derived extension of scalars with the derived pullbacks. Under the
identifications `Φ = ProEtale.finiteCoefficientDerivedEquivalence`, they are isomorphic arrows as
soon as the two (Pull) isomorphisms correspond to each other, by the cube law of mates
(`CategoryTheory.Adjunction.nonempty_arrowIso_map_exchangeRight_app`).

Both (Pull) isomorphisms are themselves mates, along the adjunctions `L(Ext) ⊣ Res`, of the
commutations of the restrictions of scalars with the derived pullbacks
(`ProEtale.CondensedRing.mateEquiv_derivedUpperStarExtendScalarsIso_hom`,
`ProEtale.mateEquiv_leftDerivedUpperStarExtendScalarsIso_inv`), and the identifications of the
derived extensions of scalars are mates of the identifications of the restrictions of scalars
(`ProEtale.mateEquiv_finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso_hom`). By the
converse cube law of mates (`CategoryTheory.mateEquiv_app_cube_converse`), the compatibility of
the two (Pull) isomorphisms follows from the compatibility of the commutations of the
restrictions of scalars with the derived pullbacks
(`ProEtale.finiteCoefficientDerivedUpperStarIso_comap_cube`).

## Main results

* `ProEtale.finiteCoefficientDerivedUpperStarExtendScalarsIso_cube`: the two (Pull)
  isomorphisms correspond under `Φ`.
* `ProEtale.nonempty_arrowIso_derivedUpperStarExtendScalarsPushHom_finiteCoefficient`: the two
  (Push) comparisons are isomorphic arrows under `Φ`.
* `ProEtale.isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient_of_finiteType`:
  (Push) for finite coefficient maps in the condensed model, for morphisms of schemes of finite
  type over a field and complexes whose image under `Φ` lies in `Dᵇctf`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme CondensedRing

attribute [local irreducible] finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso

variable {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T') {X Y : Scheme.{u}} (h : X ⟶ Y)

variable {ρ h}

/-- **The two (Pull) isomorphisms correspond under `Φ`**: the commutation of the derived extension
of scalars of module objects with `Lh^*` (`derivedUpperStarExtendScalarsIso`) and that of
pro-étale sheaves of modules (`leftDerivedUpperStarExtendScalarsIso`) are compatible with the
identifications
`finiteCoefficientDerivedUpperStarIso` and
`finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso`.
This is the converse cube law of mates along the adjunctions `L(Ext) ⊣ Res`. -/
theorem finiteCoefficientDerivedUpperStarExtendScalarsIso_cube
    (M : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T) Y))) :
    letI := ρ.ulift.toAlgebra
    L((h)^*[ModuleCat.{u + 1} (ULift.{u + 1} T')]).map
        ((finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso Y ρ).hom.app M) ≫
      (finiteCoefficientDerivedUpperStarIso T' h).inv.app _ ≫
      (finiteCoefficientModEquivalence X T').functor.mapDerivedCategory.map
        ((derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) h).inv.app M) =
    (leftDerivedUpperStarExtendScalarsIso (ULift.{u + 1} T) (ULift.{u + 1} T') h).hom.app
        ((finiteCoefficientModEquivalence Y T).functor.mapDerivedCategory.obj M) ≫
      L(sheafExtendScalars (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')) X).map
        ((finiteCoefficientDerivedUpperStarIso T h).inv.app M) ≫
      (finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso X ρ).hom.app
        (L((h)^*⟦Profinite.continuousMapRingObj.{u} T⟧).obj M) := by
  let := ρ.ulift.toAlgebra
  have key := mateEquiv_app_cube_converse
    (PY := (finiteCoefficientModEquivalence Y T).functor.mapDerivedCategory)
    (PX := (finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory)
    (PY' := (finiteCoefficientModEquivalence X T).functor.mapDerivedCategory)
    (PX' := (finiteCoefficientModEquivalence X T').functor.mapDerivedCategory)
    (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap
      (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) Y))
    (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap
      (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) X))
    (leftDerivedSheafExtendScalarsAdjunction (ULift.{u + 1} T) (ULift.{u + 1} T') Y)
    (leftDerivedSheafExtendScalarsAdjunction (ULift.{u + 1} T) (ULift.{u + 1} T') X)
    (derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u} ρ
      continuous_of_discreteTopology) h).hom
    (leftDerivedUpperStarExtendScalarsIso (ULift.{u + 1} T) (ULift.{u + 1} T') h).inv
    (finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso Y ρ).hom
    (finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso X ρ).hom
    (finiteCoefficientDerivedUpperStarIso T h).inv
    (finiteCoefficientDerivedUpperStarIso T' h).inv (fun K ↦ by
      simp only [mateEquiv_derivedUpperStarExtendScalarsIso_hom,
        mateEquiv_finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso_hom,
        mateEquiv_leftDerivedUpperStarExtendScalarsIso_inv]
      exact finiteCoefficientDerivedUpperStarIso_comap_cube ρ h K) M
  rw [← cancel_epi ((leftDerivedUpperStarExtendScalarsIso (ULift.{u + 1} T) (ULift.{u + 1} T')
    h).inv.app ((finiteCoefficientModEquivalence Y T).functor.mapDerivedCategory.obj M)),
    Iso.inv_hom_id_app_assoc]
  rw [← reassoc_of% key]
  simp [← Functor.map_comp]


/-- **(Push) for finite coefficient maps in the two models of finite coefficients.** The image under
`Φ_{T'}` of the comparison
`(Rh_* K)_{T'} ⟶ Rh_*(K_{T'})` of module objects over `T̲`
(`derivedUpperStarExtendScalarsPushHom`) and the comparison of pro-étale sheaves of modules
(`rightDerivedLowerStarExtendScalarsMap`) at `Φ_T K` are isomorphic arrows. -/
theorem nonempty_arrowIso_derivedUpperStarExtendScalarsPushHom_finiteCoefficient
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T) X))) :
    letI := ρ.ulift.toAlgebra
    Nonempty (Arrow.mk ((finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory.map
        ((derivedUpperStarExtendScalarsPushHom (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) h).app K)) ≅
      Arrow.mk ((rightDerivedLowerStarExtendScalarsMap (ULift.{u + 1} T) (ULift.{u + 1} T') h).app
        ((finiteCoefficientModEquivalence X T).functor.mapDerivedCategory.obj K))) := by
  let := ρ.ulift.toAlgebra
  have key := Adjunction.nonempty_arrowIso_map_exchangeRight_app
    (PY := (finiteCoefficientModEquivalence Y T).functor.mapDerivedCategory)
    (PX := (finiteCoefficientModEquivalence X T).functor.mapDerivedCategory)
    (PY' := (finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory)
    (PX' := (finiteCoefficientModEquivalence X T').functor.mapDerivedCategory)
    (CondensedRing.derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj.{u} T) h)
    (CondensedRing.derivedUpperStarLowerStarAdjunction (Profinite.continuousMapRingObj.{u} T') h)
    (ProEtale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T)) h)
    (ProEtale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T')) h)
    (derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u} ρ
      continuous_of_discreteTopology) h).symm
    (leftDerivedUpperStarExtendScalarsIso (ULift.{u + 1} T) (ULift.{u + 1} T') h)
    (finiteCoefficientDerivedUpperStarIso T h) (finiteCoefficientDerivedUpperStarIso T' h)
    (finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso Y ρ).symm
    (finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso X ρ).symm
    (fun M ↦ finiteCoefficientDerivedUpperStarExtendScalarsIso_cube M)
    (finiteCoefficientDerivedPushHom T h) rfl (finiteCoefficientDerivedPushHom T' h) rfl K
    inferInstance inferInstance
  rw [Adjunction.exchangeRight_eq_mateEquiv, Adjunction.exchangeRight_eq_mateEquiv] at key
  exact key

/-- **(Push) for finite coefficient maps in the condensed model.** Let `ρ : T →+* T'` be a
homomorphism of finite discrete commutative rings and `h : X ⟶ Y` a morphism of schemes of finite
type over a field `k`. For a module object `K` over `T̲` on `X` whose image under
`Φ = finiteCoefficientDerivedEquivalence` lies in `Dᵇctf(X_proét, T)`, the comparison
`(Rh_* K)_{T'} ⟶ Rh_*(K_{T'})` (`derivedUpperStarExtendScalarsPushHom`) is an isomorphism. Under
`Φ` it is the comparison of pro-étale sheaves of modules
(`nonempty_arrowIso_derivedUpperStarExtendScalarsPushHom_finiteCoefficient`), an isomorphism by
`isIso_rightDerivedLowerStarExtendScalarsMap_app_of_finiteType`. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient_of_finiteType
    {k : Type u} [Field k] (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY] [QuasiCompact aY]
    (hh : h ≫ aY = aX)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T) X))}
    (hK : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1} T)) X
      ((finiteCoefficientModEquivalence X T).functor.mapDerivedCategory.obj K)) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (Profinite.continuousMapRingObjMap.{u} ρ
      continuous_of_discreteTopology) h).app K) := by
  let := ρ.ulift.toAlgebra
  obtain ⟨e⟩ := nonempty_arrowIso_derivedUpperStarExtendScalarsPushHom_finiteCoefficient
    (ρ := ρ) (h := h) K
  have := isIso_rightDerivedLowerStarExtendScalarsMap_app_of_finiteType (ULift.{u + 1} T)
    (ULift.{u + 1} T') h aX aY hh hK
  have := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).2 this
  exact isIso_of_reflects_iso _ (finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory

end AlgebraicGeometry.ProEtale
