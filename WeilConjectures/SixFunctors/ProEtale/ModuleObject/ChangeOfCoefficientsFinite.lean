/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.OpenLowerShriekLocalizing
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsLowerShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ExtendScalarsPush
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.LowerStar
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.TorAmplitude

/-!
# Change of finite coefficients for `Rf_*` and `Rf_!`

Let `ρ : T →+* T'` be a homomorphism of finite discrete commutative rings and `a : T̲ ⟶ T̲'` the
induced morphism of condensed rings. For schemes of finite type over a field `k`:

* **direct images**: for a morphism `h : X ⟶ Y`, the comparison `(Rh_* K)_{T'} ⟶ Rh_*(K_{T'})`
  is an isomorphism for every `K ∈ Dᵇctf(X, T̲)`, that is, for every bounded constructible `K` of
  finite Tor amplitude
  (`ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient`);
* **compactly supported direct images**: for a compactification `X ⟶[i] Z ⟶[g] Y` of
  `f : X ⟶ Y`, the comparison `(Rf_! K)_{T'} ⟶ Rf_!(K_{T'})` is an isomorphism for every
  `K ∈ Dᵇctf(X, T̲)`
  (`ProEtale.CondensedRing.isIso_derivedLowerShriekHomOfCompactification_app_finiteCoefficient`).

The first is the theorem
`ProEtale.isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient_of_finiteType`, whose
hypothesis on `Φ K` (`Φ = ProEtale.finiteCoefficientDerivedEquivalence`) is the condition
`K ∈ Dᵇctf(X, T̲)` by
`ProEtale.CondensedRing.constructibleFiniteTor_finiteCoefficientDerivedEquivalence_functor_obj_iff`.
The second is the first for the proper `g` at `i_! K`, extension by zero preserving `Dᵇctf`:
under `Φ` it is the extension by zero of pro-étale sheaves
(`ProEtale.finiteCoefficientDerivedOpenImmersionLowerShriekIso`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T')

/-- Extension by zero along an open immersion `j : U ⟶ X` with `X` locally noetherian preserves
`Dᵇctf` with finite condensed coefficients: under `Φ` it is the extension by zero of pro-étale
sheaves (`finiteCoefficientDerivedOpenImmersionLowerShriekIso`), which preserves `Dᵇctf`. -/
theorem constructibleFiniteTor_openImmersionLowerShriek_obj_finiteCoefficient {U X : Scheme.{u}}
    [IsLocallyNoetherian X] (j : U ⟶ X) [IsOpenImmersion j]
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology U) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) U))}
    (hK : (boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) U) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    (boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _)
      ((D((j)_!open⟦Profinite.continuousMapRingObj T⟧)).obj K) := by
  rw [← constructibleFiniteTor_finiteCoefficientDerivedEquivalence_functor_obj_iff] at hK ⊢
  exact (ProEtale.DerivedCategory.constructibleFiniteTor _ X).prop_of_iso
    ((finiteCoefficientDerivedOpenImmersionLowerShriekIso T j).app K)
    (constructibleFiniteTor_mapDerivedCategory_openImmersionLowerShriek _ j hK)

/-- **(Push) for finite coefficient maps.** Let `ρ : T →+* T'` be a homomorphism of finite discrete
commutative rings and `h : X ⟶ Y` a morphism of schemes of finite type over a field `k`. For every
`K ∈ Dᵇctf(X, T̲)`, the comparison `(Rh_* K)_{T'} ⟶ Rh_*(K_{T'})` is an isomorphism. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient {k : Type u} [Field k]
    {X Y : Scheme.{u}} (h : X ⟶ Y) (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY] [QuasiCompact aY]
    (hh : h ≫ aY = aX)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X))}
    (hK : (boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (Profinite.continuousMapRingObjMap.{u} ρ
      continuous_of_discreteTopology) h).app K) :=
  isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient_of_finiteType aX aY hh
    ((constructibleFiniteTor_finiteCoefficientDerivedEquivalence_functor_obj_iff T K).2 hK)

/-- **(Shriek) for finite coefficient maps.** Let `ρ : T →+* T'` be a homomorphism of finite
discrete commutative rings, `Y` a scheme of finite type over a field `k` and `c` a
compactification `X ⟶[i] Z ⟶[g] Y` of `f : X ⟶ Y`. For every `K ∈ Dᵇctf(X, T̲)`, the comparison
`(Rf_! K)_{T'} ⟶ Rf_!(K_{T'})` is an isomorphism: it is (Push) for `g` at `i_! K`. -/
theorem isIso_derivedLowerShriekHomOfCompactification_app_finiteCoefficient {k : Type u}
    [Field k] {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aY] [QuasiCompact aY]
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X))}
    (hK : (boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedLowerShriekHomOfCompactification (Profinite.continuousMapRingObjMap.{u} ρ
      continuous_of_discreteTopology) c).app K) := by
  have : IsNoetherian c.Z := isNoetherian_of_locallyOfFiniteType (c.g ≫ aY)
  have h := isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient ρ c.g (c.g ≫ aY) aY
    rfl (constructibleFiniteTor_openImmersionLowerShriek_obj_finiteCoefficient c.i hK)
  simp only [derivedLowerShriekHomOfCompactification, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  exact IsIso.comp_isIso' h inferInstance

end AlgebraicGeometry.ProEtale.CondensedRing
