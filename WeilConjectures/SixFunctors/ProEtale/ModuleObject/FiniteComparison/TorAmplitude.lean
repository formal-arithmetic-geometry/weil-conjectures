/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.TorAmplitude
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.BoundedConstructibleFinite
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.Monoidal

/-!
# Finite Tor amplitude with finite condensed coefficients

Let `T` be a finite discrete commutative ring and `Φ = ProEtale.finiteCoefficientDerivedEquivalence`
the identification of complexes of module objects over the condensed ring `T̲` with complexes of
pro-étale sheaves of `T`-modules. Since `Φ` is an exact equivalence commuting with the derived
tensor products (`ProEtale.finiteCoefficientDerivedEquivalenceTensorIso`), a complex `K` of
`T̲`-modules has Tor amplitude in `[a, b]` if and only if `Φ K` has
(`ProEtale.CondensedRing.torAmplitudeIn_finiteCoefficientDerivedEquivalence_functor_obj_iff`).
Together with the description of bounded constructible complexes
(`ProEtale.CondensedRing.boundedConstructible_iff_of_finite`), `K` lies in `Dᵇctf(X, T̲)`, that is,
it is bounded constructible of finite Tor amplitude, if and only if `Φ K` lies in `Dᵇctf(X, T)`
(`constructibleFiniteTor_finiteCoefficientDerivedEquivalence_functor_obj_iff`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T] {X : Scheme.{u}}

/-- A complex `K` of `T̲`-modules (`T` finite) has Tor amplitude in `[a, b]` if and only if its
reading `Φ K` as a complex of pro-étale sheaves of `T`-modules has: `Φ` is an exact equivalence
commuting with the derived tensor products. -/
theorem torAmplitudeIn_finiteCoefficientDerivedEquivalence_functor_obj_iff (a b : ℤ)
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X))) :
    ProEtale.DerivedCategory.torAmplitudeIn (ModuleCat.{u + 1} (ULift.{u + 1} T)) X a b
        ((finiteCoefficientDerivedEquivalence X T).functor.obj K) ↔
      _root_.DerivedCategory.torAmplitudeIn _ a b K := by
  let e := finiteCoefficientModEquivalence X T
  constructor
  · intro h M
    refine e.functor.homologyConcentratedIn_of_homologyConcentratedIn_mapDerivedCategory_obj
      ((_root_.DerivedCategory.homologyConcentratedIn a b).prop_of_iso ?_ (h (e.functor.obj M)))
    exact whiskerLeftIso _ ((e.functor.mapDerivedCategorySingleFunctor 0).app M).symm ≪≫
      (finiteCoefficientDerivedEquivalenceTensorIso X T K _).symm
  · intro h M
    refine (_root_.DerivedCategory.homologyConcentratedIn a b).prop_of_iso ?_
      (e.functor.homologyConcentratedIn_mapDerivedCategory_obj (h (e.inverse.obj M)))
    exact finiteCoefficientDerivedEquivalenceTensorIso X T K _ ≪≫
      whiskerLeftIso _ ((e.functor.mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (_root_.DerivedCategory.singleFunctor
          (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (ULift.{u + 1} T))) 0).mapIso
            (e.counitIso.app M))

/-- A complex `K` of `T̲`-modules (`T` finite) has finite Tor amplitude if and only if `Φ K` has. -/
theorem finiteTorAmplitude_finiteCoefficientDerivedEquivalence_functor_obj_iff
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X))) :
    ProEtale.DerivedCategory.finiteTorAmplitude (ModuleCat.{u + 1} (ULift.{u + 1} T)) X
        ((finiteCoefficientDerivedEquivalence X T).functor.obj K) ↔
      _root_.DerivedCategory.finiteTorAmplitude _ K :=
  exists₂_congr fun a b ↦ torAmplitudeIn_finiteCoefficientDerivedEquivalence_functor_obj_iff T a b K

/-- **`Dᵇctf` with finite condensed coefficients.** A complex `K` of `T̲`-modules (`T` finite) is
bounded constructible of finite Tor amplitude if and only if its reading `Φ K` as a complex of
pro-étale sheaves of `T`-modules lies in `Dᵇctf(X, T)`. -/
theorem constructibleFiniteTor_finiteCoefficientDerivedEquivalence_functor_obj_iff
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X))) :
    ProEtale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} (ULift.{u + 1} T)) X
        ((finiteCoefficientDerivedEquivalence X T).functor.obj K) ↔
      (boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) ⊓
        _root_.DerivedCategory.finiteTorAmplitude _) K :=
  and_congr (boundedConstructible_iff_of_finite T K).symm
    (finiteTorAmplitude_finiteCoefficientDerivedEquivalence_functor_obj_iff T K)

end AlgebraicGeometry.ProEtale.CondensedRing
