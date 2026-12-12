/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.OpenLowerShriekLocalizing
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsCompIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsLowerShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.TwoColimitEssSurjGenerators
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProjectionFormulaExtendScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionFiniteTor
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ExtendScalarsPush
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.LowerStar
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.TorAmplitude
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushIntegersModPowFinal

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

The same holds for a morphism `𝒪̲_E ⟶ A̲` of condensed rings to a finite discrete ring which
factors as the reduction `𝒪̲_E ⟶ (𝒪_E ⧸ ℓⁿ)̲` followed by the map induced by a ring homomorphism
`ψ : 𝒪_E ⧸ ℓⁿ →+* A`, as every continuous ring homomorphism `𝒪_E → A` does
(`PadicAlgCl.exists_ne_zero_ringHom_comp_integersModPowMk_eq`), and every bounded constructible
`𝒪_E`-complex `K`
(`ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegersToFinite`,
`ProEtale.CondensedRing.isIso_derivedLowerShriekHomOfCompactification_app_padicIntegersToFinite`):
(Push) holds for the reduction at the bounded below `K`, and for `ψ` at the reduction of `K`,
which lies in `Dᵇctf`
(`finiteTorAmplitude_finiteCoefficientDerivedEquivalence_integersModPowReduction`).

## Implementation notes

The reduction is used with its codomain written `Profinite.continuousMapRingObj (𝒪_E ⧸ ℓⁿ)`, as
for the maps of finite rings, rather than as the abbreviation `Profinite.integersModPowRingObj`,
and the composite is a variable `c` with an equation: comparing the two spellings, or the
instance `IsMonHom` of a concrete composite, under `NatTrans.app` makes the kernel unfold the
comparison morphisms.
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
section Integers

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  {A : Type} [TopologicalSpace A] [CommRing A] [IsTopologicalRing A] [DiscreteTopology A]
  [Finite A]

/-- On a noetherian scheme, the reduction `K ⊗ᴸ 𝒪_E ⧸ ℓⁿ` (`n ≠ 0`) of a bounded constructible
`𝒪_E`-complex `K` lies in `Dᵇctf(X, (𝒪_E ⧸ ℓⁿ)̲)`. -/
theorem boundedConstructible_inf_finiteTorAmplitude_extendScalars_integersModPowReduction
    {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X] (n : ℕ) [NeZero n]
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X))}
    (hK : boundedConstructible _ K) :
    (boundedConstructible
        (condensedRingObj (Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)) X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _)
      (L(Mod.extendScalars (coefficientMap
        (Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E n :
          Profinite.padicIntegersRingObj ℓ E ⟶
            Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)) X)).obj K) :=
  ⟨boundedConstructible_derivedExtendScalars_integersModPowReduction X ℓ E n K hK,
    (finiteTorAmplitude_finiteCoefficientDerivedEquivalence_functor_obj_iff _ _).1
      (finiteTorAmplitude_finiteCoefficientDerivedEquivalence_integersModPowReduction hK)⟩

/-- **(Push) for a continuous map `𝒪_E → A` to a finite discrete ring.** Let `f : X ⟶ Y` be a
morphism of schemes of finite type over a field `k`, and `c : 𝒪̲_E ⟶ A̲` a morphism of condensed
rings to a finite discrete ring `A` which factors as the reduction `𝒪̲_E ⟶ (𝒪_E ⧸ ℓⁿ)̲` followed by
the map induced by a ring homomorphism `ψ : 𝒪_E ⧸ ℓⁿ →+* A`; every continuous ring homomorphism
`𝒪_E → A` factors so (`PadicAlgCl.exists_ne_zero_ringHom_comp_integersModPowMk_eq`). For every
bounded constructible `𝒪_E`-complex `K`, the comparison `(Rf_* K)_A ⟶ Rf_*(K_A)` is an
isomorphism: (Push) holds for the reduction at the bounded below `K`, and for `ψ` at the
reduction of `K`, which lies in `Dᵇctf`. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegersToFinite {k : Type u}
    [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y) (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY] [QuasiCompact aY]
    (hf : f ≫ aY = aX) (n : ℕ) [NeZero n] (ψ : PadicAlgCl.integersModPow ℓ E n →+* A)
    (c : Profinite.padicIntegersRingObj.{u} ℓ E ⟶ Profinite.continuousMapRingObj A) [IsMonHom c]
    (hc : (Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E n :
        Profinite.padicIntegersRingObj ℓ E ⟶
          Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)) ≫
        Profinite.continuousMapRingObjMap ψ continuous_of_discreteTopology = c)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X))}
    (hK : boundedConstructible _ K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom c f).app K) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType aX
  obtain ⟨m, hm⟩ := exists_isGE_of_boundedConstructible hK
  let a : Profinite.padicIntegersRingObj ℓ E ⟶
      Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n) :=
    Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E n
  have : IsIso ((derivedUpperStarExtendScalarsPushHom a f).app K) :=
    isIso_derivedUpperStarExtendScalarsPushHom_app_of_shortExact ℓ E f a
      ((ℓ : PadicAlgCl.integers ℓ E) ^ n)
      (fun Z ↦ padicIntegersRegularEnd_hom_comp_integersModPowReduction Z ℓ E n)
      (fun Z ↦ shortExact_padicIntegersRegularEnd_integersModPow Z ℓ E n)
      (by
        push_cast
        exact pow_ne_zero n (Profinite.natCast_ne_zero_of_algebra ℓ E)) K m
  have := isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient ψ f aX aY hf
    (boundedConstructible_inf_finiteTorAmplitude_extendScalars_integersModPowReduction n hK)
  exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp a _ c f hc K

/-- **(Shriek) for a continuous map `𝒪_E → A` to a finite discrete ring.** Let `Y` be a scheme of
finite type over a field `k`, `c` a compactification `X ⟶[i] Z ⟶[g] Y` of `f : X ⟶ Y`, and
`a : 𝒪̲_E ⟶ A̲` a morphism of condensed rings to a finite discrete ring which factors as the
reduction `𝒪̲_E ⟶ (𝒪_E ⧸ ℓⁿ)̲` followed by the map induced by a ring homomorphism
`ψ : 𝒪_E ⧸ ℓⁿ →+* A`. For every bounded constructible `𝒪_E`-complex `K`, the comparison
`(Rf_! K)_A ⟶ Rf_!(K_A)` is an isomorphism: it is (Push) for `g` at `i_! K`. -/
theorem isIso_derivedLowerShriekHomOfCompactification_app_padicIntegersToFinite {k : Type u}
    [Field k] {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aY] [QuasiCompact aY] (n : ℕ) [NeZero n]
    (ψ : PadicAlgCl.integersModPow ℓ E n →+* A)
    (a : Profinite.padicIntegersRingObj.{u} ℓ E ⟶ Profinite.continuousMapRingObj A) [IsMonHom a]
    (ha : (Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E n :
        Profinite.padicIntegersRingObj ℓ E ⟶
          Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)) ≫
        Profinite.continuousMapRingObjMap ψ continuous_of_discreteTopology = a)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X))}
    (hK : boundedConstructible _ K) :
    IsIso ((derivedLowerShriekHomOfCompactification a c).app K) := by
  have : IsNoetherian c.Z := isNoetherian_of_locallyOfFiniteType (c.g ≫ aY)
  have h := isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegersToFinite c.g (c.g ≫ aY)
    aY rfl n ψ a ha (boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace _ c.i hK)
  simp only [derivedLowerShriekHomOfCompactification, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  exact IsIso.comp_isIso' h inferInstance

end Integers

end AlgebraicGeometry.ProEtale.CondensedRing
