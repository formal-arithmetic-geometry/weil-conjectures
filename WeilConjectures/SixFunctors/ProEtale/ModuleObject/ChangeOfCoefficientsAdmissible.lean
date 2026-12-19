/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.RingObjects.Condensed.PadicIntegersRingObjMap
public import WeilConjectures.Compactification.Over
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.Constructible
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsEllAdic
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsEllAdicFinite
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsFinite
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ExtendScalarsTorAmplitude
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Open.OpenExtensionConstructibleFiniteTor
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReadingUpperShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ExtendScalars

/-!
# Change of coefficients along composites of admissible coefficient maps

Fix a prime `ℓ` and a field `k`. A finite discrete ring is *admissible* over `k` if its exponent
is invertible in `k`. The admissible coefficient maps over `k`
(`ProEtale.CondensedRing.admissibleCoefficientChange`) are the morphisms of commutative condensed
rings

* the elementary `ℓ`-adic coefficient changes (`ProEtale.CondensedRing.ellAdicCoefficientChange`):
  `𝒪_E ⟶ E`, `E ⟶ F` and `𝒪_E ⟶ 𝒪_F` for `E ≤ F`, `E ⟶ ℚ̄_ℓ` and the reductions of `𝒪_E`;
* the maps `A̲ ⟶ B̲` induced by ring homomorphisms `A →+* B` of finite admissible rings;
* the maps `𝒪̲_E ⟶ A̲` induced by continuous ring homomorphisms `𝒪_E →+* A` to finite admissible
  rings,

and `ProEtale.CondensedRing.admissibleCoefficientChangeComposite` is the class of their (nonempty)
finite composites. Assume `ℓ` is invertible in `k`. For such a composite `Λ ⟶ Λ'` and schemes of
finite type over `k`, in the namespace
`ProEtale.CondensedRing.admissibleCoefficientChangeComposite`:

* the derived extension of scalars `Λ' ⊗ᴸ_Λ -` sends `Dᵇctf(X, Λ)` into `Dᵇctf(X, Λ')`
  (`constructibleFiniteTor_extendScalars`);
* **direct images**: for a morphism `f : X ⟶ Y`, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is
  an isomorphism for every `K ∈ Dᵇctf(X, Λ)` (`isIso_derivedUpperStarExtendScalarsPushHom_app`,
  and `isIso_derivedUpperStarExtendScalarsPushHom_app_of_over` for a morphism of `k`-schemes);
* **compactly supported direct images**: for a compactification `X ⟶[i] Z ⟶[g] Y` of a morphism
  `f` of separated `k`-schemes of finite type, the comparison `(Rf_! K)_{Λ'} ⟶ Rf_!(K_{Λ'})` is an
  isomorphism for every `K ∈ Dᵇctf(X, Λ)` (`isIso_derivedLowerShriekHomOfCompactification_app`).

Here `Dᵇctf` is the class of bounded constructible complexes of finite Tor amplitude.

## Implementation details

The statements hold for each elementary map, and pass to composites through the transitivity of
derived extension of scalars (`Mod.derivedExtendScalarsCompIso`) and of the comparison
(`ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp`).
For finite rings, preservation of `Dᵇctf` is read on pro-étale sheaves of modules: under
`ProEtale.finiteCoefficientDerivedEquivalence`, the derived extension of scalars along `A̲ ⟶ B̲`
is the derived extension of scalars of pro-étale sheaves of modules
(`constructibleFiniteTor_extendScalars_finiteCoefficient`). For the `ℓ`-adic maps, finite Tor
amplitude is preserved by any derived extension of scalars
(`ProEtale.finiteTorAmplitude_leftDerivedExtendScalars_obj`). A continuous map `𝒪_E →+* A` factors
through a reduction `𝒪_E ⧸ ℓⁿ` (`PadicAlgCl.exists_ne_zero_ringHom_comp_integersModPowMk_eq`).
The comparison for `Rf_!` is (Push) for `g` at `i_! K`, and `i_!` preserves `Dᵇctf`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k]

/-- The admissible coefficient maps over a field `k`: the elementary `ℓ`-adic coefficient changes,
the maps `A̲ ⟶ B̲` induced by homomorphisms of finite discrete rings whose exponents are invertible
in `k`, and the maps `𝒪̲_E ⟶ A̲` induced by continuous homomorphisms to such rings. -/
inductive admissibleCoefficientChange :
    MorphismProperty (CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}))
  | ellAdic {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (a : A ⟶ B)
      (ha : ellAdicCoefficientChange ℓ a) : admissibleCoefficientChange a
  | finite {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
      [DiscreteTopology T] [Finite T] [HasInvertibleExponent T (Spec (.of k))]
      [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T'] [DiscreteTopology T'] [Finite T']
      [HasInvertibleExponent T' (Spec (.of k))] (ρ : T →+* T') :
      admissibleCoefficientChange
        (toCommMonHom (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology))
  | padicIntegersToFinite (E : FiniteIntermediateField ℓ) {A : Type} [TopologicalSpace A]
      [CommRing A] [IsTopologicalRing A] [DiscreteTopology A] [Finite A]
      [HasInvertibleExponent A (Spec (.of k))] (φ : integers ℓ E.val →+* A)
      (hφ : letI := normedFieldOfAlgebra ℓ E.val; Continuous φ) :
      admissibleCoefficientChange
        (toCommMonHom (Profinite.padicIntegersRingObjMap.{u} ℓ E.val φ hφ))

/-- The finite (nonempty) composites of admissible coefficient maps over `k`. -/
inductive admissibleCoefficientChangeComposite :
    MorphismProperty (CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}))
  | of {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (a : A ⟶ B)
      (ha : admissibleCoefficientChange ℓ k a) : admissibleCoefficientChangeComposite a
  | comp_of {A B C : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (a : A ⟶ B)
      (b : B ⟶ C) (ha : admissibleCoefficientChangeComposite a)
      (hb : admissibleCoefficientChange ℓ k b) : admissibleCoefficientChangeComposite (a ≫ b)

variable {ℓ k}

/-- If `ℓ` is nilpotent in `T` and invertible in a field `k`, the exponent of `T` is invertible on
every `k`-scheme. -/
lemma hasInvertibleExponent_ulift_of_pow_eq_zero {T : Type} [CommRing T]
    (hT : ∃ m : ℕ, (ℓ : T) ^ m = 0) {k : Type u} [Field k] (hℓ : (ℓ : k) ≠ 0) {X : Scheme.{u}}
    (aX : X ⟶ Spec (.of k)) : HasInvertibleExponent (ULift.{u + 1} T) X := by
  obtain ⟨m, hm⟩ := hT
  refine ⟨ℓ ^ m, pow_pos (Fact.out : ℓ.Prime).pos m, ULift.down_injective (by simp [hm]), ?_⟩
  simpa using ((Ne.isUnit hℓ).pow m).map ((Scheme.ΓSpecIso (.of k)).inv ≫ aX.appTop).hom

section Finite

variable {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T')

/-- Let `ρ : T →+* T'` be a homomorphism of finite discrete rings and `X` a scheme of finite type
over a field `k` on which the exponent of `T` is invertible. The derived extension of scalars along
`T̲ ⟶ T̲'` sends `Dᵇctf(X, T̲)` into `Dᵇctf(X, T̲')`. -/
theorem constructibleFiniteTor_extendScalars_finiteCoefficient {k : Type u} [Field k]
    {X : Scheme.{u}} (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX]
    [HasInvertibleExponent (ULift.{u + 1} T) X]
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X))}
    (hK : (boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T) X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    (boundedConstructible (condensedRingObj (Profinite.continuousMapRingObj T') X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _)
      ((L(Mod.extendScalars (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
        continuous_of_discreteTopology) X))).obj K) := by
  let := ρ.ulift.toAlgebra
  rw [← constructibleFiniteTor_finiteCoefficientDerivedEquivalence_functor_obj_iff] at hK ⊢
  exact (ProEtale.DerivedCategory.constructibleFiniteTor _ X).prop_of_iso
    ((finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso X ρ).app K)
    (constructibleFiniteTor_leftDerivedSheafExtendScalars aX hK)

end Finite

namespace admissibleCoefficientChange

variable {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} {a : A ⟶ B}

/-- An admissible coefficient map `Λ ⟶ Λ'` sends `Dᵇctf(X, Λ)` into `Dᵇctf(X, Λ')`, for a scheme
`X` of finite type over a field in which `ℓ` is invertible. -/
theorem constructibleFiniteTor_extendScalars (ha : admissibleCoefficientChange ℓ k a)
    (hℓ : (ℓ : k) ≠ 0) {X : Scheme.{u}} (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX]
    [QuasiCompact aX]
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X))}
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    (boundedConstructible (condensedRingObj B.X X) ⊓ _root_.DerivedCategory.finiteTorAmplitude _)
      ((L(Mod.extendScalars (coefficientMap (ofCommMonHom a) X))).obj K) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType aX
  have (T : Type) [CommRing T] [HasInvertibleExponent (ULift.{u + 1} T) (Spec (.of k))] :
      HasInvertibleExponent (ULift.{u + 1} T) X := .of_hom aX
  cases ha with
  | ellAdic a ha =>
    exact ⟨ha.boundedConstructible_extendScalars K hK.1,
      finiteTorAmplitude_leftDerivedExtendScalars_obj _ hK.2⟩
  | finite ρ =>
    exact constructibleFiniteTor_extendScalars_finiteCoefficient ρ aX hK
  | padicIntegersToFinite E φ hφ =>
    obtain ⟨n, hn, ψ, hψ⟩ := exists_ne_zero_ringHom_comp_integersModPowMk_eq ℓ E.val φ hφ
    have : NeZero n := ⟨hn⟩
    subst hψ
    have : HasInvertibleExponent (ULift.{u + 1} (integersModPow ℓ E.val n)) X :=
      hasInvertibleExponent_ulift_of_pow_eq_zero ⟨n, by
        rw [← map_natCast (integersModPowMk ℓ E.val n), ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)⟩ hℓ aX
    let a : Profinite.padicIntegersRingObj ℓ E.val ⟶
        Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E.val n) :=
      Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E.val n
    let b := Profinite.continuousMapRingObjMap.{u} ψ continuous_of_discreteTopology
    have hab : a ≫ b = Profinite.padicIntegersRingObjMap.{u} ℓ E.val _ hφ :=
      (Profinite.padicIntegersRingObjMap_comp_integersModPowMk ℓ E.val n ψ _).symm
    exact ObjectProperty.prop_of_iso _
      ((Mod.derivedExtendScalarsCompIso (coefficientMap a X) (coefficientMap b X) _
        (coefficientMap_comp_eq a b _ hab X)).app K).symm
      (constructibleFiniteTor_extendScalars_finiteCoefficient ψ aX
        (boundedConstructible_inf_finiteTorAmplitude_extendScalars_integersModPowReduction n hK.1))

/-- **(Push) for an admissible coefficient map**: for a morphism `f : X ⟶ Y` of schemes of
finite type over `k`, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism for every
`K ∈ Dᵇctf(X, Λ)`. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app (ha : admissibleCoefficientChange ℓ k a)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY] [QuasiCompact aY]
    (hf : f ≫ aY = aX)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X))}
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f).app K) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType aX
  cases ha with
  | ellAdic a ha =>
    have : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace f
    obtain ⟨n, hn⟩ := exists_isGE_of_boundedConstructible hK.1
    exact ha.isIso_derivedUpperStarExtendScalarsPushHom_app f K n
  | finite ρ =>
    -- compare the comparisons as natural transformations: componentwise, the kernel unfolds them
    have e : derivedUpperStarExtendScalarsPushHom (ofCommMonHom (toCommMonHom
        (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology))) f =
        derivedUpperStarExtendScalarsPushHom
          (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) f := rfl
    rw [e]
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient ρ f aX aY hf hK
  | padicIntegersToFinite E φ hφ =>
    obtain ⟨n, hn, ψ, hψ⟩ := exists_ne_zero_ringHom_comp_integersModPowMk_eq ℓ E.val φ hφ
    have : NeZero n := ⟨hn⟩
    subst hψ
    -- compare the comparisons as natural transformations: componentwise, the kernel unfolds them
    have e : derivedUpperStarExtendScalarsPushHom (ofCommMonHom (toCommMonHom
        (Profinite.padicIntegersRingObjMap.{u} ℓ E.val _ hφ))) f =
        derivedUpperStarExtendScalarsPushHom (Profinite.padicIntegersRingObjMap.{u} ℓ E.val _ hφ)
          f := rfl
    rw [e]
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegersToFinite f aX aY hf n ψ _
      ((Profinite.padicIntegersRingObjMap_comp_integersModPowMk ℓ E.val n ψ _).symm)
      hK.1

end admissibleCoefficientChange

namespace admissibleCoefficientChangeComposite

variable {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} {a : A ⟶ B}

/-- **Extension of scalars preserves `Dᵇctf`.** A finite composite `Λ ⟶ Λ'` of admissible
coefficient maps sends `Dᵇctf(X, Λ)` into `Dᵇctf(X, Λ')`, for a scheme `X` of finite type over a
field in which `ℓ` is invertible. -/
theorem constructibleFiniteTor_extendScalars (ha : admissibleCoefficientChangeComposite ℓ k a)
    (hℓ : (ℓ : k) ≠ 0) {X : Scheme.{u}} (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX]
    [QuasiCompact aX]
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X))}
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    (boundedConstructible (condensedRingObj B.X X) ⊓ _root_.DerivedCategory.finiteTorAmplitude _)
      ((L(Mod.extendScalars (coefficientMap (ofCommMonHom a) X))).obj K) := by
  induction ha with
  | of a ha => exact ha.constructibleFiniteTor_extendScalars hℓ aX hK
  | comp_of a b _ hb ih =>
    exact ObjectProperty.prop_of_iso _
      ((Mod.derivedExtendScalarsCompIso (coefficientMap (ofCommMonHom a) X)
        (coefficientMap (ofCommMonHom b) X) (coefficientMap (ofCommMonHom (a ≫ b)) X)
        (coefficientMap_comp_eq (ofCommMonHom a) (ofCommMonHom b) _ rfl X)).app K).symm
      (hb.constructibleFiniteTor_extendScalars hℓ aX (ih hK))

/-- **(Push) for composite coefficient maps.** Let `Λ ⟶ Λ'` be a finite composite of admissible
coefficient maps and `f : X ⟶ Y` a morphism of schemes of finite type over a field in which `ℓ` is
invertible. For every `K ∈ Dᵇctf(X, Λ)`, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an
isomorphism. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app
    (ha : admissibleCoefficientChangeComposite ℓ k a) (hℓ : (ℓ : k) ≠ 0) {X Y : Scheme.{u}}
    (f : X ⟶ Y) (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY] [QuasiCompact aY]
    (hf : f ≫ aY = aX)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X))}
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f).app K) := by
  induction ha with
  | of a ha => exact ha.isIso_derivedUpperStarExtendScalarsPushHom_app f aX aY hf hK
  | comp_of a b ha hb ih =>
    have := ih hK
    have := hb.isIso_derivedUpperStarExtendScalarsPushHom_app f aX aY hf
      (ha.constructibleFiniteTor_extendScalars hℓ aX hK)
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp (ofCommMonHom a)
      (ofCommMonHom b) (ofCommMonHom (a ≫ b)) f rfl K

/-- **(Push) for composite coefficient maps over a field.** Let `Λ ⟶ Λ'` be a finite composite of
admissible coefficient maps and `f : X ⟶ Y` a morphism of schemes of finite type over a field in
which `ℓ` is invertible. For every `K ∈ Dᵇctf(X, Λ)`, the comparison
`(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_of_over
    (ha : admissibleCoefficientChangeComposite ℓ k a) (hℓ : (ℓ : k) ≠ 0)
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (f : X ⟶ Y)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj A.X X.left))}
    (hK : (boundedConstructible (condensedRingObj A.X X.left) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f.left).app K) :=
  ha.isIso_derivedUpperStarExtendScalarsPushHom_app hℓ f.left X.hom Y.hom (Over.w f) hK

/-- **Change of coefficients for compactly supported direct images.** Let `Λ ⟶ Λ'` be a finite
composite of admissible coefficient maps over a field `k` in which `ℓ` is invertible, `f : X ⟶ Y`
a morphism of separated `k`-schemes of finite type and `c` a compactification of `f`. For every
`K ∈ Dᵇctf(X, Λ)`, the comparison `(Rf_! K)_{Λ'} ⟶ Rf_!(K_{Λ'})` is an isomorphism. -/
theorem isIso_derivedLowerShriekHomOfCompactification_app
    (ha : admissibleCoefficientChangeComposite ℓ k a) (hℓ : (ℓ : k) ≠ 0)
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] {f : X ⟶ Y}
    (c : Compactification f.left)
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj A.X X.left))}
    (hK : (boundedConstructible (condensedRingObj A.X X.left) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedLowerShriekHomOfCompactification (ofCommMonHom a) c).app K) := by
  have := c.isProper
  have := c.isOpenImmersion
  have : IsNoetherian c.Z := isNoetherian_left c.overObj
  obtain ⟨m, n, hn⟩ := hK.2
  have h := ha.isIso_derivedUpperStarExtendScalarsPushHom_app hℓ c.g c.overObj.hom Y.hom rfl
    ⟨boundedConstructible_openImmersionLowerShriek_obj_of_noetherianSpace A.X c.i hK.1,
      m, n, torAmplitudeIn_openImmersionLowerShriek_mapDerivedCategory_obj k A.X c.overI hn⟩
  simp only [derivedLowerShriekHomOfCompactification, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id]
  exact IsIso.comp_isIso' h inferInstance

end admissibleCoefficientChangeComposite

end AlgebraicGeometry.ProEtale.CondensedRing
