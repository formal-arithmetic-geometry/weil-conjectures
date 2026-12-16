/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.Constructible
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsEllAdicFinite
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ExtendScalarsTorAmplitude
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ExtendScalars

/-!
# Change of coefficients along composites of admissible coefficient maps

Fix a prime `ℓ`. The coefficient maps of the change-of-coefficients formalism
(`ProEtale.CondensedRing.admissibleCoefficientChange`) are the morphisms of commutative condensed
rings
* the elementary `ℓ`-adic coefficient changes (`ProEtale.CondensedRing.ellAdicCoefficientChange`):
  `𝒪_E ⟶ E`, `E ⟶ F` and `𝒪_E ⟶ 𝒪_F` for `E ≤ F`, `E ⟶ ℚ̄_ℓ` and the reductions of `𝒪_E`;
* the maps `T̲ ⟶ T̲'` induced by ring homomorphisms `T →+* T'` of finite discrete rings in which
  `ℓ` is nilpotent;
* the maps `𝒪̲_E ⟶ A̲` to a finite discrete ring which factor as the reduction
  `𝒪̲_E ⟶ (𝒪_E ⧸ ℓⁿ)̲` followed by the map induced by a ring homomorphism `𝒪_E ⧸ ℓⁿ →+* A`, as
  every continuous ring homomorphism `𝒪_E → A` does
  (`PadicAlgCl.exists_ne_zero_ringHom_comp_integersModPowMk_eq`);

and `ProEtale.CondensedRing.admissibleCoefficientChangeComposite` is the class of their (nonempty)
finite composites. Let `k` be a field in which `ℓ` is invertible. For such a composite `Λ ⟶ Λ'`
and schemes of finite type over `k`, in the namespace
`ProEtale.CondensedRing.admissibleCoefficientChangeComposite`:

* the derived extension of scalars `Λ' ⊗ᴸ_Λ -` sends `Dᵇctf(X, Λ)` into `Dᵇctf(X, Λ')`
  (`constructibleFiniteTor_extendScalars`);
* **direct images**: for a morphism `f : X ⟶ Y`, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is
  an isomorphism for every `K ∈ Dᵇctf(X, Λ)` (`isIso_derivedUpperStarExtendScalarsPushHom_app`,
  and `isIso_derivedUpperStarExtendScalarsPushHom_app_of_over` for a morphism of `k`-schemes).

Here `Dᵇctf` is the class of bounded constructible complexes of finite Tor amplitude. Both
statements hold for each elementary map, and pass to composites through the transitivity of
derived extension of scalars (`Mod.derivedExtendScalarsCompIso`) and of the comparison
(`ProEtale.CondensedRing.isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp`).
For finite rings, preservation of `Dᵇctf` is read on pro-étale sheaves of modules through
`ProEtale.finiteCoefficientDerivedEquivalence`; for the `ℓ`-adic maps, finite Tor amplitude is
preserved by any derived extension of scalars
(`ProEtale.finiteTorAmplitude_leftDerivedExtendScalars_obj`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The admissible coefficient maps: the elementary `ℓ`-adic coefficient changes, the maps of
finite discrete rings in which `ℓ` is nilpotent, and the maps `𝒪̲_E ⟶ A̲` to a finite discrete
ring which factor as the reduction `𝒪̲_E ⟶ (𝒪_E ⧸ ℓⁿ)̲` followed by the map induced by a ring
homomorphism `𝒪_E ⧸ ℓⁿ →+* A`. -/
inductive admissibleCoefficientChange :
    MorphismProperty (CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}))
  | ellAdic {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (a : A ⟶ B)
      (ha : ellAdicCoefficientChange ℓ a) : admissibleCoefficientChange a
  | finite {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
      [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
      [DiscreteTopology T'] [Finite T'] (hT : ∃ m : ℕ, (ℓ : T) ^ m = 0) (ρ : T →+* T') :
      admissibleCoefficientChange
        (toCommMonHom (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology))
  | padicIntegersToFinite (E : FiniteIntermediateField ℓ) {A : Type} [TopologicalSpace A]
      [CommRing A] [IsTopologicalRing A] [DiscreteTopology A] [Finite A] (n : ℕ) [NeZero n]
      (ψ : integersModPow ℓ E.val n →+* A)
      (c : Profinite.padicIntegersRingObj.{u} ℓ E.val ⟶ Profinite.continuousMapRingObj A)
      [IsMonHom c]
      (hc : (Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E.val n :
          Profinite.padicIntegersRingObj ℓ E.val ⟶
            Profinite.continuousMapRingObj (integersModPow ℓ E.val n)) ≫
          Profinite.continuousMapRingObjMap ψ continuous_of_discreteTopology = c) :
      admissibleCoefficientChange (toCommMonHom c)

/-- The finite (nonempty) composites of admissible coefficient maps. -/
inductive admissibleCoefficientChangeComposite :
    MorphismProperty (CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}))
  | of {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (a : A ⟶ B)
      (ha : admissibleCoefficientChange ℓ a) : admissibleCoefficientChangeComposite a
  | comp_of {A B C : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (a : A ⟶ B)
      (b : B ⟶ C) (ha : admissibleCoefficientChangeComposite a)
      (hb : admissibleCoefficientChange ℓ b) : admissibleCoefficientChangeComposite (a ≫ b)

variable {ℓ}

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
`T̲ ⟶ T̲'` sends `Dᵇctf(X, T̲)` into `Dᵇctf(X, T̲')`: under
`ProEtale.finiteCoefficientDerivedEquivalence` it is the derived extension of scalars of
pro-étale sheaves of modules. -/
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

/-- If (Push) for `a` is invertible on `Dᵇctf`, so is (Push) for a morphism `b` of `CommMon` equal
to `toCommMonHom a`. The two comparisons are identified as natural transformations, before
evaluating at an object: comparing the components directly makes the kernel unfold the
comparison. -/
lemma isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq_of_constructibleFiniteTor
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} (b : A ⟶ B)
    (hA : A = CommMon.mk Λ) (hB : B = CommMon.mk Λ') (hb : HEq b (toCommMonHom a))
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K)
    (h : ∀ K' : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)),
      (boundedConstructible (condensedRingObj Λ X) ⊓ _root_.DerivedCategory.finiteTorAmplitude _)
        K' → IsIso ((derivedUpperStarExtendScalarsPushHom a f).app K')) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom b) f).app K) := by
  subst hA hB
  cases hb
  have e : derivedUpperStarExtendScalarsPushHom (ofCommMonHom (toCommMonHom a)) f =
      derivedUpperStarExtendScalarsPushHom a f := rfl
  rw [e]
  exact h K hK

namespace admissibleCoefficientChange

variable {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} {a : A ⟶ B}

/-- An admissible coefficient map `Λ ⟶ Λ'` sends `Dᵇctf(X, Λ)` into `Dᵇctf(X, Λ')`, for a scheme
`X` of finite type over a field in which `ℓ` is invertible. -/
theorem constructibleFiniteTor_extendScalars (ha : admissibleCoefficientChange ℓ a)
    {k : Type u} [Field k] (hℓ : (ℓ : k) ≠ 0) {X : Scheme.{u}} (aX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    (boundedConstructible (condensedRingObj B.X X) ⊓ _root_.DerivedCategory.finiteTorAmplitude _)
      ((L(Mod.extendScalars (coefficientMap (ofCommMonHom a) X))).obj K) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType aX
  cases ha with
  | ellAdic a ha =>
    exact ⟨ha.boundedConstructible_extendScalars K hK.1,
      finiteTorAmplitude_leftDerivedExtendScalars_obj _ hK.2⟩
  | finite hT ρ =>
    have := hasInvertibleExponent_ulift_of_pow_eq_zero hT hℓ aX
    exact constructibleFiniteTor_extendScalars_finiteCoefficient ρ aX hK
  | padicIntegersToFinite E n ψ c hc =>
    have : HasInvertibleExponent (ULift.{u + 1} (integersModPow ℓ E.val n)) X :=
      hasInvertibleExponent_ulift_of_pow_eq_zero ⟨n, by
        rw [← map_natCast (integersModPowMk ℓ E.val n), ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)⟩ hℓ aX
    let r : Profinite.padicIntegersRingObj ℓ E.val ⟶
        Profinite.continuousMapRingObj (integersModPow ℓ E.val n) :=
      Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E.val n
    exact (boundedConstructible _ ⊓ _root_.DerivedCategory.finiteTorAmplitude _).prop_of_iso
      ((Mod.derivedExtendScalarsCompIso (coefficientMap r X)
        (coefficientMap (Profinite.continuousMapRingObjMap ψ continuous_of_discreteTopology) X)
        (coefficientMap c X) (coefficientMap_comp_eq _ _ c hc X)).app K).symm
      (constructibleFiniteTor_extendScalars_finiteCoefficient ψ aX
        (boundedConstructible_inf_finiteTorAmplitude_extendScalars_integersModPowReduction n hK.1))

/-- **(Push) for an admissible coefficient map.** For a morphism `f : X ⟶ Y` of schemes of finite
type over a field `k`, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism for every
`K ∈ Dᵇctf(X, Λ)`. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app (ha : admissibleCoefficientChange ℓ a)
    {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y) (aX : X ⟶ Spec (.of k))
    (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY]
    [QuasiCompact aY] (hf : f ≫ aY = aX)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f).app K) := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType aX
  have : QuasiSeparated f := QuasiSeparated.of_quasiSeparatedSpace f
  cases ha with
  | ellAdic a ha =>
    exact (ellAdicCoefficientChangeComposite.of a ha).isIso_derivedUpperStarExtendScalarsPushHom_app
      f K hK.1
  | finite hT ρ =>
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq_of_constructibleFiniteTor _ f _
      rfl rfl HEq.rfl K hK fun K' hK' ↦
        isIso_derivedUpperStarExtendScalarsPushHom_app_finiteCoefficient ρ f aX aY hf hK'
  | padicIntegersToFinite E n ψ c hc =>
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_heq_of_constructibleFiniteTor c f _
      rfl rfl HEq.rfl K hK fun K' hK' ↦
        isIso_derivedUpperStarExtendScalarsPushHom_app_padicIntegersToFinite f aX aY hf n ψ c hc
          hK'.1

end admissibleCoefficientChange

namespace admissibleCoefficientChangeComposite

variable {A B : CommMon (Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})} {a : A ⟶ B}

/-- **Extension of scalars preserves `Dᵇctf`.** A finite composite `Λ ⟶ Λ'` of admissible
coefficient maps sends `Dᵇctf(X, Λ)` into `Dᵇctf(X, Λ')`, for a scheme `X` of finite type over a
field in which `ℓ` is invertible. -/
theorem constructibleFiniteTor_extendScalars (ha : admissibleCoefficientChangeComposite ℓ a)
    {k : Type u} [Field k] (hℓ : (ℓ : k) ≠ 0) {X : Scheme.{u}} (aX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX]
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    (boundedConstructible (condensedRingObj B.X X) ⊓ _root_.DerivedCategory.finiteTorAmplitude _)
      ((L(Mod.extendScalars (coefficientMap (ofCommMonHom a) X))).obj K) := by
  induction ha with
  | of a ha => exact ha.constructibleFiniteTor_extendScalars hℓ aX K hK
  | comp_of a b _ hb ih =>
    exact (boundedConstructible _ ⊓ _root_.DerivedCategory.finiteTorAmplitude _).prop_of_iso
      ((Mod.derivedExtendScalarsCompIso (coefficientMap (ofCommMonHom a) X)
        (coefficientMap (ofCommMonHom b) X) (coefficientMap (ofCommMonHom (a ≫ b)) X)
        (coefficientMap_comp_eq (ofCommMonHom a) (ofCommMonHom b) _ rfl X)).app K).symm
      (hb.constructibleFiniteTor_extendScalars hℓ aX _ (ih K hK))

/-- **(Push) for composite coefficient maps.** Let `Λ ⟶ Λ'` be a finite composite of admissible
coefficient maps and `f : X ⟶ Y` a morphism of schemes of finite type over a field in which `ℓ` is
invertible. For every `K ∈ Dᵇctf(X, Λ)`, the comparison `(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an
isomorphism. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app
    (ha : admissibleCoefficientChangeComposite ℓ a) {k : Type u} [Field k] (hℓ : (ℓ : k) ≠ 0)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (aX : X ⟶ Spec (.of k)) (aY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType aX] [QuasiCompact aX] [LocallyOfFiniteType aY] [QuasiCompact aY]
    (hf : f ≫ aY = aX)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj A.X X)))
    (hK : (boundedConstructible (condensedRingObj A.X X) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f).app K) := by
  induction ha with
  | of a ha => exact ha.isIso_derivedUpperStarExtendScalarsPushHom_app f aX aY hf K hK
  | comp_of a b ha hb ih =>
    have := ih K hK
    have := hb.isIso_derivedUpperStarExtendScalarsPushHom_app f aX aY hf _
      (ha.constructibleFiniteTor_extendScalars hℓ aX K hK)
    exact isIso_derivedUpperStarExtendScalarsPushHom_app_of_coefficient_comp (ofCommMonHom a)
      (ofCommMonHom b) (ofCommMonHom (a ≫ b)) f rfl K

/-- **(Push) for composite coefficient maps over a field.** Let `Λ ⟶ Λ'` be a finite composite of
admissible coefficient maps and `f : X ⟶ Y` a morphism of schemes of finite type over a field in
which `ℓ` is invertible. For every `K ∈ Dᵇctf(X, Λ)`, the comparison
`(Rf_* K)_{Λ'} ⟶ Rf_*(K_{Λ'})` is an isomorphism. -/
theorem isIso_derivedUpperStarExtendScalarsPushHom_app_of_over
    (ha : admissibleCoefficientChangeComposite ℓ a) {k : Type u} [Field k] (hℓ : (ℓ : k) ≠ 0)
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (f : X ⟶ Y)
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj A.X X.left)))
    (hK : (boundedConstructible (condensedRingObj A.X X.left) ⊓
      _root_.DerivedCategory.finiteTorAmplitude _) K) :
    IsIso ((derivedUpperStarExtendScalarsPushHom (ofCommMonHom a) f.left).app K) :=
  ha.isIso_derivedUpperStarExtendScalarsPushHom_app hℓ f.left X.hom Y.hom (Over.w f) K hK

end admissibleCoefficientChangeComposite

end AlgebraicGeometry.ProEtale.CondensedRing
