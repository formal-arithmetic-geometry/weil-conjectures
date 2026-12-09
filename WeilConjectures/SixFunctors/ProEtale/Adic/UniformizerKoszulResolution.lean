/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.DeligneLaumon.PrincipalKoszulStrictReplacement.PrincipalKoszulStrictReplacement

/-!
# Two-term resolutions of the finite quotients of `𝒪_{E,X}`

Let `E` be a finite extension of `ℚ_ℓ` with uniformiser `ϖ`, `X` a scheme and `R = 𝒪_{E,X}` the
completed coefficient sheaf on `X_proét`. For `n : ℕ` write `Bₙ = (𝒪_E / ϖⁿ⁺¹)_X`.

- `AlgebraicGeometry.ProEtale.quasiIso_uniformizerKoszulAugmentation`: the augmentation
  `[R --ϖⁿ⁺¹--> R] ⟶ Bₙ[0]` of the two-term Koszul complex in degrees `-1, 0` is a
  quasi-isomorphism;
- `AlgebraicGeometry.ProEtale.uniformizerKoszulTransition_augmentation`: the chain map `(ϖ, id)`
  from `[R --ϖⁿ⁺²--> R]` to `[R --ϖⁿ⁺¹--> R]` is compatible with the augmentations and the
  reduction `Bₙ₊₁ ⟶ Bₙ`, so in the derived category it is the reduction map.
-/

@[expose] public section

universe t u

open CategoryTheory Limits WeilConjectures WeilConjectures.PrincipalKoszulStrictReplacement

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (X : Scheme.{t})

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local instance 20000] principalKoszulHasSheafCompose

/-- The derived category of sheaves of `𝒪_{E,X}`-modules on `X_proét`. -/
noncomputable instance hasDerivedCategoryCompletedIntegralModules :
    HasDerivedCategory (Modules l E X) :=
  HasDerivedCategory.standard _

/-- The augmentation `[𝒪_{E,X} --ϖⁿ⁺¹--> 𝒪_{E,X}] ⟶ (𝒪_E / ϖⁿ⁺¹)_X[0]` is a
quasi-isomorphism: multiplication by `ϖⁿ⁺¹` is injective with cokernel `(𝒪_E / ϖⁿ⁺¹)_X`. -/
instance quasiIso_uniformizerKoszulAugmentation (n : ℕ) : QuasiIso (augmentation l E X n) := by
  obtain ⟨hs, hq⟩ := completed_exact l E X n
  have : Mono (multiplication l E X n) := hs.mono_f
  have : QuasiIso (principalAugmentation (completedIntegralCommRingSheafUnrestricted l E X)
      (uniformizer l E X) n) := by
    let F := CochainComplex.singleFunctor (Modules l E X) 0
    let f := multiplication l E X n
    have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_cokernel f }
    have : F.PreservesZeroMorphisms :=
      inferInstanceAs (HomologicalComplex.single _ (.up ℤ) 0).PreservesZeroMorphisms
    have : PreservesFiniteLimits F :=
      inferInstanceAs (PreservesFiniteLimits (HomologicalComplex.single _ (.up ℤ) 0))
    have : PreservesFiniteColimits F :=
      inferInstanceAs (PreservesFiniteColimits (HomologicalComplex.single _ (.up ℤ) 0))
    exact CochainComplex.mappingCone.quasiIso_descShortComplex (hS.map_of_exact F)
  unfold augmentation
  infer_instance

/-- **Transition maps of the two-term resolutions**: the chain map `(ϖ, id)` from
`[𝒪_{E,X} --ϖⁿ⁺²--> 𝒪_{E,X}]` to `[𝒪_{E,X} --ϖⁿ⁺¹--> 𝒪_{E,X}]` commutes with the augmentations
to `(𝒪_E / ϖⁿ⁺²)_X[0]` and `(𝒪_E / ϖⁿ⁺¹)_X[0]` and the reduction map between them. Hence, the
augmentations being quasi-isomorphisms, it represents the reduction map in
`D(X_proét, 𝒪_E)`. -/
theorem uniformizerKoszulTransition_augmentation (n : ℕ) :
    principalKoszulTransition (completedIntegralCommRingSheafUnrestricted l E X)
        (uniformizer l E X) n ≫ augmentation l E X n =
      augmentation l E X (n + 1) ≫
        (CochainComplex.singleFunctor (Modules l E X) 0).map (residueStep l E X n) ∧
    (DerivedCategory.Q (C := Modules l E X)).map (principalKoszulTransition
        (completedIntegralCommRingSheafUnrestricted l E X) (uniformizer l E X) n :
          koszul l E X (n + 1) ⟶ koszul l E X n) =
      (DerivedCategory.Q (C := Modules l E X)).map (augmentation l E X (n + 1)) ≫
        (DerivedCategory.Q (C := Modules l E X)).map
          ((CochainComplex.singleFunctor (Modules l E X) 0).map (residueStep l E X n)) ≫
        inv ((DerivedCategory.Q (C := Modules l E X)).map (augmentation l E X n)) := by
  have h : (principalKoszulTransition (completedIntegralCommRingSheafUnrestricted l E X)
        (uniformizer l E X) n : koszul l E X (n + 1) ⟶ koszul l E X n) ≫
        augmentation l E X n =
      augmentation l E X (n + 1) ≫
        (CochainComplex.singleFunctor (Modules l E X) 0).map (residueStep l E X n) := by
    have hp : projection l E X (n + 1) ≫ residueStep l E X n = projection l E X n := by
      apply (residue l E X n).unitHomEquiv.injective
      rw [SheafOfModules.unitHomEquiv_comp_apply]
      simp only [projection, Equiv.apply_symm_apply]
      ext U
      change (integralCoefficientSheafTransition l E X n).hom.app U 1 = 1
      exact map_one _
    have hq :
        cokernel.desc _ (cokernel.π (multiplication l E X n))
            (principalQuotient_transition_zero
              (completedIntegralCommRingSheafUnrestricted l E X) (uniformizer l E X) n) ≫
          quotientComparison l E X n =
        quotientComparison l E X (n + 1) ≫ residueStep l E X n := by
      apply (cancel_epi (cokernel.π (multiplication l E X (n + 1)))).1
      simpa only [quotientComparison, cokernel.π_desc_assoc, cokernel.π_desc] using hp.symm
    unfold augmentation
    rw [← Category.assoc, principalAugmentation_naturality, Category.assoc, Category.assoc]
    apply congrArg (fun z ↦ principalAugmentation
      (completedIntegralCommRingSheafUnrestricted l E X) (uniformizer l E X) (n + 1) ≫ z)
    change (CochainComplex.singleFunctor (Modules l E X) 0).map _ ≫
      (CochainComplex.singleFunctor (Modules l E X) 0).map _ = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (CochainComplex.singleFunctor (Modules l E X) 0).map hq
  refine ⟨h, ?_⟩
  rw [← Category.assoc, ← Functor.map_comp, IsIso.eq_comp_inv, ← Functor.map_comp, h]

end AlgebraicGeometry.ProEtale
