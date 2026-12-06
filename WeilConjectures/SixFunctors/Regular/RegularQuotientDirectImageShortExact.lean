/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.Regular.RegularQuotientDirectImageScalar
public import WeilConjectures.SixFunctors.Regular.RegularQuotientInjectiveKernel

/-! # Direct image of the uniformizer-power short exact sequence

For a short exact sequence `0 → A → X → X → 0` of complexes of completed coefficient modules
whose second map is the uniformizer-power scalar and whose middle term is termwise injective,
the termwise direct image is again short exact, the second map being the uniformizer-power
scalar on the base.

The compatibilities of the termwise image of mapping cones with additive functors are in
Mathlib: `CochainComplex.mappingCone.mapHomologicalComplexIso`,
`CochainComplex.mappingCone.map_δ` and
`CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex`.

## References

* [Stacks, Tag 015Y](https://stacks.math.columbia.edu/tag/015Y)
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open SheafOfModules SheafOfModules.RegularQuotientCone
namespace WeilConjectures

attribute [-instance] PrincipalKoszulStrictReplacement.siteSmall
  PrincipalKoszulStrictReplacement.abSheafify PrincipalKoszulStrictReplacement.abLocallyBijective
  integralCoefficientAbSheafify integralCoefficientAbLocallyBijective
  scalarReductionSourceDerived scalarReductionTargetDerived
  GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local instance] HasDerivedCategory.standard
attribute [local irreducible] HasDerivedCategory.standard

private local instance (T : Scheme.{u}) : EssentiallySmall.{u+1} T.ProEt :=
  essentiallySmallSelf.{0,u,u+1} _
private local instance (T : Scheme.{u}) :
    HasSheafify (Scheme.ProEt.topology T) AddCommGrpCat.{u+1} :=
  integralCoefficientAbSheafify.{u,u} T
private local instance (T : Scheme.{u}) :
    (Scheme.ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u+1} :=
  integralCoefficientAbLocallyBijective.{u,u} T
attribute [local instance] scalarReductionRestrictionLimits scalarReductionRestrictionColimits

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E] {U V : Scheme.{u}} (g : U ⟶ V) (n : ℕ)

/-- The termwise direct image of a complex map killed by the uniformizer-power scalar, followed
by the uniformizer-power scalar on the base, vanishes. -/
theorem directImage_map_comp_scalar_eq_zero
    {A X : CochainComplex (scalarReductionSource.{u, u} l E U) ℤ} (ε : A ⟶ X)
    (hε : ε ≫ (complexScalar (completedIntegralCommRingSheafUnrestricted l E U)
      (reductionScalarSection l E U n)).app X = 0) :
    ((Scheme.proEtaleRingModuleDirectImage g ((PurCompactSupport.completed l E).ring V)
        ((PurCompactSupport.completed l E).ring U)
          ((PurCompactSupport.completed l E).pull g)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map ε ≫
      (complexScalar (completedIntegralCommRingSheafUnrestricted l E V)
        (reductionScalarSection l E V n)).app
        (((Scheme.proEtaleRingModuleDirectImage g ((PurCompactSupport.completed l E).ring V)
          ((PurCompactSupport.completed l E).ring U)
            ((PurCompactSupport.completed l E).pull g)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X) = 0 := by
  rw [complexScalar_directImage, ← Functor.map_comp, hε, Functor.map_zero]

/-- The termwise direct image of a short exact sequence `0 → A → X → X → 0` whose second map is
the uniformizer-power scalar and whose middle term is termwise injective is short exact, with
second map the uniformizer-power scalar on the base. -/
theorem shortExact_directImage_scalar
    {A X : CochainComplex (scalarReductionSource.{u, u} l E U) ℤ} (ε : A ⟶ X)
    (hε : ε ≫ (complexScalar (completedIntegralCommRingSheafUnrestricted l E U)
      (reductionScalarSection l E U n)).app X = 0)
    (hS : (ShortComplex.mk ε ((complexScalar (completedIntegralCommRingSheafUnrestricted l E U)
      (reductionScalarSection l E U n)).app X) hε).ShortExact)
    (hX : ∀ i, Injective (X.X i)) :
    (ShortComplex.mk (((Scheme.proEtaleRingModuleDirectImage g
        ((PurCompactSupport.completed l E).ring V) ((PurCompactSupport.completed l E).ring U)
          ((PurCompactSupport.completed l E).pull g)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map ε)
      ((complexScalar (completedIntegralCommRingSheafUnrestricted l E V)
        (reductionScalarSection l E V n)).app
        (((Scheme.proEtaleRingModuleDirectImage g ((PurCompactSupport.completed l E).ring V)
          ((PurCompactSupport.completed l E).ring U)
            ((PurCompactSupport.completed l E).pull g)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj X))
      (directImage_map_comp_scalar_eq_zero l E g n ε hε)).ShortExact := by
  let G := Scheme.proEtaleRingModuleDirectImage g ((PurCompactSupport.completed l E).ring V)
    ((PurCompactSupport.completed l E).ring U) ((PurCompactSupport.completed l E).pull g)
  have adj := (Scheme.proEtaleRingModuleOperations_properties g
    ((PurCompactSupport.completed l E).ring V) ((PurCompactSupport.completed l E).ring U)
      ((PurCompactSupport.completed l E).pull g)).2.2.2.2.some
  have : PreservesFiniteLimits G := (adj.rightAdjoint_preservesLimits.{0, 0}).preservesFiniteLimits
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i ↦ ?_)
  have hi := hS.map_of_exact (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)
  have hm : Mono (ε.f i) := hi.mono_f
  have := hX i
  have := injective_proEtaleRingModuleDirectImage_obj g ((PurCompactSupport.completed l E).ring V)
    ((PurCompactSupport.completed l E).ring U) ((PurCompactSupport.completed l E).pull g) (X.X i)
  have hg := HomologicalComplex.congr_hom (complexScalar_directImage l E g n X) i
  refine
    { exact := ?_
      mono_f := G.map_mono (ε.f i)
      epi_g := (scalarReductionCoinduction_counit_shortExact l E V n (G.obj (X.X i))).epi_g }
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (hi.exact.map_of_mono_of_preservesKernel G hm inferInstance)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp [G]
  · simp [G, hg]

end WeilConjectures
