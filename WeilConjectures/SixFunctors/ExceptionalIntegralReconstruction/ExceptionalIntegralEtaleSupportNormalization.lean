/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import WeilConjectures.AlgebraicGeometry.Etale.Brown.EtaleBrownGeometryNormalization
import all WeilConjectures.SmoothPurity.Integral.IntegralExceptionalInverseImage

/-!
# Normalization of étale compact support on strict systems

Étale compact support `Rg_* j_!` on strict systems of sheaves of `𝒪_E/ϖⁿ`-modules preserves
bounded-below systems, and sends normalized systems to normalized systems: compact support
commutes with the reduction maps `𝒪_E/ϖᵐ → 𝒪_E/ϖⁿ`. The normalization statement is the
proper and open projection formulas of the geometric comparisons
(`StrictEtaleBrownGeometry.isNormalizedCoefficientSystem_functor_obj`).

## References

* [Zheng, Proposition 2.29 and Lemma 5.22]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralReconstruction
open SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- Étale compact support on strict systems preserves bounded-below systems. -/
theorem exists_isGE_etaleCompactSupport_obj {X Y : Scheme.{u}} {f : X ⟶ Y}
    (c : Compactification f)
    (S : StrictEtaleCompactSupport (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) c)
    (K : DerivedCategory (strictEtaleCoefficientSystem X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)))
    (hK : ∃ a : ℤ, K.IsGE a) : ∃ a : ℤ, (S.functor.obj K).IsGE a := by
  obtain ⟨a, ha⟩ := hK
  have := S.property.1.1
  have := S.property.1.2
  let e : S.derivedOpen ≅ S.val.openExtension.mapDerivedCategory :=
    Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
      (DerivedCategory.Q ⋙ S.derivedOpen)
      (DerivedCategory.Q ⋙ S.val.openExtension.mapDerivedCategory) _ _
      (S.val.openFactors ≪≫ (Functor.mapDerivedCategoryFactors _).symm)
  have := S.val.openExtension.isGE_mapDerivedCategory_obj K a
  have hO : (S.derivedOpen.obj K).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso (e.app K).symm a
  exact S.val.properDerived.boundedBelow _ ⟨a, hO⟩

/-- Étale compact support on strict systems sends normalized systems to normalized systems:
it commutes with the reductions `𝒪_E/ϖᵐ → 𝒪_E/ϖⁿ`. -/
theorem exceptionalIntegralEtaleSupportNormalization
    (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
    [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
    [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (c : Compactification f)
    (S : StrictEtaleCompactSupport (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) c)
    (K : DerivedCategory (strictEtaleCoefficientSystem X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)))
    (hn : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ S.PX K) :
    IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ S.PY (S.functor.obj K) := by
  obtain ⟨-, -, hfinite, htorsion⟩ := exceptionalStages l E
  obtain ⟨G⟩ := etaleBrownGeometricComparisons D l hl _ _ hfinite htorsion f c S
  exact G.isNormalizedCoefficientSystem_functor_obj K hn

end WeilConjectures.ExceptionalIntegralReconstruction
