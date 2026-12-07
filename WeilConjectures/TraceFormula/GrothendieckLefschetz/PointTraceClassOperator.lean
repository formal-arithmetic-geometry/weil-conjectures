/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag
import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativePullbackBaseChange

/-!
# The global operator of the graph correspondence of the identity on the point

For the graph correspondence `(𝟙, 𝟙)` on the point `s = Spec Ω` with coefficient
`ψ : L(𝟙)^* K ⟶ K`, the global operator before global sections is `R(𝟙)_!` of `ψ` read through
`L(𝟙)^* ≅ 𝟭` (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.lowerShriekOperator_pointGraph`),
so that its trace is the trace of `ψ`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.trace_lowerShriekOperator_pointGraph`).

## Implementation details

The module `WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativePullbackBaseChange`
declares instances of `HasDerivedCategory` and `Abelian` on categories of étale sheaves which are
defeq to, but not syntactically equal to, the ones of the statements; it is imported privately,
so that these instances do not reach the importers of this module.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory'

namespace CohomologicalCorrespondence

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {K : _root_.DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The global operator, before global sections, of the graph correspondence `(𝟙, 𝟙)` with
coefficient `ψ` on the point is `R(𝟙)_!` of `ψ` read through `L(𝟙)^* ≅ 𝟭`. -/
lemma lowerShriekOperator_pointGraph
    (ψ : L((𝟙 (Spec (.of Ω)))^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (pointGraph ψ).lowerShriekOperator = (R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).map
      ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).inv.app K ≫ ψ : K ⟶ K) := by
  have : HasCompactification (𝟙 (Spec (.of Ω)) ≫ 𝟙 (Spec (.of Ω))) :=
    HasCompactification.of_eq (Category.id_comp _).symm
  have : QuasiCompact (𝟙 (Spec (.of Ω)) ≫ 𝟙 (Spec (.of Ω))) := by
    rw [Category.id_comp]
    infer_instance
  have h := lowerShriekPullback_app_comp_map_of_eq_id Λ (Category.comp_id (𝟙 (Spec (.of Ω))))
    rfl (K := K) ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).hom.app K)
    (by simp)
  rw [lowerShriekOperator]
  refine (lowerShriekOperatorMk_id (𝟙 _) (Category.comp_id _) _ ψ _
    (coeff_graphOfLeftDerived_comp (𝟙 _) (Category.comp_id _) ψ)).trans ?_
  rw [Functor.map_comp]
  congr 1
  have h' := h =≫ (R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).map
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).inv.app K)
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at h'
  simpa using h'

/-- The trace of the global operator, before global sections, of the graph correspondence
`(𝟙, 𝟙)` with coefficient `ψ` on the point is the trace of `ψ`, read through `L(𝟙)^* ≅ 𝟭`. -/
lemma trace_lowerShriekOperator_pointGraph [HasRightDual K]
    [HasRightDual ((R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).obj K)]
    (ψ : L((𝟙 (Spec (.of Ω)))^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    trace (pointGraph ψ).lowerShriekOperator =
      trace (X := K)
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).inv.app K ≫ ψ) := by
  rw [lowerShriekOperator_pointGraph]
  exact trace_eq_of_iso (X' := K)
    ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).app K) _ _
    ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).hom.naturality _)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
