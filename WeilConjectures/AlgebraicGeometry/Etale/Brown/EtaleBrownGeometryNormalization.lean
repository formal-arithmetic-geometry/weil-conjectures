/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Brown.EtaleBrownGeometricComparisons
import all WeilConjectures.AlgebraicGeometry.Etale.Brown.EtaleBrownEvaluationMate
import all WeilConjectures.AlgebraicGeometry.Etale.Brown.EtaleBrownSupportTransition

/-! # Compact support preserves normalized systems

For a compact-support presentation `S` with its geometric comparisons
(`StrictEtaleBrownGeometry`), the open extension and the proper direct image commute with
the derived transitions of strict systems, up to the projection isomorphisms. Hence
`Rg_* j_!` sends normalized systems to normalized systems
(`StrictEtaleBrownGeometry.isNormalizedCoefficientSystem_functor_obj`).

## References
* Zheng, Six Operations and Lefschetz--Verdier, Construction 5.15 and Lemma 5.16, pp. 34--35
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open scoped CategoryTheory.TwoSquare
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits SheafOfModules
namespace AlgebraicGeometry
attribute [instance 5000] strictEtaleSystemDerived strictEtaleLevelDerived
variable {O : Type (u + 1)} [CommRing O] {t : O}
  {X Y : Scheme.{u}} {f : X ⟶ Y} {c : Compactification f}
  {S : StrictEtaleCompactSupport O t c}

namespace StrictEtaleBrownGeometry

variable (G : StrictEtaleBrownGeometry O t c S)

private theorem mateEquiv_properProjection_inv {m n : ℕ} (h : n ≤ m) :
    (mateEquiv (S.PZ.scalar h).derivedAdj (S.PY.scalar h).derivedAdj
      (.mk _ _ _ _ (G.properProjection h).inv)) =
    (S.properDerived.restrictedDirect h).hom := by
  rw [G.properMate]
  rw [iterated_mateEquiv_conjugateEquiv
    (S.properDerived.level m).adjunction (S.properDerived.level n).adjunction
    (S.PY.scalar h).derivedAdj (S.PZ.scalar h).derivedAdj]
  exact congrArg Iso.hom (scalar_conjugate
    (S.PY.scalar h).derivedAdj (S.PZ.scalar h).derivedAdj
    (S.properDerived.level m).adjunction (S.properDerived.level n).adjunction
    (S.properDerived.derivedTensor h) (S.properDerived.restrictedDirect h)
    (S.properDerived.restrictedDirect_mate h))

/-- The proper direct image respects the derived transitions, up to the proper
projection isomorphism. -/
theorem proper_tensor_transition {m n : ℕ} (h : n ≤ m)
    (H : DerivedCategory (strictEtaleCoefficientSystem c.Z O t)) :
    (S.properDerived.level n).direct.map
        (((S.PZ.scalar h).derivedAdj.homEquiv _ _).symm ((S.PZ.transition h).app H)) ≫
      (S.properDerived.directEvaluation n).inv.app H =
    (G.properProjection h).hom.app ((S.PZ.evaluation m).obj H) ≫
      (S.PY.scalar h).derived.map ((S.properDerived.directEvaluation m).inv.app H) ≫
      (((S.PY.scalar h).derivedAdj.homEquiv _ _).symm
        ((S.PY.transition h).app (S.properDerived.system.direct.obj H))) := by
  exact tensor_transition (S.PZ.scalar h).derivedAdj (S.PY.scalar h).derivedAdj
    (G.properProjection h) (S.properDerived.restrictedDirect h)
    (mateEquiv_properProjection_inv G h)
    ((S.properDerived.directEvaluation m).app H)
    ((S.properDerived.directEvaluation n).app H)
    ((S.PZ.transition h).app H)
    ((S.PY.transition h).app (S.properDerived.system.direct.obj H))
    (S.properDerived.directTransition h H)

/-- The open extension respects the derived transitions, up to the open projection
isomorphism. -/
theorem open_tensor_transition {m n : ℕ} (h : n ≤ m)
    (K : DerivedCategory (strictEtaleCoefficientSystem X O t)) :
    (S.levelDerivedOpen n).map
        (((S.PX.scalar h).derivedAdj.homEquiv _ _).symm ((S.PX.transition h).app K)) ≫
      (S.openDerivedEvaluation n).inv.app K =
    (G.openProjection h).hom.app ((S.PX.evaluation m).obj K) ≫
      (S.PZ.scalar h).derived.map ((S.openDerivedEvaluation m).inv.app K) ≫
      (((S.PZ.scalar h).derivedAdj.homEquiv _ _).symm
        ((S.PZ.transition h).app (S.derivedOpen.obj K))) := by
  let tX := transposeTransition (S.PX.scalar h).derivedAdj (S.PX.transition h)
  let tZ := transposeTransition (S.PZ.scalar h).derivedAdj (S.PZ.transition h)
  have hm : (mateEquiv S.derivedOpenAdjunction (S.levelDerivedOpenAdjunction m)
      (.mk _ _ _ _ (S.openDerivedEvaluation m).inv)) =
      (S.openDerived.inverseEvaluation m).hom := by
    apply (mateEquiv S.derivedOpenAdjunction (S.levelDerivedOpenAdjunction m)).symm.injective
    rw [Equiv.symm_apply_apply]
    exact (open_evaluation_mate (S := S) m).symm
  have hn : (mateEquiv S.derivedOpenAdjunction (S.levelDerivedOpenAdjunction n)
      (.mk _ _ _ _ (S.openDerivedEvaluation n).inv)) =
      (S.openDerived.inverseEvaluation n).hom := by
    apply (mateEquiv S.derivedOpenAdjunction (S.levelDerivedOpenAdjunction n)).symm.injective
    rw [Equiv.symm_apply_apply]
    exact (open_evaluation_mate (S := S) n).symm
  exact left_tensor_transition_of_right S.derivedOpenAdjunction
    (S.levelDerivedOpenAdjunction m) (S.levelDerivedOpenAdjunction n)
    (S.openDerivedEvaluation m) (S.openDerivedEvaluation n) (G.openProjection h)
    (S.openDerived.inverseEvaluation m) (S.openDerived.inverseEvaluation n)
    (S.openDerived.derivedTensor h) hm hn (G.openMate h)
    tX tZ (fun H ↦ inverse_tensor_transition (S := S) h H) K

include G in
/-- The open extension `j_!` sends normalized systems to normalized systems. -/
theorem isNormalizedCoefficientSystem_derivedOpen_obj
    (K : DerivedCategory (strictEtaleCoefficientSystem X O t))
    (hK : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ S.PX K) :
    IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ S.PZ (S.derivedOpen.obj K) := by
  intro m n h
  have := hK h
  have e := G.open_tensor_transition h K
  have : IsIso ((G.openProjection h).hom.app ((S.PX.evaluation m).obj K) ≫
      (S.PZ.scalar h).derived.map ((S.openDerivedEvaluation m).inv.app K) ≫
      (((S.PZ.scalar h).derivedAdj.homEquiv _ _).symm
        ((S.PZ.transition h).app (S.derivedOpen.obj K)))) := by
    rw [← e]
    infer_instance
  rwa [isIso_comp_left_iff, isIso_comp_left_iff] at this

include G in
/-- The proper direct image `Rg_*` sends normalized systems to normalized systems. -/
theorem isNormalizedCoefficientSystem_properDirect_obj
    (H : DerivedCategory (strictEtaleCoefficientSystem c.Z O t))
    (hH : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ S.PZ H) :
    IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ S.PY
      (S.properDerived.system.direct.obj H) := by
  intro m n h
  have := hH h
  have e := G.proper_tensor_transition h H
  have : IsIso ((G.properProjection h).hom.app ((S.PZ.evaluation m).obj H) ≫
      (S.PY.scalar h).derived.map ((S.properDerived.directEvaluation m).inv.app H) ≫
      (((S.PY.scalar h).derivedAdj.homEquiv _ _).symm
        ((S.PY.transition h).app (S.properDerived.system.direct.obj H)))) := by
    rw [← e]
    infer_instance
  rwa [isIso_comp_left_iff, isIso_comp_left_iff] at this

include G in
/-- Compact support `Rg_* j_!` sends normalized systems to normalized systems. -/
theorem isNormalizedCoefficientSystem_functor_obj
    (K : DerivedCategory (strictEtaleCoefficientSystem X O t))
    (hK : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ S.PX K) :
    IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ S.PY (S.functor.obj K) :=
  G.isNormalizedCoefficientSystem_properDirect_obj _
    (G.isNormalizedCoefficientSystem_derivedOpen_obj K hK)

end StrictEtaleBrownGeometry

end AlgebraicGeometry
