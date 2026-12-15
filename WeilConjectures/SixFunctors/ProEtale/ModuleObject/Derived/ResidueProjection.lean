/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueDualizable
public import WeilConjectures.AlgebraicGeometry.QuotientChange.ScalarProjectionDualizable
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ResidueDualizable

/-! # Residue coefficient direct-image comparison -/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing.ResidueProjection

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Profinite QuotientChange PadicAlgCl Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E]
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

attribute [local instance] residueIntegralMonObj residueMonObj integralComm residueComm
  residueLaxBraidedF residueMonoidalF siteIntegralMonObj siteResidueMonObj
  siteResidueMapMonHom

/-- The normalized pullback comparison for reduction to the residue coefficient. -/
noncomputable def pullComparison :
    QuotientChange.D (Profinite.padicIntegersRingObjToResidueField ℓ E) Y ⋙
        QuotientChange.L
          (Profinite.continuousMapRingObj (integersResidueField ℓ E)) f ≅
      QuotientChange.L (Profinite.padicIntegersRingObj ℓ E) f ⋙
        QuotientChange.D (Profinite.padicIntegersRingObjToResidueField ℓ E) X := by
  let normalization :=
    @QuotientChange.internal_scalar_pullback_normalization.{u}
      (Profinite.padicIntegersRingObj ℓ E)
      (Profinite.continuousMapRingObj (integersResidueField ℓ E))
      (residueIntegralMonObj ℓ E) (integralComm ℓ E)
      (residueMonObj ℓ E) (residueComm ℓ E)
      (fun T ↦ QuotientChange.hasDerivedCategoryModules
        (Profinite.padicIntegersRingObj ℓ E) T)
      (fun T ↦ QuotientChange.hasDerivedCategoryModules
        (Profinite.continuousMapRingObj (integersResidueField ℓ E)) T)
      (Profinite.padicIntegersRingObjToResidueField ℓ E)
      (inferInstance : IsMonHom (Profinite.padicIntegersRingObjToResidueField ℓ E))
      X Y f
  exact Classical.choose (Classical.choose_spec (Classical.choose_spec normalization))

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E] in
/-- The residue pullback comparison is normalized by the scalar computation counit. -/
theorem pullComparison_normalized :
    QuotientChange.PullNormalized
      (Profinite.padicIntegersRingObjToResidueField ℓ E) f
      (pullComparison ℓ E f) := by
  unfold pullComparison
  let normalization :=
    @QuotientChange.internal_scalar_pullback_normalization.{u}
      (Profinite.padicIntegersRingObj ℓ E)
      (Profinite.continuousMapRingObj (integersResidueField ℓ E))
      (residueIntegralMonObj ℓ E) (integralComm ℓ E)
      (residueMonObj ℓ E) (residueComm ℓ E)
      (fun T ↦ QuotientChange.hasDerivedCategoryModules
        (Profinite.padicIntegersRingObj ℓ E) T)
      (fun T ↦ QuotientChange.hasDerivedCategoryModules
        (Profinite.continuousMapRingObj (integersResidueField ℓ E)) T)
      (Profinite.padicIntegersRingObjToResidueField ℓ E)
      (inferInstance : IsMonHom (Profinite.padicIntegersRingObjToResidueField ℓ E))
      X Y f
  let rem1 := Classical.choose_spec normalization
  let rem2 := Classical.choose_spec rem1
  let rem3 := Classical.choose_spec rem2
  let rem4 := Classical.choose_spec rem3
  exact (Classical.choose_spec rem4).right.right.left

/-- Reduction to the residue coefficient commutes with derived direct image. -/
noncomputable def ambientComparison :
    QuotientChange.F (Profinite.padicIntegersRingObj ℓ E) f ⋙
        QuotientChange.D (Profinite.padicIntegersRingObjToResidueField ℓ E) Y ≅
      QuotientChange.D (Profinite.padicIntegersRingObjToResidueField ℓ E) X ⋙
        QuotientChange.F
          (Profinite.continuousMapRingObj (integersResidueField ℓ E)) f := by
  let normalization :=
    @QuotientChange.internal_scalar_pullback_normalization.{u}
      (Profinite.padicIntegersRingObj ℓ E)
      (Profinite.continuousMapRingObj (integersResidueField ℓ E))
      (residueIntegralMonObj ℓ E) (integralComm ℓ E)
      (residueMonObj ℓ E) (residueComm ℓ E)
      (fun T ↦ QuotientChange.hasDerivedCategoryModules
        (Profinite.padicIntegersRingObj ℓ E) T)
      (fun T ↦ QuotientChange.hasDerivedCategoryModules
        (Profinite.continuousMapRingObj (integersResidueField ℓ E)) T)
      (Profinite.padicIntegersRingObjToResidueField ℓ E)
      (inferInstance : IsMonHom (Profinite.padicIntegersRingObjToResidueField ℓ E))
      X Y f
  let tX := Classical.choose normalization
  let rem1 := Classical.choose_spec normalization
  let tY := Classical.choose rem1
  let rem2 := Classical.choose_spec rem1
  let b := pullComparison ℓ E f
  let rem3 := Classical.choose_spec rem2
  let sX := Classical.choose rem3
  let rem4 := Classical.choose_spec rem3
  let sY := Classical.choose rem4
  have hnorm := Classical.choose_spec rem4
  have htX := hnorm.left
  have htY := hnorm.right.left
  have hb := hnorm.right.right.left
  refine NatIso.ofComponents (fun K => ?_) (fun {K L} q => ?_)
  · have hp : IsIso (QuotientChange.scalarProjection
        (Profinite.padicIntegersRingObjToResidueField ℓ E) f K) :=
      QuotientChange.isIso_scalarProjection_of_isDualizable _ _ _
        (isDualizable_residueReduction ℓ E Y)
    have hr := ((@QuotientChange.internal_scalar_mate_projection.{u}
      (Profinite.padicIntegersRingObj ℓ E)
      (Profinite.continuousMapRingObj (integersResidueField ℓ E))
      (residueIntegralMonObj ℓ E) (integralComm ℓ E)
      (residueMonObj ℓ E) (residueComm ℓ E)
      (fun T ↦ QuotientChange.hasDerivedCategoryModules
        (Profinite.padicIntegersRingObj ℓ E) T)
      (Profinite.padicIntegersRingObjToResidueField ℓ E)
      (inferInstance : IsMonHom (Profinite.padicIntegersRingObjToResidueField ℓ E))
      X Y f tX tY b
      htX htY hb).right.right.right.right.left K).mpr hp
    exact @asIso _ _ _ _ ((QuotientChange.rho _ f b).app K) hr
  · exact (QuotientChange.rho _ f b).naturality q

/-- The normalized scalar direct-image mate is an isomorphism. -/
theorem rho_isIso
    (K : DerivedCategory (QuotientChange.Modules
      (Profinite.padicIntegersRingObj ℓ E) X)) :
    IsIso ((QuotientChange.rho
      (Profinite.padicIntegersRingObjToResidueField ℓ E) f
      (pullComparison ℓ E f)).app K) := by
  change IsIso ((ambientComparison ℓ E f).hom.app K)
  infer_instance

end AlgebraicGeometry.ProEtale.CondensedRing.ResidueProjection
