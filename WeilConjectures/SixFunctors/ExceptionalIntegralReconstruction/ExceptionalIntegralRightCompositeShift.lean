/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.CategoryTheory.Shift.RestrictedAdjunctionShift
import WeilConjectures.SmoothPurity.Pur.PurReductionLimitShiftUnique

/-!
# The integral right operation commutes with its adjoint shift

For the transport `realizationTransport` (proper/open shift transported from the system operations,
canonical shift on the exceptional functor), the ambient comparison `rightComposite` of the
integral right operation commutes with shifts, where the integral right operation carries the
shift adjoint to that of the integral left operation.

## Main statements

* `restrictedUnit_commShift`: the unit of the normalized system adjunction, restricted along the
  reconstruction equivalence, commutes with shifts. Its image in pro-étale coordinates is the
  transpose (`SystemAdjunction.transpose`) of the origin comparison through the étale and site
  adjunctions, all of which commute with shifts.
* `rightComposite_commShift`: the comparison `rightComposite` commutes with shifts.

Both assume that the origin comparison commutes with the proper/open shift.

## References

* [Zheng, Construction 5.25 and Proposition 5.24]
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
open IntegralSystemRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

attribute [local instance] integralTriangulated coordinateShift coordinateInverseShift
  systemLeftShift systemRightShift

/-- The unit of the normalized system adjunction, restricted along the reconstruction
equivalence, commutes with shifts, provided the origin comparison commutes with shifts. -/
theorem restrictedUnit_commShift (rX : Reconstruction l E X) (s : Systems l E c)
    (o : Operations l E)
    (a : SystemAdjunction l E c { s with transport := realizationTransport l E c s o })
    (hκ : letI := siteDirectShift s.siteX
      letI := etaleSupportShift s.ordinary
      letI := siteInverseShift s.siteY
      letI := supportShift l E c s o
      NatTrans.CommShift (exceptionalSystemOriginComparison s.comparison) ℤ) :
    letI := rX.shifts.reduction_shift
    letI : (rX.equivalence.functor ⋙ (normalized l E X).ι).CommShift ℤ :=
      Functor.CommShift.ofIso rX.reduction.symm ℤ
    NatTrans.CommShift (restrictedUnit rX.equivalence a.adjunction) ℤ := by
  let := rX.shifts.reduction_shift
  let : (rX.equivalence.functor ⋙ (normalized l E X).ι).CommShift ℤ :=
    Functor.CommShift.ofIso rX.reduction.symm ℤ
  let := siteInverseShift s.siteX
  let := siteDirectShift s.siteX
  let := siteInverseShift s.siteY
  let := siteDirectShift s.siteY
  let := etaleSupportShift s.ordinary
  let := etaleRightShift s.right
  let := supportShift l E c s o
  have := siteAdjunction_commShift s.siteX
  have := siteAdjunction_commShift s.siteY
  have := etaleAdjunction_commShift s.right
  have := hκ
  refine NatTrans.CommShift.of_transpose (rX.equivalence.functor ⋙ (normalized l E X).ι)
    (coordinates l E X) (coordinates l E Y) s.siteX.image.system.adjunction
    s.siteY.image.system.adjunction s.right.adjunction (exceptionalProSupport s.properOpen)
    (exceptionalSystemOriginComparison s.comparison) _ (fun K ↦ ?_) (fun K ↦ ?_)
  · exact s.transport.val.siteX.counit _
      (a.originX _ (rX.equivalence.functor.obj K).property)
  · have h := a.transpose (rX.equivalence.functor.obj K) _ (𝟙 _)
    rw [Adjunction.homEquiv_id] at h
    simp only [ObjectProperty.FullSubcategory.id_hom] at h
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

/-- The ambient comparison of the integral right operation commutes with shifts, for the shift
adjoint to that of the integral left operation, provided the origin comparison commutes with
shifts. -/
theorem rightComposite_commShift (rX : Reconstruction l E X) (rY : Reconstruction l E Y)
    (s : Systems l E c) (o : Operations l E)
    (a : SystemAdjunction l E c { s with transport := realizationTransport l E c s o })
    (hκ : letI := siteDirectShift s.siteX
      letI := etaleSupportShift s.ordinary
      letI := siteInverseShift s.siteY
      letI := supportShift l E c s o
      NatTrans.CommShift (exceptionalSystemOriginComparison s.comparison) ℤ) :
    letI := rX.shifts.reduction_shift
    letI := rY.shifts.limit_shift
    letI := Functor.CommShift.ofComp (leftComposite l E c rX rY _ a) ℤ
    letI := (integralAdjunction l E c rX rY _ a).rightAdjointCommShift ℤ
    letI := rY.shifts.reduction_shift
    letI := rX.shifts.limit_shift
    (rightComposite l E c rX rY _ a).hom.CommShift ℤ := by
  let := rX.shifts.reduction_shift
  let := rX.shifts.limit_shift
  let := rY.shifts.reduction_shift
  let := rY.shifts.limit_shift
  have := rX.shifts.adjunction_commShift
  have := rY.shifts.adjunction_commShift
  exact rightComparison_commShift (calculus l E X).adjunction (calculus l E Y).adjunction
    rX.equivalence rY.equivalence rX.reduction rX.limit rY.reduction rY.limit a.adjunction
    rX.unit rY.counit (restrictedUnit_commShift l E c rX s o a hκ)

end WeilConjectures.ExceptionalIntegralReconstruction
