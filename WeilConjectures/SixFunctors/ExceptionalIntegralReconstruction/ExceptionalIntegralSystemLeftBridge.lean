/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseImageBridge
public import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemCanonicalShifts
public import WeilConjectures.Mathlib.CategoryTheory.Equivalence
public import WeilConjectures.Mathlib.CategoryTheory.Shift.Adjunction
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The proper/open system word as the system operations

For a compactification `c` of `f : X ⟶ Y`, systems `s` and any choice of system operations `o`,
the system word `s.left = coordinates ⋙ (j_! then Rg_*) on pro-étale systems ⋙ coordinates⁻¹`
is identified with `Operations.shriek o c.i ⋙ Operations.push o c.g` (`systemLeftBridge`).

## Main definitions

* `derivedInverseBridge`: the derived inverse image of an ordinary pro-étale image agrees with
  sequence pullback in quotient coordinates, localizing `ordinaryInverseBridge`.
* `openBridge`, `properBridge`: open extension and proper direct image agree with the system
  operations, by uniqueness of adjoints.
* `systemLeftBridge`: the system word is the composite of the system operations.
* `realizationTransport`: the transport record of `s` with the proper/open shift transported
  from the shifts of the system operations (`supportShift`) and the canonical shift on the
  exceptional functor (`exceptionalSystemRightShift`).

## Main statements

* `systemLeftBridge_commShift`: for `realizationTransport`, `systemLeftBridge` commutes with shifts.

## Implementation details

The proper/open shift is transported along `supportComparison`, the conjugate of
`systemLeftBridge` by the coordinate equivalences; conjugating back recovers
`systemLeftBridge` (`Equivalence.conjugateBack_conjugateComparison`), and the units and
counits of the coordinate equivalences commute with shifts.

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The derived ordinary-image inverse image agrees with sequence pullback in coordinates. -/
def derivedInverseBridge {T S : Scheme.{u}} (g : T ⟶ S)
    {P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g}
    {PS : ExceptionalProEvaluation S (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    {PT : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    (PD : SheafOfModules.CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
      (J := ProEt.topology S) (K := ProEt.topology T) _ _ _ _ _ P PS PT) :
    (coordinates l E S).functor ⋙ PD.system.inverse ≅
      pull l E g ⋙ (coordinates l E T).functor := by
  let cS := (integralExceptionalCoordinates l E S).asEquivalence.functor
  let cT := (integralExceptionalCoordinates l E T).asEquivalence.functor
  have : cS.Additive := inferInstanceAs (integralExceptionalCoordinates l E S).Additive
  have : cT.Additive := inferInstanceAs (integralExceptionalCoordinates l E T).Additive
  let e : DerivedCategory.Q ⋙ (coordinates l E S).functor ⋙ PD.system.inverse ≅
      DerivedCategory.Q ⋙ pull l E g ⋙ (coordinates l E T).functor :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight cS.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ PD.system.inverseFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (ordinaryInverseBridge l E g P) (.up ℤ) ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).symm) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ cT.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
    _ _ _ _ e

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- The pro-étale open extension, in coordinates, is the system open extension. -/
def openBridge (s : Systems l E c) (o : Operations l E) :
    (coordinates l E X).functor ⋙ s.properOpen.val.derivedOpen ⋙
        (coordinates l E c.Z).inverse ≅ Operations.shriek l E o c.i :=
  let adj := ((coordinates l E X).toAdjunction.comp
    s.properOpen.val.derivedOpenAdjunction).comp (coordinates l E c.Z).symm.toAdjunction
  let e : (coordinates l E c.Z).functor ⋙ s.properOpen.val.openDerived.system.inverse ⋙
      (coordinates l E X).inverse ≅ pull l E c.i :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedInverseBridge l E c.i s.properOpen.val.openDerived) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (coordinates l E X).unitIso.symm ≪≫ Functor.rightUnitor _
  (Functor.associator _ _ _).symm ≪≫ (adj.ofNatIsoRight e).leftAdjointUniq (o.extension c.i).adj

/-- The pro-étale proper direct image, in coordinates, is the system direct image. -/
def properBridge (s : Systems l E c) (o : Operations l E) :
    (coordinates l E c.Z).functor ⋙ s.properOpen.val.properDerived.system.direct ⋙
        (coordinates l E Y).inverse ≅ Operations.push l E o c.g :=
  let adj := ((coordinates l E Y).toAdjunction.comp
    s.properOpen.val.properDerived.system.adjunction).comp
      (coordinates l E c.Z).symm.toAdjunction
  let e : ((coordinates l E Y).functor ⋙ s.properOpen.val.properDerived.system.inverse) ⋙
      (coordinates l E c.Z).inverse ≅ pull l E c.g :=
    Functor.isoWhiskerRight (derivedInverseBridge l E c.g s.properOpen.val.properDerived) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (coordinates l E c.Z).unitIso.symm ≪≫ Functor.rightUnitor _
  (adj.ofNatIsoLeft e).rightAdjointUniq (o.direct c.g).adj

/-- The system proper/open word is the composite of the system operations. -/
def systemLeftBridge (s : Systems l E c) (o : Operations l E) :
    s.left l E c ≅ Operations.shriek l E o c.i ⋙ Operations.push l E o c.g :=
  let p := s.properOpen.val.properDerived.system.direct ⋙ (coordinates l E Y).inverse
  let e : ((coordinates l E X).functor ⋙ s.properOpen.val.derivedOpen ⋙
        (coordinates l E c.Z).inverse) ⋙
      ((coordinates l E c.Z).functor ⋙ s.properOpen.val.properDerived.system.direct ⋙
        (coordinates l E Y).inverse) ≅ s.left l E c :=
    Functor.isoWhiskerLeft ((coordinates l E X).functor ⋙ s.properOpen.val.derivedOpen)
      (Functor.isoWhiskerRight (coordinates l E c.Z).counitIso p ≪≫ Functor.leftUnitor p)
  e.symm ≪≫ Functor.isoWhiskerRight (openBridge l E c s o) _ ≪≫
    Functor.isoWhiskerLeft _ (properBridge l E c s o)

section Shifts

attribute [local instance] coordinateShift coordinateInverseShift

/-- The unit of the coordinate equivalence commutes with shifts. -/
instance coordinates_unit_commShift (T : Scheme.{u}) :
    NatTrans.CommShift (coordinates l E T).unitIso.hom ℤ := by
  let : (integralExceptionalCoordinates l E T).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E T).Additive
  exact Equivalence.mapDerivedCategory_unit_commShift
    (integralExceptionalCoordinates l E T).asEquivalence

/-- The counit of the coordinate equivalence commutes with shifts. -/
instance coordinates_counit_commShift (T : Scheme.{u}) :
    NatTrans.CommShift (coordinates l E T).counitIso.hom ℤ := by
  let : (integralExceptionalCoordinates l E T).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E T).Additive
  exact Equivalence.mapDerivedCategory_counit_commShift
    (integralExceptionalCoordinates l E T).asEquivalence

/-- The proper/open word on pro-étale systems, written through the system operations. -/
def supportComparison (s : Systems l E c) (o : Operations l E) :
    (coordinates l E X).inverse ⋙ (Operations.shriek l E o c.i ⋙ Operations.push l E o c.g) ⋙
        (coordinates l E Y).functor ≅ exceptionalProSupport s.properOpen :=
  Equivalence.conjugateComparison (coordinates l E X) (coordinates l E Y)
    (systemLeftBridge l E c s o)

/-- The shift on the proper/open word transported from the system operations. -/
@[instance_reducible]
def supportShift (s : Systems l E c) (o : Operations l E) :
    (exceptionalProSupport s.properOpen).CommShift ℤ :=
  letI := systemOpenShift l E o c.i
  letI := systemPushShift l E o c.g
  Functor.CommShift.ofIso (supportComparison l E c s o) ℤ

/-- The transported shift makes the proper/open word triangulated. -/
theorem supportShift_isTriangulated (s : Systems l E c) (o : Operations l E) :
    letI := supportShift l E c s o
    (exceptionalProSupport s.properOpen).IsTriangulated := by
  let := systemOpenShift l E o c.i
  let := systemPushShift l E o c.g
  let := supportShift l E c s o
  have : NatTrans.CommShift (supportComparison l E c s o).hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ ℤ
  have : (Operations.shriek l E o c.i).IsTriangulated := by
    dsimp only [Operations.shriek, Open.derived, systemOpenShift]
    infer_instance
  have : (Operations.push l E o c.g).IsTriangulated := by
    let := systemPullShift l E c.g
    have : (pull l E c.g).IsTriangulated := by
      dsimp only [pull, pullbackTensorSequenceDerived, systemPullShift]
      infer_instance
    have : (o.direct c.g).adj.CommShift ℤ := (o.direct c.g).adj.commShift_of_leftAdjoint ℤ
    exact (o.direct c.g).adj.isTriangulated_rightAdjoint
  let : (integralExceptionalCoordinates l E X).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E X).Additive
  let : (integralExceptionalCoordinates l E Y).asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalCoordinates l E Y).Additive
  have : (coordinates l E Y).functor.IsTriangulated :=
    inferInstanceAs
      (integralExceptionalCoordinates l E Y).asEquivalence.functor.mapDerivedCategory.IsTriangulated
  have : (coordinates l E X).inverse.IsTriangulated :=
    inferInstanceAs
      (integralExceptionalCoordinates l E X).asEquivalence.inverse.mapDerivedCategory.IsTriangulated
  exact Functor.isTriangulated_of_iso (supportComparison l E c s o)

/-- The transport record of `s`, with the proper/open shift transported from the system
operations and the canonical shift `exceptionalSystemRightShift` on the exceptional functor,
composed from the site and étale shifts. -/
def realizationTransport (s : Systems l E c) (o : Operations l E) :
    ExceptionalSystemTransport s.right s.siteX s.siteY s.siteZ s.properOpen s.comparison :=
  ⟨{ s.transport.val with
      leftShift := supportShift l E c s o
      rightShift := exceptionalSystemRightShift s.right s.siteX s.siteY }, by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, _, _, h₉, h₁₀, h₁₁, h₁₂⟩ := s.transport.property
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, supportShift_isTriangulated l E c s o,
      exceptionalSystemRightShift_isTriangulated s.right s.siteX s.siteY, h₉, h₁₀, h₁₁, h₁₂⟩⟩

/-- `systemLeftBridge` commutes with shifts, for the proper/open shift of
`realizationTransport`. -/
theorem systemLeftBridge_commShift (s : Systems l E c) (o : Operations l E) :
    letI := systemLeftShift l E c { s with transport := realizationTransport l E c s o }
    letI := systemOpenShift l E o c.i
    letI := systemPushShift l E o c.g
    NatTrans.CommShift
      (systemLeftBridge l E c { s with transport := realizationTransport l E c s o } o).hom ℤ := by
  let := systemOpenShift l E o c.i
  let := systemPushShift l E o c.g
  let := supportShift l E c s o
  have : NatTrans.CommShift (supportComparison l E c s o).hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ ℤ
  have h : NatTrans.CommShift (Equivalence.conjugateBack (coordinates l E X)
      (coordinates l E Y) (supportComparison l E c s o)).hom ℤ := by
    simp only [Equivalence.conjugateBack, Iso.trans_hom, Iso.symm_hom,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  rw [supportComparison, Equivalence.conjugateBack_conjugateComparison] at h
  exact h

end Shifts

end WeilConjectures.ExceptionalIntegralReconstruction
