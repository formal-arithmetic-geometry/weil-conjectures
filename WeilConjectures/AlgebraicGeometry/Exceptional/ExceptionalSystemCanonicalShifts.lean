/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemInterfaces
public import WeilConjectures.Algebra.Homology.CoefficientSystemDerivedImage.CoefficientDerivedImageShift

/-!
# Canonical shifts on the exceptional system operations

Every exact inverse image carries the shift of its localization, every derived direct image the
right adjoint shift, and the open extensions the left adjoint shift. This fixes:

* `etaleSupportShift`: the shift on the étale compact support `S.functor = Rg_* j_!`;
* `etaleRightShift`: the right adjoint shift on its right adjoint `G.right`;
* `exceptionalSystemRightShift`: the shift on the transported exceptional functor
  `exceptionalSystemRight G CX CY`, composed from the site and étale shifts;
* `exceptionalProSupportShift`: the shift on the pro-étale compact support.

## Main statements

* `exceptionalSystemRightShift_isTriangulated`: the transported exceptional functor is
  triangulated for its canonical shift.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor SheafOfModules
namespace AlgebraicGeometry

variable {O : Type (u + 1)} [CommRing O] {ell : O}
  {X Y : Scheme.{u}} {f : X ⟶ Y} {c : Compactification f}
  {S : StrictEtaleCompactSupport O ell c}

section Site

variable {T : Scheme.{u}} {PT : StrictEtaleEvaluation T O ell}
  (C : ExceptionalSystemSiteComparison O ell T PT)

/-- The localized shift on the site inverse image. -/
@[instance_reducible]
def siteInverseShift : C.image.system.inverse.CommShift ℤ :=
  let : PreservesFiniteLimits C.ordinary.inverse := C.ordinary.systemExact.1
  let : PreservesFiniteColimits C.ordinary.inverse := C.ordinary.systemExact.2
  C.image.system.inverseShift

/-- The right adjoint shift on the site direct image. -/
@[instance_reducible]
def siteDirectShift : C.image.system.direct.CommShift ℤ :=
  letI := siteInverseShift C
  C.image.system.adjunction.rightAdjointCommShift ℤ

theorem siteAdjunction_commShift :
    letI := siteInverseShift C
    letI := siteDirectShift C
    C.image.system.adjunction.CommShift ℤ := by
  letI := siteInverseShift C
  exact C.image.system.adjunction.commShift_of_leftAdjoint ℤ

theorem siteInverse_isTriangulated :
    letI := siteInverseShift C
    C.image.system.inverse.IsTriangulated := by
  let : PreservesFiniteLimits C.ordinary.inverse := C.ordinary.systemExact.1
  let : PreservesFiniteColimits C.ordinary.inverse := C.ordinary.systemExact.2
  exact C.image.system.inverse_isTriangulated

theorem siteInverse_additive : C.image.system.inverse.Additive := by
  let : PreservesFiniteLimits C.ordinary.inverse := C.ordinary.systemExact.1
  let : PreservesFiniteColimits C.ordinary.inverse := C.ordinary.systemExact.2
  exact C.image.system.inverse_additive

theorem siteDirect_isTriangulated :
    letI := siteDirectShift C
    C.image.system.direct.IsTriangulated := by
  letI := siteInverseShift C
  letI := siteDirectShift C
  have := siteInverse_isTriangulated C
  have := siteAdjunction_commShift C
  have := siteInverse_additive C
  exact C.image.system.adjunction.isTriangulated_rightAdjoint

end Site

section Etale

variable (S)

/-- The left adjoint shift on the étale open extension. -/
@[instance_reducible]
def etaleOpenShift : S.derivedOpen.CommShift ℤ :=
  let : PreservesFiniteLimits S.openImage.inverse := S.openImage.systemExact.1
  let : PreservesFiniteColimits S.openImage.inverse := S.openImage.systemExact.2
  letI := S.openDerived.system.inverseShift
  S.derivedOpenAdjunction.leftAdjointCommShift ℤ

/-- The right adjoint shift on the étale proper direct image. -/
@[instance_reducible]
def etaleProperShift : S.properDerived.system.direct.CommShift ℤ :=
  let : PreservesFiniteLimits S.properImage.inverse := S.properImage.systemExact.1
  let : PreservesFiniteColimits S.properImage.inverse := S.properImage.systemExact.2
  S.properDerived.system.directShift

/-- The shift on the étale compact support `Rg_* j_!`. -/
@[instance_reducible]
def etaleSupportShift : S.functor.CommShift ℤ :=
  letI := etaleOpenShift S
  letI := etaleProperShift S
  inferInstanceAs ((S.derivedOpen ⋙ S.properDerived.system.direct).CommShift ℤ)

theorem etaleSupport_isTriangulated :
    letI := etaleSupportShift S
    S.functor.IsTriangulated := by
  let : PreservesFiniteLimits S.openImage.inverse := S.openImage.systemExact.1
  let : PreservesFiniteColimits S.openImage.inverse := S.openImage.systemExact.2
  let : PreservesFiniteLimits S.properImage.inverse := S.properImage.systemExact.1
  let : PreservesFiniteColimits S.properImage.inverse := S.properImage.systemExact.2
  letI := S.openDerived.system.inverseShift
  letI := etaleOpenShift S
  letI := etaleProperShift S
  have := S.openDerived.system.inverse_isTriangulated
  have : S.derivedOpenAdjunction.CommShift ℤ :=
    S.derivedOpenAdjunction.commShift_of_rightAdjoint ℤ
  have : S.derivedOpen.IsTriangulated := S.derivedOpenAdjunction.isTriangulated_leftAdjoint
  have := S.properDerived.system.direct_isTriangulated
  exact inferInstanceAs (S.derivedOpen ⋙ S.properDerived.system.direct).IsTriangulated

variable {S} (G : StrictEtaleExceptionalAdjoint O ell c S)

/-- The right adjoint shift on the étale exceptional inverse image. -/
@[instance_reducible]
def etaleRightShift : G.right.CommShift ℤ :=
  letI := etaleSupportShift S
  G.adjunction.rightAdjointCommShift ℤ

theorem etaleAdjunction_commShift :
    letI := etaleSupportShift S
    letI := etaleRightShift G
    G.adjunction.CommShift ℤ := by
  letI := etaleSupportShift S
  exact G.adjunction.commShift_of_leftAdjoint ℤ

theorem etaleRight_isTriangulated :
    letI := etaleRightShift G
    G.right.IsTriangulated := by
  letI := etaleSupportShift S
  letI := etaleRightShift G
  have := etaleSupport_isTriangulated S
  have := etaleAdjunction_commShift G
  have : S.functor.Additive := G.adjunction.left_adjoint_additive
  exact G.adjunction.isTriangulated_rightAdjoint

variable (CX : ExceptionalSystemSiteComparison O ell X S.PX)
  (CY : ExceptionalSystemSiteComparison O ell Y S.PY)

/-- The shift on the transported exceptional functor `CY.direct ⋙ G.right ⋙ CX.inverse`,
composed from the site and étale shifts. -/
@[instance_reducible]
def exceptionalSystemRightShift : (exceptionalSystemRight G CX CY).CommShift ℤ :=
  letI := siteDirectShift CY
  letI := etaleRightShift G
  letI := siteInverseShift CX
  inferInstanceAs
    ((CY.image.system.direct ⋙ G.right ⋙ CX.image.system.inverse).CommShift ℤ)

theorem exceptionalSystemRightShift_isTriangulated :
    letI := exceptionalSystemRightShift G CX CY
    (exceptionalSystemRight G CX CY).IsTriangulated := by
  letI := siteDirectShift CY
  letI := etaleRightShift G
  letI := siteInverseShift CX
  have := siteDirect_isTriangulated CY
  have := etaleRight_isTriangulated G
  have := siteInverse_isTriangulated CX
  exact inferInstanceAs
    (CY.image.system.direct ⋙ G.right ⋙ CX.image.system.inverse).IsTriangulated

end Etale

section Pro

variable {PX : ExceptionalProEvaluation X O ell} {PY : ExceptionalProEvaluation Y O ell}
  {PZ : ExceptionalProEvaluation c.Z O ell}
  (P : ExceptionalProCompactSupport O ell c PX PY PZ)

/-- The left adjoint shift on the pro-étale open extension. -/
@[instance_reducible]
def proOpenShift : P.val.derivedOpen.CommShift ℤ :=
  let : PreservesFiniteLimits P.val.openImage.inverse := P.val.openImage.systemExact.1
  let : PreservesFiniteColimits P.val.openImage.inverse := P.val.openImage.systemExact.2
  letI := P.val.openDerived.system.inverseShift
  P.val.derivedOpenAdjunction.leftAdjointCommShift ℤ

/-- The right adjoint shift on the pro-étale proper direct image. -/
@[instance_reducible]
def proProperShift : P.val.properDerived.system.direct.CommShift ℤ :=
  let : PreservesFiniteLimits P.val.properImage.inverse := P.val.properImage.systemExact.1
  let : PreservesFiniteColimits P.val.properImage.inverse := P.val.properImage.systemExact.2
  P.val.properDerived.system.directShift

/-- The canonical shift on the pro-étale compact support. -/
@[instance_reducible]
def exceptionalProSupportShift : (exceptionalProSupport P).CommShift ℤ :=
  letI := proOpenShift P
  letI := proProperShift P
  inferInstanceAs ((P.val.derivedOpen ⋙ P.val.properDerived.system.direct).CommShift ℤ)

end Pro

end AlgebraicGeometry
