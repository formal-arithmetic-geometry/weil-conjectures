/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.Algebra.Homology.CoefficientSystemDerivedImage.CoefficientSystemImageData
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Shifts on a derived image

For a derived image `T` of an exact functor `F`, the inverse image `T.inverse` agrees with the
localization `F.mapDerivedCategory` of `F`, and inherits its shift (`inverseShift`). The direct
image `T.direct` carries the right adjoint shift (`directShift`), so that the adjunction
`T.adjunction` commutes with shifts. Both functors are triangulated.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace SheafOfModules.CoefficientDerivedImage

universe d a b av bv

variable {A : Type a} {B : Type b} [Category.{av} A] [Category.{bv} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{d} A] [HasDerivedCategory.{d} B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] {adj : F ⊣ G}
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The inverse image of a derived image is the localization of the exact functor `F`. -/
def inverseIso (T : CoefficientDerivedImage F G adj) : T.inverse ≅ F.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
    (DerivedCategory.Q ⋙ T.inverse) (DerivedCategory.Q ⋙ F.mapDerivedCategory)
    T.inverse F.mapDerivedCategory (T.inverseFactors ≪≫ F.mapDerivedCategoryFactors.symm)

/-- The shift on the inverse image, transported from `F.mapDerivedCategory`. -/
@[instance_reducible]
def inverseShift (T : CoefficientDerivedImage F G adj) : T.inverse.CommShift ℤ :=
  Functor.CommShift.ofIso T.inverseIso.symm ℤ

/-- The right adjoint shift on the direct image. -/
@[instance_reducible]
def directShift (T : CoefficientDerivedImage F G adj) : T.direct.CommShift ℤ :=
  letI := T.inverseShift
  T.adjunction.rightAdjointCommShift ℤ

theorem inverseIso_commShift (T : CoefficientDerivedImage F G adj) :
    letI := T.inverseShift
    NatTrans.CommShift T.inverseIso.hom ℤ := by
  let := T.inverseShift
  have : NatTrans.CommShift T.inverseIso.symm.hom ℤ :=
    Functor.CommShift.ofIso_compatibility T.inverseIso.symm ℤ
  exact NatTrans.CommShift.of_iso_inv T.inverseIso.symm ℤ

theorem adjunction_commShift (T : CoefficientDerivedImage F G adj) :
    letI := T.inverseShift
    letI := T.directShift
    T.adjunction.CommShift ℤ := by
  let := T.inverseShift
  exact T.adjunction.commShift_of_leftAdjoint ℤ

theorem inverse_additive (T : CoefficientDerivedImage F G adj) : T.inverse.Additive :=
  Functor.additive_of_iso T.inverseIso.symm

theorem inverse_isTriangulated (T : CoefficientDerivedImage F G adj) :
    letI := T.inverseShift
    T.inverse.IsTriangulated := by
  let := T.inverseShift
  have := T.inverseIso_commShift
  exact Functor.isTriangulated_of_iso T.inverseIso.symm

theorem direct_isTriangulated (T : CoefficientDerivedImage F G adj) :
    letI := T.inverseShift
    letI := T.directShift
    T.direct.IsTriangulated := by
  let := T.inverseShift
  let := T.directShift
  have := T.inverse_isTriangulated
  have := T.adjunction_commShift
  have := T.inverse_additive
  exact T.adjunction.isTriangulated_rightAdjoint

/-- The factorization of the inverse image through the localization functors is the
comparison with `F.mapDerivedCategory` followed by its factorization. -/
lemma inverseFactors_hom_eq (T : CoefficientDerivedImage F G adj) :
    T.inverseFactors.hom = Functor.whiskerLeft DerivedCategory.Q T.inverseIso.hom ≫
      F.mapDerivedCategoryFactors.hom := by
  ext K
  simp [inverseIso, Localization.liftNatIso, Localization.liftNatTrans_app,
    Localization.Lifting.iso]

/-- The factorization of the inverse image through the localization functors commutes with
shifts. -/
lemma inverseFactors_commShift (T : CoefficientDerivedImage F G adj) :
    letI := T.inverseShift
    NatTrans.CommShift T.inverseFactors.hom ℤ := by
  let := T.inverseShift
  have := T.inverseIso_commShift
  have h : NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q T.inverseIso.hom ≫
      F.mapDerivedCategoryFactors.hom) ℤ := inferInstance
  rw [← inverseFactors_hom_eq] at h
  exact h


end SheafOfModules.CoefficientDerivedImage
