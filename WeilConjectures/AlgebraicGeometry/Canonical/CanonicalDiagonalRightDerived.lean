/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalTowerLimit
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExactPullback
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitComplexes
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated

/-! # The canonical model of a diagonal right derived functor

Derived functors are computed by K-injectives.

## References

* Stacks Project, Tag 070G
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe a b v w r
open CategoryTheory
namespace AlgebraicGeometry.ProEtale

variable {C : Type a} {D : Type b} [Category.{v} C] [Category.{w} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{r} C] [HasDerivedCategory.{r} D]

omit [HasDerivedCategory C] in
private theorem canonicalDerives (F : C ⥤ D) [F.Additive] :
    (CochainComplex.KInjectives.localizerMorphism C).Derives
      (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) := by
  intro X Y f hf
  have : X.obj.IsKInjective := X.property
  have : Y.obj.IsKInjective := Y.property
  have : QuasiIso f.hom := hf
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff f.hom).mp
    (inferInstance : QuasiIso f.hom)
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f.hom) := by
    rw [← he]
    exact (F.mapHomotopyEquiv e).quasiIso_hom
  change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map f.hom))
  infer_instance

/-- The right-derived unit on cochain complexes is universal. -/
theorem isRightDerivedFunctor_rightDerivedFunctorUnitComplexes (F : C ⥤ D) [F.Additive]
    [Abelian.HasKInjectiveResolutions C] :
    F.rightDerivedFunctor.IsRightDerivedFunctor F.rightDerivedFunctorUnitComplexes
      (HomologicalComplex.quasiIso C (.up ℤ)) := by
  apply (canonicalDerives F).isRightDerivedFunctor_of_isIso
  intro I
  have : I.obj.IsKInjective := I.property
  change IsIso (F.rightDerivedFunctorUnitComplexes.app I.obj)
  infer_instance

/-- The right derived functor with its complete unit on complexes,
K-injective computation, shift structure and triangulation. -/
def canonicalDiagonalRightDerived (F : C ⥤ D) [F.Additive]
    [Abelian.HasKInjectiveResolutions C] : DiagonalRightDerived F where
  R := F.rightDerivedFunctor
  η := F.rightDerivedFunctorUnitComplexes
  universal := isRightDerivedFunctor_rightDerivedFunctorUnitComplexes F
  computation K hK := by
    let : K.IsKInjective := hK
    infer_instance
  triangulated := inferInstance

end AlgebraicGeometry.ProEtale
