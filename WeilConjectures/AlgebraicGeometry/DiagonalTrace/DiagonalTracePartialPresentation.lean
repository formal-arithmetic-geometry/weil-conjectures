/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Presentation.DiagonalTowerTracePresentations

/-! # Partial normalized comparison data for the diagonal trace: the structure

The structure `PartialPresentation` lives in its own module: in
`DiagonalTraceComparisonPartial`, which imports `DiagonalTowerLimit` with `import all`, its
compilation type would unfold `MorphismProperty.Localization`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
attribute [local irreducible] HasDerivedCategory.standard
  CategoryTheory.Functor.mapDerivedCategory CategoryTheory.Functor.rightDerivedFunctor

universe u
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open SpTowerClasses
section PartialPresentation

-- The fixed-coefficient zero morphisms differ from those of the abelian structure used by
-- `DerivedCategory.Q`; unifying the two unfolds both abelian structures in the kernel.
attribute [-instance] CategoryTheory.ConstantScalarRestriction.ringPreadditive
  CategoryTheory.ConstantScalarRestriction.fixedPreadditive
  CategoryTheory.ConstantScalarRestriction.ringZeroMorphisms
  CategoryTheory.ConstantScalarRestriction.fixedZeroMorphisms

/-- The comparison data before the two derived-limit invertibility assertions.
-/
structure PartialPresentation (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
    [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
    {X S : Scheme.{u}} (f : X ⟶ S) [DiagonalTraceLocalizations l X]
    [DiagonalTraceLocalizations l S] where
  base : SpTowerShriek.Base l E
  chernS : Chern l E S
  chernX : Chern l E X
  normalizedS : chernS.Normalized l E
  normalizedX : chernX.Normalized l E
  finiteS : FiniteChernNormalization l E chernS
  finiteX : FiniteChernNormalization l E chernX
  twistS : Twisting l E chernS
  twistX : Twisting l E chernX
  model : Model l E base S X f chernS chernX twistS twistX
  restrictionS : Restriction l E S
  restrictionX : Restriction l E X
  coefficientsS : Coefficients l E S chernS restrictionS
  coefficientsX : Coefficients l E X chernX restrictionX
  LS : DiagonalRlim (DiagonalMod l S)
  LX : DiagonalRlim (DiagonalMod l X)
  Rf : DiagonalRightDerived
    (lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f)
  Rt : DiagonalRightDerived (diagonalTraceSystemPush l f)
  Rc : DiagonalRightDerived (diagonalTracePush l f)
  varyingOrdinary : model.geometry.push ⋙ restrictionS.F ≅
    restrictionX.F ⋙ diagonalTraceSystemPush l f
  varying_sections : ∀ (M : Systems X (Arings l E X)) (n : ℕ) (U : S.ProEtᵒᵖ)
      (x : (((model.geometry.push ⋙ restrictionS.F).obj M).obj (op n)).obj.obj U),
    HEq (((varyingOrdinary.hom.app M).app (op n)).hom.app U x) x
  varying : SpTowerShriek.push l E base model.geometry ⋙
      restrictionS.F.mapDerivedCategory ≅ restrictionX.F.mapDerivedCategory ⋙ Rt.R
  varying_normalization : ∀ (P : CochainComplex (Systems X (Arings l E X)) ℤ)
      (hP : P.IsKInjective),
    letI := hP
    letI : model.geometry.push.Additive := model.geometry.pushAdditive
    letI : restrictionS.F.Additive := restrictionS.additive
    letI : restrictionX.F.Additive := restrictionX.additive
    letI : (model.geometry.push ⋙ restrictionS.F).Additive := inferInstance
    letI : (restrictionX.F ⋙ diagonalTraceSystemPush l f).Additive := inferInstance
    varying.hom.app (DerivedCategory.Q.obj P) ≫
        Rt.R.map (restrictionX.F.mapDerivedCategoryFactors.hom.app P) =
      restrictionS.F.mapDerivedCategory.map
          ((model.geometry.push.rightDerivedFunctorObjQIso P).hom) ≫
        restrictionS.F.mapDerivedCategoryFactors.hom.app
          ((model.geometry.push.mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex varyingOrdinary.hom (.up ℤ)).app P) ≫
        Rt.η.app ((restrictionX.F.mapHomologicalComplex (.up ℤ)).obj P)
  completedOrdinary : diagonalTracePush l f ⋙ diagonalCompletedRestriction l S ≅
    diagonalCompletedRestriction l X ⋙
      lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f
  completed_sections : ∀ (M : DiagonalCompleted l X) (U : S.ProEtᵒᵖ)
      (x : ((diagonalTracePush l f ⋙ diagonalCompletedRestriction l S).obj M).obj.obj U),
    HEq ((completedOrdinary.hom.app M).hom.app U x) x
  completed : ExactSquare (diagonalTracePush l f)
    (lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f)
    (diagonalCompletedRestriction l X) (diagonalCompletedRestriction l S)
    Rc Rf completedOrdinary
  limits : LimitSquare l f LX LS Rf Rt

end PartialPresentation

end AlgebraicGeometry.ProEtale.DiagonalTrace
