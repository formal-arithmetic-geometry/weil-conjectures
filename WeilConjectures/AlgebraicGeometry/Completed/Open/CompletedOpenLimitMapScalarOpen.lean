/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Strict.Tower.StrictTowerRealizationComparisons
public import WeilConjectures.CategoryTheory.Derived.ConstantDerivedSquareMate

/-! # The constant-diagram limit comparison commutes with scalar restriction and open extension

The constant-diagram/Rlim limit comparisons `cbcRealizationLimitMap` of exact functors paste
along commutative squares of exact functors (`cbcRealizationLimitMap_square`), proved via the
mates correspondence from an abstract statement about derived constant squares. As an instance,
the limit comparison of completed open extension followed by that of scalar restriction agrees
with the scalar/open comparisons followed by the limit comparisons of scalar restriction and of
constant open extension (`cbcRealizationLimitMap_scalarOpen`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
attribute [-instance] WeilConjectures.SemilinearSections.moduleAbelian
  WeilConjectures.SemilinearSections.hasDerived CategoryTheory.flatConstantModulesAbelian

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor



namespace AlgebraicGeometry.Scheme

universe t

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.StrictTower

attribute [local instance 2000] reductionModulesHasDerivedCategory reductionTowerHasDerivedCategory

/-- The constant-diagram limit comparisons `cbcRealizationLimitMap` paste along a commutative
square `e : F ⋙ G ≅ H ⋙ K` of exact functors of coefficient module categories. -/
theorem cbcRealizationLimitMap_square {T₁ T₂ T₃ T₄ : Scheme.{t}}
    {R₁ : Sheaf (ProEt.topology T₁) CommRingCat.{t + 1}}
    {R₂ : Sheaf (ProEt.topology T₂) CommRingCat.{t + 1}}
    {R₃ : Sheaf (ProEt.topology T₃) CommRingCat.{t + 1}}
    {R₄ : Sheaf (ProEt.topology T₄) CommRingCat.{t + 1}}
    (F : reductionModules T₁ R₁ ⥤ reductionModules T₂ R₂)
    (G : reductionModules T₂ R₂ ⥤ reductionModules T₄ R₄)
    (H : reductionModules T₁ R₁ ⥤ reductionModules T₃ R₃)
    (K : reductionModules T₃ R₃ ⥤ reductionModules T₄ R₄)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [hG : G.Additive] [hGl : PreservesFiniteLimits G] [hGc : PreservesFiniteColimits G]
    [hH : H.Additive] [hHl : PreservesFiniteLimits H] [hHc : PreservesFiniteColimits H]
    [hK : K.Additive] [hKl : PreservesFiniteLimits K] [hKc : PreservesFiniteColimits K]
    (e : F ⋙ G ≅ H ⋙ K) (P : DerivedCategory (ℕᵒᵖ ⥤ reductionModules T₁ R₁)) :
    G.mapDerivedCategory.map ((cbcRealizationLimitMap F).app P) ≫
        (cbcRealizationLimitMap G).app
          (((Functor.whiskeringRight ℕᵒᵖ _ _).obj F).mapDerivedCategory.obj P) ≫
        (completedRlim T₄ R₄).map ((Functor.mapDerivedCategoryCompIso _ _ ≪≫
          Functor.mapDerivedCategoryNatIso
            (Functor.whiskeringRightObjCompIso _ _ ≪≫
              (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso e ≪≫
              (Functor.whiskeringRightObjCompIso _ _).symm) ≪≫
          (Functor.mapDerivedCategoryCompIso _ _).symm).hom.app P) =
      (Functor.mapDerivedCategoryCompIso F G ≪≫ Functor.mapDerivedCategoryNatIso e ≪≫
          (Functor.mapDerivedCategoryCompIso H K).symm).hom.app ((completedRlim T₁ R₁).obj P) ≫
        K.mapDerivedCategory.map ((cbcRealizationLimitMap H).app P) ≫
        (cbcRealizationLimitMap K).app
          (((Functor.whiskeringRight ℕᵒᵖ _ _).obj H).mapDerivedCategory.obj P) :=
  mateEquiv_constDerivedSquare_comm (cbcRealizationLimitAdj T₁ R₁) (cbcRealizationLimitAdj T₂ R₂)
    (cbcRealizationLimitAdj T₃ R₃) (cbcRealizationLimitAdj T₄ R₄) F G H K e P

variable {A : Type (t + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- The constant-diagram limit comparison of completed open extension, followed by the scalar
restriction limit comparison, agrees with the scalar/open comparisons followed by the limit
comparisons of scalar restriction and of constant open extension. -/
theorem cbcRealizationLimitMap_scalarOpen {U T : Scheme.{t}} (j : U ⟶ T) [IsOpenImmersion j]
    [QuasiCompact j] (P : DerivedCategory (ℕᵒᵖ ⥤ U.pbcModules (U.pbcAdicCompletion d))) :
    (cbcRealizationRes d T).mapDerivedCategory.map
        ((cbcRealizationLimitMap (cbcOpenShriek d j inferInstance)).app P) ≫
      (cbcRealizationResLimit d T).hom.app ((cbcRealizationJ d j).obj P) ≫
      (completedRlim T (exchangeConstantRing T A)).map
        ((cbcRealizationTowerScalarOpen d j).hom.app P) =
    (cbcRealizationDerivedScalarOpen d j).hom.app ((completedRlim U (d.completedRing U)).obj P) ≫
      (ProEtale.StrictTower.moduleJ A j).mapDerivedCategory.map
        ((cbcRealizationResLimit d U).hom.app P) ≫
      (cbcRealizationOpenLimit d j).hom.app ((exchangeTowerRes d U).obj P) :=
  cbcRealizationLimitMap_square (cbcOpenShriek d j inferInstance) (cbcRealizationRes d T)
    (cbcRealizationRes d U) (ProEtale.StrictTower.moduleJ A j)
    (hG := (inferInstance : (cbcRealizationRes d T).Additive))
    (hGl := (inferInstance : PreservesFiniteLimits (cbcRealizationRes d T)))
    (hGc := (inferInstance : PreservesFiniteColimits (cbcRealizationRes d T)))
    (hH := (inferInstance : (cbcRealizationRes d U).Additive))
    (hHl := (inferInstance : PreservesFiniteLimits (cbcRealizationRes d U)))
    (hHc := (inferInstance : PreservesFiniteColimits (cbcRealizationRes d U)))
    (hK := (inferInstance : (ProEtale.StrictTower.moduleJ A j).Additive))
    (hKl := (inferInstance : PreservesFiniteLimits (ProEtale.StrictTower.moduleJ A j)))
    (hKc := (inferInstance : PreservesFiniteColimits (ProEtale.StrictTower.moduleJ A j)))
    (cbcRealizationScalarOpen d j) P

end AlgebraicGeometry.Scheme
