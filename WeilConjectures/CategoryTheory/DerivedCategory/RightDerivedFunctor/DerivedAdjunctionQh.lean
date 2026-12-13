/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitRetraction

/-!
# The unit of a derived adjunction on complexes

For an adjunction `f ⊣ g` with `g` exact, the unit of the derived adjunction `Lf ⊣ D(g)` is, on
the images of complexes, the levelwise unit of `f ⊣ g`, modulo the counit of `Lf` and the
factorization of `D(g)` (`CategoryTheory.Adjunction.derivedAdjunction_ofNatIsoRight_unit_app_Qh`).
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory Abelian

namespace CategoryTheory

namespace Adjunction

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions D]
  {f : C ⥤ D} {g : D ⥤ C} [f.Additive] [g.Additive] [f.PreservesKFlatQuasiIso]
  [PreservesFiniteLimits g] [PreservesFiniteColimits g]

/-- The unit of the derived adjunction `Lf ⊣ D(g)` of an adjunction `f ⊣ g` with `g` exact, on the
image `Qh X` of a complex: modulo the counit of `Lf` and the factorization of `D(g)`, it is the
levelwise unit of `f ⊣ g`. -/
@[reassoc]
lemma derivedAdjunction_ofNatIsoRight_unit_app_Qh (adj : f ⊣ g)
    (X : HomotopyCategory C (ComplexShape.up ℤ)) :
    (adj.derivedAdjunction.ofNatIsoRight g.rightDerivedFunctorIsoMapDerivedCategory).unit.app
        (DerivedCategory.Qh.obj X) ≫
      g.mapDerivedCategory.map (f.leftDerivedFunctorCounit.app X) =
    DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).unit.app X) ≫
      g.mapDerivedCategoryFactorsh.inv.app ((f.mapHomotopyCategory (ComplexShape.up ℤ)).obj X) := by
  have h₁ := adj.derivedAdjunction_unit_app_Qh_fac X
  have h₂ := NatTrans.congr_app g.rightDerivedFunctorIsoMapDerivedCategory_hom_fac
    ((f.mapHomotopyCategory (ComplexShape.up ℤ)).obj X)
  have h₃ := g.rightDerivedFunctorIsoMapDerivedCategory.hom.naturality
    (f.leftDerivedFunctorCounit.app X)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₂
  simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Category.assoc]
  erw [← h₃, reassoc_of% h₁]
  rw [← h₂]
  rfl

end Adjunction

end CategoryTheory
