/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientTensor
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitShift
public import WeilConjectures.Mathlib.CategoryTheory.Triangulated.Generators
public import WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.Devissage

/-!
# The projection mate in the coefficient variable

Source: Stacks Project, Tags 0B56 and 0944.

Fix a morphism of sites `f : V → U`, a commutative ring `A` and a complex `J` of `A`-module
sheaves on `U`. For a complex `N` of `A`-module sheaves on `V` we compare
`(f_* J) ⊗ N` with `Rf_*(J ⊗ f^* N)`. The comparison is the adjunct of
`f^*((f_* J) ⊗ N) ≅ (f^* f_* J) ⊗ f^* N ⟶ J ⊗ f^* N`, the last map being the counit.
Both sides are triangulated functors of `N` on the homotopy category, and the comparison
commutes with the shifts. When `J` is K-injective it is an isomorphism for `N` the structure
sheaf, hence for every bounded complex whose terms are direct summands of finite free
modules.

## Main definitions

- `Morphism.coefficientSource`: the functor `N ↦ (f_* J) ⊗ N`.
- `Morphism.coefficientTarget`: the functor `N ↦ Rf_*(J ⊗ f^* N)`.
- `Morphism.coefficientMate`: the projection map between them.

## Main statements

- `Morphism.coefficientMate_isIso_unit`: for `J` K-injective the projection map is an
  isomorphism at the structure sheaf.
- `Morphism.coefficientMate_isIso_of_bounded`: for `J` K-injective it is an isomorphism at
  every bounded complex whose terms are retracts of finite free modules.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.AdicSites

variable {V U : Site.{u}} (f : Morphism V U) (A : Type u) [CommRing A]
  (J : CochainComplex (U.modules A) ℤ)

/-- The source `N ↦ (f_* J) ⊗ N` of the projection map in the coefficient variable. -/
abbrev Morphism.coefficientSource :
    HomotopyCategory (V.modules A) (.up ℤ) ⥤ V.derived A :=
  (V.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
    (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ⋙ DerivedCategory.Qh

/-- The functor `N ↦ J ⊗ f^* N`, before direct image. -/
abbrev Morphism.coefficientPulled :
    HomotopyCategory (V.modules A) (.up ℤ) ⥤ U.derived A :=
  (f.modulePull A).mapHomotopyCategory (.up ℤ) ⋙
    (U.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj J) ⋙ DerivedCategory.Qh

/-- The target `N ↦ Rf_*(J ⊗ f^* N)` of the projection map in the coefficient variable. -/
abbrev Morphism.coefficientTarget :
    HomotopyCategory (V.modules A) (.up ℤ) ⥤ V.derived A :=
  f.coefficientPulled A J ⋙ f.push A

/-- The counit `f^* f_* J ⟶ J` of the module adjunction, on complexes. -/
abbrev Morphism.complexCounit :
    ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J) ⟶ J :=
  (NatTrans.mapHomologicalComplex (f.moduleAdjunction A).counit (.up ℤ)).app J

/-- The adjunct `f^*((f_* J) ⊗ N) ≅ (f^* f_* J) ⊗ f^* N ⟶ J ⊗ f^* N` of the projection map. -/
def Morphism.coefficientMateAdjunct :
    f.coefficientSource A J ⋙ f.pull A ⟶ f.coefficientPulled A J :=
  Functor.whiskerLeft ((V.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
      (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)))
      (f.modulePull A).mapDerivedCategoryFactorsh.hom ≫
    Functor.whiskerRight (f.homotopyTensorPullIso A
      (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom DerivedCategory.Qh ≫
    Functor.whiskerLeft ((f.modulePull A).mapHomotopyCategory (.up ℤ))
      (Functor.whiskerRight ((U.homotopyTensor A).map
        ((HomotopyCategory.quotient _ _).map (f.complexCounit A J))) DerivedCategory.Qh)

/-- The projection map `(f_* J) ⊗ N ⟶ Rf_*(J ⊗ f^* N)`, natural in `N`: the adjunct of
`Morphism.coefficientMateAdjunct` under `f^* ⊣ Rf_*`. -/
def Morphism.coefficientMate : f.coefficientSource A J ⟶ f.coefficientTarget A J :=
  Functor.whiskerLeft (f.coefficientSource A J) (f.adj A).unit ≫
    Functor.whiskerRight (f.coefficientMateAdjunct A J) (f.push A)

theorem Morphism.coefficientMate_app (N : HomotopyCategory (V.modules A) (.up ℤ)) :
    (f.coefficientMate A J).app N =
      ((f.adj A).homEquiv _ _) ((f.coefficientMateAdjunct A J).app N) := by
  sorry

instance Morphism.coefficientSource_isTriangulated :
    (f.coefficientSource A J).IsTriangulated := by
  sorry

instance Morphism.coefficientTarget_isTriangulated :
    (f.coefficientTarget A J).IsTriangulated := by
  sorry

instance Morphism.coefficientMate_commShift :
    NatTrans.CommShift (f.coefficientMate A J) ℤ := by
  sorry

/-- For `J` K-injective, the projection map is an isomorphism at the structure sheaf. -/
theorem Morphism.coefficientMate_isIso_unit [J.IsKInjective] :
    IsIso ((f.coefficientMate A J).app
      ((HomotopyCategory.singleFunctor (V.modules A) 0).obj
        (SheafOfModules.unit _))) := by
  sorry

/-- For `J` K-injective, the projection map is an isomorphism at every bounded complex whose
terms are retracts of finite free modules. -/
theorem Morphism.coefficientMate_isIso_of_bounded [J.IsKInjective]
    (N : CochainComplex (V.modules A) ℤ) (a b : ℤ) [N.IsStrictlyGE a] [N.IsStrictlyLE b]
    (hN : ∀ q : ℤ, ∃ m : ℕ, Nonempty (Retract (N.X q)
      (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (V.ring A))))) :
    IsIso ((f.coefficientMate A J).app ((HomotopyCategory.quotient _ _).obj N)) := by
  sorry

end CategoryTheory.AdicSites
