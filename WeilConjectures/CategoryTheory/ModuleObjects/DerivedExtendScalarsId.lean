/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsComp

/-!
# The derived extension of scalars along the identity

Let `C` be a closed symmetric monoidal Grothendieck abelian category with functorial flat
resolutions and `R` a commutative algebra object of `C`. The derived extension of scalars
`R ⊗ᴸ_R -` along a morphism `φ : R ⟶ R` equal to the identity is isomorphic to the identity
functor of `D(Mod_R(C))` (`Mod.derivedExtendScalarsIsoOfEqId`): it is left adjoint to the
levelwise restriction of scalars `D(comap φ) ≅ 𝟭`.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory MonObj Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v} C]
  [Abelian.HasFunctorialFlatResolution C]
  {R : C} [MonObj R] [IsCommMonObj R] (φ : R ⟶ R) [IsMonHom φ]

/-- The derived extension of scalars along a morphism `φ : R ⟶ R` equal to the identity is
isomorphic to the identity functor. -/
noncomputable def derivedExtendScalarsIsoOfEqId (h : φ = 𝟙 R) :
    (extendScalars φ).leftDerivedFunctor ≅ 𝟭 _ :=
  (derivedExtendMapDerivedCategoryAdjunction φ).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight ((Functor.mapDerivedCategoryIdIso _).symm ≪≫
      Functor.mapDerivedCategoryNatIso ((comapId R).symm ≪≫ comapCongr h.symm)))

end CategoryTheory.Mod
