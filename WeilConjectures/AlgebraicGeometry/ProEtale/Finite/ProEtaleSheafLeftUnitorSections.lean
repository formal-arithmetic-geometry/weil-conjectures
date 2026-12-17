/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensor
public import WeilConjectures.Algebra.Homology.MonoidalLeftUnitor
public import WeilConjectures.AlgebraicGeometry.MixedRepForward.FiniteCoefficientInstances
public import WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantModuleUnit

/-!
# The left unitor of pro-étale sheaves of modules on sections

The left unitor of pro-étale sheaves of `A`-modules sends the pure tensor `1 ⊗ y` to `y`
(`AlgebraicGeometry.ProEtale.leftUnitor_hom_app_μ_ε`), and the left unitor of complexes of such
sheaves is, on the summand of degree `(0, k)`, the left unitor of the term of degree `k`
(`AlgebraicGeometry.ProEtale.ιMapBifunctor_leftUnitor_hom_f`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace CategoryTheory.Sheaf

open Functor.LaxMonoidal in
/-- The unit of the lax monoidal functor `sheafToPresheaf` is the sheafification map of the
monoidal unit of presheaves. -/
theorem ε_sheafToPresheaf {C : Type*} [Category* C] {J : GrothendieckTopology C} {A' : Type*}
    [Category* A'] [MonoidalCategory A'] [BraidedCategory A'] [(J.W (A := A')).IsMonoidal]
    [HasWeakSheafify J A'] :
    letI := Sheaf.monoidalCategory J A'
    ε (sheafToPresheaf J A') = toSheafify J (𝟙_ (Cᵒᵖ ⥤ A')) := by
  let := Sheaf.monoidalCategory J A'
  simp only [Adjunction.rightAdjointLaxMonoidal_ε]
  have hη : Functor.OplaxMonoidal.η (presheafToSheaf J A') = 𝟙 _ := rfl
  rw [Adjunction.homEquiv_unit, hη]
  simp

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- The monoidal unit of pro-étale sheaves of `A`-modules is the constant sheaf `A`. -/
def tensorUnitIsoFixedConstantModule :
    𝟙_ (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ≅
      proEtaleFixedConstantModule T A :=
  Iso.refl _


omit [Finite A] in
/-- The left unitor of pro-étale sheaves of `A`-modules sends the pure tensor `1 ⊗ y` to `y`. -/
theorem leftUnitor_hom_app_μ_ε
    (Y : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) (U : T.ProEtᵒᵖ)
    (y : Y.obj.obj U) :
    (λ_ Y).hom.hom.app U ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) (𝟙_ _) Y).app U
      ((Functor.LaxMonoidal.ε (sheafToPresheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).app U (1 : ULift.{u + 1, u} A) ⊗ₜ y)) = y := by
  have h := congrArg (fun f ↦ f.app U ((1 : ULift.{u + 1, u} A) ⊗ₜ y))
    (Functor.LaxMonoidal.left_unitality (sheafToPresheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) Y)
  dsimp at h
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul] at h
  exact h.symm


omit [Finite A] in
/-- On the summand of degree `(0, k)`, the left unitor of complexes of pro-étale sheaves is the
left unitor of the term of degree `k`. -/
theorem ιMapBifunctor_leftUnitor_hom_f
    (K : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (k : ℤ) :
    CochainComplex.ιMapBifunctor (𝟙_ _) K (curriedTensor _) 0 k k (zero_add k) ≫ (λ_ K).hom.f k =
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ _)).hom ▷ K.X k) ≫ (λ_ (K.X k)).hom := by
  exact HomologicalComplex.ιTensorObj_leftUnitor_hom_f K k

omit [Finite A] in
/-- Whiskering a morphism of pro-étale sheaves on the right acts on pure tensors on the first
factor. -/
theorem whiskerRight_hom_app_μ
    {M M' : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))} (f : M ⟶ M')
    (Y : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) (U : T.ProEtᵒᵖ)
    (x : M.obj.obj U) (y : Y.obj.obj U) :
    (f ▷ Y).hom.app U ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M Y).app U (x ⊗ₜ y)) =
      (Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M' Y).app U (f.hom.app U x ⊗ₜ y) := by
  have h := congrArg (fun g ↦ g.app U (x ⊗ₜ y))
    (Functor.LaxMonoidal.μ_natural_left (sheafToPresheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) f Y)
  dsimp at h
  exact h.symm

omit [Finite A] in
/-- The left unitor of the degree `k` term of a complex, after the identification of the degree
zero term of the unit complex, sends `1 ⊗ y` to `y`. -/
theorem whiskerRight_singleObjXSelf_leftUnitor_hom_app
    (K : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (k : ℤ) (U : T.ProEtᵒᵖ) (y : (K.X k).obj.obj U) :
    (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ _)).hom ▷ K.X k) ≫
        (λ_ (K.X k)).hom).hom.app U
      ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _)
        ((𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)).X 0) (K.X k)).app U
        ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (𝟙_ (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))))).inv.hom.app U
            ((Functor.LaxMonoidal.ε (sheafToPresheaf (ProEt.topology T)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).app U (1 : ULift.{u + 1, u} A)) ⊗ₜ y)) =
      y := by
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [whiskerRight_hom_app_μ]
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, ConcreteCategory.id_apply,
    leftUnitor_hom_app_μ_ε]

end AlgebraicGeometry.ProEtale
