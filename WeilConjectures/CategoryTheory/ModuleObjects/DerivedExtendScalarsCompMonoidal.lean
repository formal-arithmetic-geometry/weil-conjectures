/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalOfIso
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsFlat
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsMonoidalComp
public import WeilConjectures.CategoryTheory.Monoidal.Closed.IhomComparisonCompIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullFacGeneric

/-!
# Transitivity of the derived extension of scalars is monoidal

Let `C` be a closed symmetric monoidal Grothendieck abelian category with functorial flat
resolutions and `φ : R ⟶ S`, `ψ : S ⟶ T`, `χ : R ⟶ T` morphisms of commutative algebra objects
with `φ ≫ ψ = χ`, not necessarily flat. The derived extensions of scalars are monoidal
(`Functor.leftDerivedFunctorMonoidal`), and the transitivity isomorphism
`T ⊗ᴸ_R - ≅ (T ⊗ᴸ_S -) ∘ (S ⊗ᴸ_R -)` (`Mod.derivedExtendScalarsCompIso`) is a monoidal natural
isomorphism (`Mod.isMonoidal_derivedExtendScalarsCompIso_inv`): through the counits of the left
derived functors it is the transitivity isomorphism of the underived extensions of scalars, which
is monoidal.

Consequently the internal Hom comparison `T ⊗ᴸ_R RHom(A, B) ⟶ RHom(T ⊗ᴸ_R A, T ⊗ᴸ_R B)` for `χ`
is the composite of the comparisons for `φ` and `ψ`, under the transitivity isomorphism
(`Mod.ihomComparison_derivedExtendScalarsCompIso`).
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed MonObj Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v + 1} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v + 1} C]
  [Abelian.HasFunctorialFlatResolution C]
  {R S T : C} [MonObj R] [MonObj S] [MonObj T] [IsCommMonObj R] [IsCommMonObj S]
  [IsCommMonObj T] (φ : R ⟶ S) [IsMonHom φ] (ψ : S ⟶ T) [IsMonHom ψ] (χ : R ⟶ T) [IsMonHom χ]

/-- The transitivity isomorphism `(T ⊗ᴸ_S -) ∘ (S ⊗ᴸ_R -) ≅ T ⊗ᴸ_R -` of the derived extensions of
scalars along `φ ≫ ψ = χ` is a monoidal natural isomorphism, for the monoidal structures
`Functor.leftDerivedFunctorMonoidal`. No flatness is assumed. -/
lemma isMonoidal_derivedExtendScalarsCompIso_inv (h : φ ≫ ψ = χ) :
    letI := extendScalarsMonoidal φ
    letI := extendScalarsMonoidal ψ
    letI := extendScalarsMonoidal χ
    letI := (extendScalars φ).leftDerivedFunctorMonoidal
    letI := (extendScalars ψ).leftDerivedFunctorMonoidal
    letI := (extendScalars χ).leftDerivedFunctorMonoidal
    NatTrans.IsMonoidal (derivedExtendScalarsCompIso φ ψ χ h).inv := by
  subst h
  let := extendScalarsMonoidal φ
  let := extendScalarsMonoidal ψ
  let := extendScalarsMonoidal (φ ≫ ψ)
  let := (extendScalars φ).leftDerivedFunctorMonoidal
  let := (extendScalars ψ).leftDerivedFunctorMonoidal
  let := (extendScalars (φ ≫ ψ)).leftDerivedFunctorMonoidal
  have : NatTrans.IsMonoidal (extendScalarsComp φ ψ).hom := isMonoidal_extendScalarsComp_hom φ ψ
  refine NatTrans.IsMonoidal.of_isIso_of_δ _ fun K M ↦ ?_
  rw [Functor.OplaxMonoidal.comp_δ, Category.assoc]
  refine (Functor.map_leftDerivedTensorComparison_comp_tensorHom_of_counit (extendScalars φ)
    (extendScalars ψ) (extendScalars (φ ≫ ψ)) (derivedExtendScalarsCompIso φ ψ (φ ≫ ψ) rfl).inv
    (fun X ↦ (NatTrans.mapHomotopyCategory (extendScalarsComp φ ψ).inv (.up ℤ)).app X)
    (derivedExtendScalarsCompIso_inv_app_Qh_comp_counit φ ψ) (fun X₁ X₂ ↦ ?_) K M).symm
  have := Functor.mapHomotopyCategoryδNatTrans_naturality (extendScalarsComp φ ψ).inv X₁ X₂
  rw [Functor.mapHomotopyCategoryδNatTrans_comp] at this
  simpa only [Category.assoc] using this

/-- **The internal Hom comparison of a composite coefficient change**: for `φ ≫ ψ = χ`, not
necessarily flat, the comparison `T ⊗ᴸ_R RHom(A, B) ⟶ RHom(T ⊗ᴸ_R A, T ⊗ᴸ_R B)` for `χ` is the
comparison for `φ` followed by the comparison for `ψ`, under the transitivity isomorphism
`τ : (T ⊗ᴸ_S -) ∘ (S ⊗ᴸ_R -) ≅ T ⊗ᴸ_R -`:
```
τ ≫ v_χ ≫ RHom(τ, -) = (T ⊗ᴸ_S v_φ) ≫ v_ψ ≫ RHom(-, τ).
```
-/
theorem ihomComparison_derivedExtendScalarsCompIso (h : φ ≫ ψ = χ)
    (A B : DerivedCategory (Mod C R)) :
    letI := extendScalarsMonoidal φ
    letI := extendScalarsMonoidal ψ
    letI := extendScalarsMonoidal χ
    letI := (extendScalars φ).leftDerivedFunctorMonoidal
    letI := (extendScalars ψ).leftDerivedFunctorMonoidal
    letI := (extendScalars χ).leftDerivedFunctorMonoidal
    (derivedExtendScalarsCompIso φ ψ χ h).inv.app ((CategoryTheory.ihom A).obj B) ≫
        (Functor.LaxMonoidal.ihomComparison (extendScalars χ).leftDerivedFunctor A).app B ≫
        (pre ((derivedExtendScalarsCompIso φ ψ χ h).inv.app A)).app
          ((extendScalars χ).leftDerivedFunctor.obj B) =
      (extendScalars ψ).leftDerivedFunctor.map
          ((Functor.LaxMonoidal.ihomComparison (extendScalars φ).leftDerivedFunctor A).app B) ≫
        (Functor.LaxMonoidal.ihomComparison (extendScalars ψ).leftDerivedFunctor
          ((extendScalars φ).leftDerivedFunctor.obj A)).app
            ((extendScalars φ).leftDerivedFunctor.obj B) ≫
        (CategoryTheory.ihom ((extendScalars ψ).leftDerivedFunctor.obj
          ((extendScalars φ).leftDerivedFunctor.obj A))).map
            ((derivedExtendScalarsCompIso φ ψ χ h).inv.app B) := by
  let := extendScalarsMonoidal φ
  let := extendScalarsMonoidal ψ
  let := extendScalarsMonoidal χ
  let := (extendScalars φ).leftDerivedFunctorMonoidal
  let := (extendScalars ψ).leftDerivedFunctorMonoidal
  let := (extendScalars χ).leftDerivedFunctorMonoidal
  have : NatTrans.IsMonoidal (derivedExtendScalarsCompIso φ ψ χ h).symm.hom :=
    isMonoidal_derivedExtendScalarsCompIso_inv φ ψ χ h
  exact Functor.LaxMonoidal.ihomComparison_app_of_iso _ _ _
    (derivedExtendScalarsCompIso φ ψ χ h).symm A B

end CategoryTheory.Mod
