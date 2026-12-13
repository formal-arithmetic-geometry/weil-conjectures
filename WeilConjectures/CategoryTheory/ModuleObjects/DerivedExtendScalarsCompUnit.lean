/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Homology.HomotopyCategory.MapMonoidalNatTrans
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalIso
public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsCompCounit
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsFlat
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsMonoidalComp

/-!
# The transitivity of the derived extension of scalars and the unit comparisons

For morphisms `φ : R ⟶ S`, `ψ : S ⟶ T` and `χ = φ ≫ ψ` of commutative algebra objects, the
transitivity isomorphism `T ⊗ᴸ_R - ≅ (T ⊗ᴸ_S -) ∘ (S ⊗ᴸ_R -)` (`Mod.derivedExtendScalarsCompIso`)
is compatible with the unit comparisons `η` of the monoidal derived extensions of scalars
(`Functor.leftDerivedFunctorMonoidal`, for the monoidal structures `Mod.extendScalarsMonoidal`):
`T ⊗ᴸ_S (S ⊗ᴸ_R R) ⟶ T ⊗ᴸ_R R ⟶ T` is `T ⊗ᴸ_S (S ⊗ᴸ_R R ⟶ S) ⟶ T ⊗ᴸ_S S ⟶ T`
(`Mod.derivedExtendScalarsCompIso_inv_app_unit_comp_η`). No flatness is needed.
-/

@[expose] public section

universe v u

open CategoryTheory Category MonoidalCategory Limits Functor.OplaxMonoidal

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v + 1} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v + 1} C]
  [Abelian.HasFunctorialFlatResolution C]
  {R S T : C} [MonObj R] [MonObj S] [MonObj T] [IsCommMonObj R] [IsCommMonObj S]
  [IsCommMonObj T] (φ : R ⟶ S) [IsMonHom φ] (ψ : S ⟶ T) [IsMonHom ψ]

omit [Abelian.HasFunctorialFlatResolution C] in
/-- On the homotopy categories, the transitivity isomorphism of the extensions of scalars is
compatible with the unit comparisons. -/
lemma mapHomotopyCategoryCompIso_extendScalarsComp_symm_hom_app_unit_comp_η :
    letI := extendScalarsMonoidal φ
    letI := extendScalarsMonoidal ψ
    letI := extendScalarsMonoidal (φ ≫ ψ)
    (Functor.mapHomotopyCategoryCompIso (extendScalarsComp φ ψ).symm (.up ℤ)).hom.app (𝟙_ _) ≫
        η ((extendScalars (φ ≫ ψ)).mapHomotopyCategory (.up ℤ)) =
      ((extendScalars ψ).mapHomotopyCategory (.up ℤ)).map
          (η ((extendScalars φ).mapHomotopyCategory (.up ℤ))) ≫
        η ((extendScalars ψ).mapHomotopyCategory (.up ℤ)) := by
  let := extendScalarsMonoidal φ
  let := extendScalarsMonoidal ψ
  let := extendScalarsMonoidal (φ ≫ ψ)
  let : (extendScalars φ ⋙ extendScalars ψ).LaxMonoidal := Functor.LaxMonoidal.comp _ _
  have : NatTrans.IsMonoidal (extendScalarsComp φ ψ).hom := isMonoidal_extendScalarsComp_hom φ ψ
  have h : (Functor.mapHomotopyCategoryCompIso (extendScalarsComp φ ψ).symm (.up ℤ)).hom.app
      (𝟙_ _) ≫ Functor.mapHomotopyCategoryCompNatTrans _ _ _ (extendScalarsComp φ ψ).hom
        (𝟙_ _) = 𝟙 _ := by
    erw [Functor.mapHomotopyCategoryCompNatTrans_quotient]
    refine (?_ : (HomotopyCategory.quotient _ _).map _ ≫ (HomotopyCategory.quotient _ _).map _ =
      _).trans (Functor.map_id _ _)
    rw [← Functor.map_comp]
    congr 1
    ext n
    simp
  rw [← Functor.mapHomotopyCategoryCompNatTrans_η _ _ _ (extendScalarsComp φ ψ).hom,
    reassoc_of% h]

/-- **The transitivity of the derived extensions of scalars is compatible with the unit
comparisons**: for `φ ≫ ψ = χ`, the transitivity isomorphism
`T ⊗ᴸ_S (S ⊗ᴸ_R -) ≅ T ⊗ᴸ_R -` (`Mod.derivedExtendScalarsCompIso`) at the unit, followed by the unit
comparison of `T ⊗ᴸ_R -`, is `T ⊗ᴸ_S -` of the unit comparison of `S ⊗ᴸ_R -`, followed by the unit
comparison of `T ⊗ᴸ_S -`. -/
lemma derivedExtendScalarsCompIso_inv_app_unit_comp_η (χ : R ⟶ T) [IsMonHom χ]
    (h : φ ≫ ψ = χ) :
    letI := extendScalarsMonoidal φ
    letI := extendScalarsMonoidal ψ
    letI := extendScalarsMonoidal χ
    letI := (extendScalars φ).leftDerivedFunctorMonoidal
    letI := (extendScalars ψ).leftDerivedFunctorMonoidal
    letI := (extendScalars χ).leftDerivedFunctorMonoidal
    (derivedExtendScalarsCompIso φ ψ χ h).inv.app (𝟙_ _) ≫
        η (extendScalars χ).leftDerivedFunctor =
      (extendScalars ψ).leftDerivedFunctor.map (η (extendScalars φ).leftDerivedFunctor) ≫
        η (extendScalars ψ).leftDerivedFunctor := by
  subst h
  let := extendScalarsMonoidal φ
  let := extendScalarsMonoidal ψ
  let := extendScalarsMonoidal (φ ≫ ψ)
  let := (extendScalars φ).leftDerivedFunctorMonoidal
  let := (extendScalars ψ).leftDerivedFunctorMonoidal
  let := (extendScalars (φ ≫ ψ)).leftDerivedFunctorMonoidal
  have := DerivedCategory.isIso_ε_Qh (Mod C T)
  rw [← cancel_mono (Functor.LaxMonoidal.ε DerivedCategory.Qh), assoc, assoc,
    Functor.leftDerivedFunctorMonoidal_η, Functor.leftDerivedFunctorMonoidal_η,
    ← Functor.map_comp_assoc, Functor.leftDerivedFunctorMonoidal_η, ← NatTrans.naturality_assoc,
    derivedExtendScalarsCompIso_inv_app_comp_counit_assoc]
  have hc := (extendScalars ψ).leftDerivedFunctorCounit.naturality
    (η ((extendScalars φ).mapHomotopyCategory (.up ℤ)))
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, assoc] at hc ⊢
  rw [reassoc_of% hc, ← Functor.map_comp,
    mapHomotopyCategoryCompIso_extendScalarsComp_symm_hom_app_unit_comp_η,
    Functor.map_comp]

end CategoryTheory.Mod
