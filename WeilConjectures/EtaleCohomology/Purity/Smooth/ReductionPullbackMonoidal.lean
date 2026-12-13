/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationReduction
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsProjectionMap
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsRestrictScalarsMate
public import WeilConjectures.SixFunctors.Etale.ScalarExtension.Monoidal
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalIso
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.UnitOfCounit

/-!
# The commutation of the reduction of coefficients with the derived pullback is monoidal

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars of étale sheaves
(`AlgebraicGeometry.Etale.derivedExtendScalars`). Its commutation `Lg^* ⋙ Ψ ⟶ Ψ ⋙ Lg^*` with the
derived pullback, defined as the transpose of `Res ⋙ Lg^* ≅ Lg^* ⋙ Res`
(`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap`), is the inverse of the commutation
`AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso` induced through the
counits by `g^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ g^*(-)`
(`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap_eq`). The latter is compatible with the
tensor comparisons
(`AlgebraicGeometry.Etale.comparisonCompatible_leftDerivedUpperStarEtaleSheafExtendScalarsIso`)
and, as shown here, with the unit comparisons
(`AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_unit_comp_η`).
Hence the identifications `Ψ Λ_X ≅ Λ'_X` given by the unit comparison of `Ψ` are compatible with
the derived pullbacks
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso_hom_pullback`).

## Main statements

- `AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap_eq`
- `AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_unit_comp_η`
- `AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso_hom_pullback`
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a})

/-- The adjunction `Ψ ⊣ Res` of the derived extension of scalars is the adjunction
`AlgebraicGeometry.Etale.leftDerivedEtaleSheafExtendScalarsAdjunction`. -/
lemma derivedExtendScalarsAdjunction_eq_leftDerivedEtaleSheafExtendScalarsAdjunction
    (X : Scheme.{u}) :
    derivedExtendScalarsAdjunction hρ ha X = leftDerivedEtaleSheafExtendScalarsAdjunction ρ X :=
  rfl

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- **The two commutations of `Ψ` with the derived pullback agree.** The transpose
`Lg^* ⋙ Ψ ⟶ Ψ ⋙ Lg^*` of `Res ⋙ Lg^* ≅ Lg^* ⋙ Res`
(`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap`) is the inverse of the commutation
`AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso` induced through the
counits by `g^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ g^*(-)`. -/
lemma derivedExtendScalarsPullbackMap_eq :
    derivedExtendScalarsPullbackMap hρ ha g =
      (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g).inv := by
  rw [derivedExtendScalarsPullbackMap,
    ← mateEquiv_leftDerivedUpperStarEtaleSheafExtendScalarsIso_inv,
    derivedExtendScalarsAdjunction_eq_leftDerivedEtaleSheafExtendScalarsAdjunction,
    derivedExtendScalarsAdjunction_eq_leftDerivedEtaleSheafExtendScalarsAdjunction]
  exact (mateEquiv _ _).symm_apply_apply _

section Unit

-- The monoidal structures of `ModuleCat` and of étale sheaves underlying the derived tensor
-- product, as in `WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

open Functor.OplaxMonoidal Functor.LaxMonoidal _root_.DerivedCategory

variable (ρ) in
/-- **The commutation of `Ψ` with the derived pullback is compatible with the unit
comparisons.** The commutation `Ψ ⋙ Lg^* ≅ Lg^* ⋙ Ψ`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso`) carries the composite
`Lg^*(Ψ 𝟙) ⟶ Lg^* 𝟙 ⟶ 𝟙` of the unit comparisons to `Ψ(Lg^* 𝟙) ⟶ Ψ 𝟙 ⟶ 𝟙`. -/
lemma leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_unit_comp_η :
    letI := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ) g
    letI := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ') g
    letI := (sheafExtendScalars ρ Y).leftDerivedFunctorMonoidal
    letI := (sheafExtendScalars ρ Z).leftDerivedFunctorMonoidal
    (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g).hom.app (𝟙_ _) ≫
        (L(sheafExtendScalars ρ Z)).map (η (L((g)^*[ModuleCat.{u + 1} Λ]))) ≫
          η (L(sheafExtendScalars ρ Z)) =
      (L((g)^*[ModuleCat.{u + 1} Λ'])).map (η (L(sheafExtendScalars ρ Y))) ≫
        η (L((g)^*[ModuleCat.{u + 1} Λ'])) := by
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ) g
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ') g
  let := (sheafExtendScalars ρ Y).leftDerivedFunctorMonoidal
  let := (sheafExtendScalars ρ Z).leftDerivedFunctorMonoidal
  have := isIso_ε_Qh (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))
  have := isIso_ε_Qh (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ'))
  have := isIso_ε_Qh (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))
  have := isIso_ε_Qh (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ'))
  have h := Functor.app_unit_comp_map_comp_eq_of_counit
    (g)^*[ModuleCat.{u + 1} Λ].leftDerivedFunctorCounit
    (sheafExtendScalars ρ Z).leftDerivedFunctorCounit
    (sheafExtendScalars ρ Y).leftDerivedFunctorCounit
    (g)^*[ModuleCat.{u + 1} Λ'].leftDerivedFunctorCounit
    (asIso (ε Qh)) (asIso (ε Qh)) (asIso (ε Qh)) (asIso (ε Qh))
    (η ((g)^*[ModuleCat.{u + 1} Λ].mapHomotopyCategory (.up ℤ)))
    (η ((sheafExtendScalars ρ Z).mapHomotopyCategory (.up ℤ)))
    (η ((sheafExtendScalars ρ Y).mapHomotopyCategory (.up ℤ)))
    (η ((g)^*[ModuleCat.{u + 1} Λ'].mapHomotopyCategory (.up ℤ)))
    (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g)
    (fun K ↦ (mapHomotopyCategoryEtaleSheafExtendScalarsCompUpperStarIso ρ g).hom.app K)
    (fun K ↦ by
      simpa [leftDerivedUpperStarEtaleSheafExtendScalarsCounit,
        leftDerivedEtaleSheafExtendScalarsUpperStarCounit] using
        leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_comp_counit ρ g K)
    (by
      simp only [mapHomotopyCategoryEtaleSheafExtendScalarsCompUpperStarIso, Iso.trans_hom,
        Iso.symm_hom, NatTrans.comp_app, Functor.mapHomotopyCategoryCompIso_refl_hom_app,
        Functor.mapHomotopyCategoryCompIso_refl_inv_app, Category.id_comp, Category.comp_id]
      rw [Functor.mapHomotopyCategory_map_η_comp_η, Functor.mapHomotopyCategory_map_η_comp_η]
      exact Functor.natTransMapHomotopyCategory_app_unit_comp_η _)
  simp only [asIso_hom, asIso_inv] at h
  rw [leftDerivedUpperStar_η_eq, leftDerivedUpperStar_η_eq]
  exact h

/-- **The identifications `Ψ Λ_X ≅ Λ'_X` given by the unit comparison of `Ψ` are compatible with
the derived pullbacks**
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso`): for `g : Z ⟶ Y`,
`Ψ(Lg^* Λ_Y ≅ Λ_Z) ≫ (Ψ Λ_Z ≅ Λ'_Z)` is
`(Ψ Lg^* ≅ Lg^* Ψ) ≫ Lg^*(Ψ Λ_Y ≅ Λ'_Y) ≫ (Lg^* Λ'_Y ≅ Λ'_Z)`. -/
lemma derivedExtendScalarsConstantComplexEtaIso_hom_pullback :
    (derivedExtendScalars hρ ha Z).map (leftDerivedUpperStarConstantComplexIso Λ g).hom ≫
        (derivedExtendScalarsConstantComplexEtaIso hρ ha Z).hom =
      (derivedExtendScalarsPullbackMap hρ ha g).app _ ≫
        (L((g)^*[ModuleCat.{u + 1} Λ'])).map
            (derivedExtendScalarsConstantComplexEtaIso hρ ha Y).hom ≫
          (leftDerivedUpperStarConstantComplexIso Λ' g).hom := by
  rw [derivedExtendScalarsPullbackMap_eq,
    ← cancel_epi ((leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g).hom.app _),
    Iso.hom_inv_id_app_assoc]
  exact leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_unit_comp_η ρ g

end Unit

end Etale

end AlgebraicGeometry
