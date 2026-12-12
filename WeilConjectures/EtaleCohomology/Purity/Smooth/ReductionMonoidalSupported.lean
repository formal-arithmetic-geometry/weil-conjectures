/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionMonoidal
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionPullbackMonoidal

/-!
# The reduction of coefficients as a monoidal change of coefficients

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars of étale sheaves
(`AlgebraicGeometry.Etale.derivedExtendScalars`). This file proves the compatibilities of the
comparison `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N`
(`AlgebraicGeometry.Etale.derivedExtendScalarsDerivedTensorIso`) required by the fields of
`AlgebraicGeometry.Etale.MonoidalSupportedCoefficientChange` for
`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange`:

* the compatibility with the symmetries `derivedTensorBraidingIso`
  (`AlgebraicGeometry.Etale.derivedExtendScalars_map_derivedTensorBraidingIso_hom`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

-- The braiding of `ModuleCat` through its symmetric structure and the braiding
-- `Etale.sheafBraidedCategory` of étale sheaves, as in `ReductionMonoidal`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

namespace AlgebraicGeometry

open Scheme

namespace Etale

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ", " Λ ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a})

/-- The monoidal structure `derivedExtendScalarsMonoidal` unfolded. Rewriting with this equation,
rather than unfolding it by definitional unfolding, keeps the kernel from unfolding the monoidal
structure of the left derived functor. -/
lemma derivedExtendScalarsMonoidal_eq (X : Scheme.{u}) :
    derivedExtendScalarsMonoidal hρ ha X =
      have := preservesKFlatQuasiIso_extendScalars hρ ha X
      (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorMonoidal :=
  rfl

/-- `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` is compatible with the symmetries `σ` of `⊗ᴸ`:
`Ψ σ_{M,N} ≫ (Ψ(N ⊗ᴸ M) ≅ Ψ N ⊗ᴸ Ψ M) = (Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N) ≫ σ_{Ψ M, Ψ N}`. -/
lemma derivedExtendScalars_map_derivedTensorBraidingIso_hom (X : Scheme.{u}) (M N : 𝐃(X, Λ)) :
    (derivedExtendScalars hρ ha X).map
        (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) X M N).hom ≫
      (derivedExtendScalarsDerivedTensorIso hρ ha X N M).hom =
    (derivedExtendScalarsDerivedTensorIso hρ ha X M N).hom ≫
      (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ') X _ _).hom := by
  let := _root_.DerivedCategory.braidedCategory' (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
  let := _root_.DerivedCategory.braidedCategory'
    (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ'))
  have h₁ : (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) X M N).hom = (β_ M N).hom := by
    simp only [derivedTensorBraidingIso, derivedTensorBraiding, Iso.app_hom,
      BraidedCategory.curriedBraidingNatIso_hom_app_app]
  have h₂ : (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ') X
      ((derivedExtendScalars hρ ha X).obj M) ((derivedExtendScalars hρ ha X).obj N)).hom =
      (β_ _ _).hom := by
    simp only [derivedTensorBraidingIso, derivedTensorBraiding, Iso.app_hom,
      BraidedCategory.curriedBraidingNatIso_hom_app_app]
  have h : letI := derivedExtendScalarsMonoidal hρ ha X
      (derivedExtendScalars hρ ha X).map (β_ M N).hom ≫ δ (derivedExtendScalars hρ ha X) N M =
        δ (derivedExtendScalars hρ ha X) M N ≫ (β_ _ _).hom := by
    rw [derivedExtendScalarsMonoidal_eq]
    exact derivedExtendScalars_map_braiding_hom_δ hρ ha X M N
  rw [h₁, h₂, derivedExtendScalarsDerivedTensorIso_hom, derivedExtendScalarsDerivedTensorIso_hom]
  exact h

/-- **The identification `Ψ Λ_X ≅ Λ'_X` of the reduction of coefficients is the unit comparison of
`Ψ`.** The identification pulled back from the terminal scheme
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexIso`) is the unit comparison of the
monoidal structure of `Ψ` (`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso`),
since the latter is compatible with the derived pullbacks
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso_hom_pullback`). -/
lemma derivedExtendScalarsConstantComplexIso_eq (X : Scheme.{u}) :
    derivedExtendScalarsConstantComplexIso hρ ha X =
      derivedExtendScalarsConstantComplexEtaIso hρ ha X := by
  ext
  simp only [derivedExtendScalarsConstantComplexIso,
    derivedExtendScalarsConstantComplexIsoOfPullback, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_hom, derivedExtendScalarsPullbackIso_hom]
  rw [← derivedExtendScalarsConstantComplexEtaIso_hom_pullback, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` is compatible with the left unitors, through the identification
`Ψ Λ_X ≅ Λ'_X` of the reduction of coefficients
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexIso`). -/
lemma derivedExtendScalars_map_derivedTensorLeftUnitor_hom' (X : Scheme.{u}) (M : 𝐃(X, Λ)) :
    (derivedExtendScalars hρ ha X).map (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X M).hom =
      (derivedExtendScalarsDerivedTensorIso hρ ha X (constantComplex Λ X) M).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ') X).map
          (derivedExtendScalarsConstantComplexIso hρ ha X).hom).app _ ≫
          (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ') X _).hom := by
  rw [derivedExtendScalarsConstantComplexIso_eq]
  exact derivedExtendScalars_map_derivedTensorLeftUnitor_hom hρ ha X M

end Etale

end AlgebraicGeometry
