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
  (`AlgebraicGeometry.Etale.derivedExtendScalars_map_derivedTensorBraidingIso_hom`);
* the compatibility with the left unitors through the identification `Ψ Λ_X ≅ Λ'_X` of
  `AlgebraicGeometry.Etale.reductionSupportedCoefficientChange`, which is the unit comparison of
  `Ψ` (`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexIso_eq`);
* towards the compatibility with the tensor maps `Ri^! M ⊗ᴸ Li^* N ⟶ Ri^!(M ⊗ᴸ N)` of closed
  immersions: `Ψ` carries the projection maps `Rg_* M ⊗ᴸ L ⟶ Rg_*(M ⊗ᴸ Lg^* L)` to the projection
  maps (`AlgebraicGeometry.Etale.derivedExtendScalars_map_rightDerivedLowerStarProjectionMap`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

-- The braiding of `ModuleCat` through its symmetric structure and the braiding
-- `Etale.sheafBraidedCategory` of étale sheaves, as in `ReductionMonoidal`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

namespace AlgebraicGeometry

open Scheme

namespace Etale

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
lemma derivedExtendScalars_map_derivedTensorBraidingIso_hom (X : Scheme.{u})
    (M N : _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))) :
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
lemma map_derivedTensorLeftUnitor_hom_derivedExtendScalarsConstantComplexIso (X : Scheme.{u})
    (M : _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))) :
    (derivedExtendScalars hρ ha X).map (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X M).hom =
      (derivedExtendScalarsDerivedTensorIso hρ ha X (constantComplex Λ X) M).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ') X).map
          (derivedExtendScalarsConstantComplexIso hρ ha X).hom).app _ ≫
          (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ') X _).hom := by
  rw [derivedExtendScalarsConstantComplexIso_eq]
  exact derivedExtendScalars_map_derivedTensorLeftUnitor_hom hρ ha X M

section General

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [iA : IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] [Etale.UpperStarPreservesFlat A]
  (B : Type*) [Category.{u + 1} B] [Abelian B] [iB : IsGrothendieckAbelian.{u + 1} B]
  [MonoidalCategory B] [MonoidalPreadditive B] [SymmetricCategory B] [MonoidalClosed B]
  [Abelian.HasFunctorialFlatResolution B] [Etale.UpperStarPreservesFlat B]
  {Z Y : Scheme.{u}} (g : Z ⟶ Y)
  {N_Y : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A) ⥤
    _root_.DerivedCategory (Sheaf Y.smallEtaleTopology B)}
  {N_Z : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology A) ⥤
    _root_.DerivedCategory (Sheaf Z.smallEtaleTopology B)}
  {α : N_Y ⋙ L((g)^*[B]) ≅ L((g)^*[A]) ⋙ N_Z}
  {m_Z : (Functor.postcompose₂.obj N_Z).obj (-⊗ᴸ-(Z)[A]) ≅
    (((Functor.whiskeringLeft₂ _).obj N_Z).obj N_Z).obj (-⊗ᴸ-(Z)[B])}
  {m_Y : (Functor.postcompose₂.obj N_Y).obj (-⊗ᴸ-(Y)[A]) ≅
    (((Functor.whiskeringLeft₂ _).obj N_Y).obj N_Y).obj (-⊗ᴸ-(Y)[B])}

include A B in
/-- Let `N_Y`, `N_Z` be functors between derived categories of étale sheaves with tensor
isomorphisms `m`, commuting with the derived pullbacks through `α` compatibly with the tensor
comparisons. Then `N_Y` carries the projection map `Rg_* M ⊗ᴸ L ⟶ Rg_*(M ⊗ᴸ Lg^* L)` to the
projection map at `(N_Z M, N_Y L)`, through the base change map `N_Y Rg_* ⟶ Rg_* N_Z` (the mate of
`α`), `m` and `α`. Stated over general coefficient categories, so that the kernel checks it
there. -/
lemma map_rightDerivedLowerStarProjectionMap_comp_mateEquiv
    (H : Adjunction.ComparisonCompatible α (leftDerivedUpperStarTensorComparison A g)
      (leftDerivedUpperStarTensorComparison B g) m_Z m_Y)
    (M : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology A))
    (L : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    N_Y.map (((rightDerivedLowerStarProjectionMap A g).app M).app L) ≫
      (mateEquiv (derivedUpperStarLowerStarAdjunction A g)
        (derivedUpperStarLowerStarAdjunction B g) α.hom).app _ ≫
        (R((g)_*[B])).map ((m_Z.hom.app M).app _ ≫
          ((-⊗ᴸ-(Z)[B]).obj (N_Z.obj M)).map (α.inv.app L)) =
      (m_Y.hom.app _).app L ≫
        ((-⊗ᴸ-(Y)[B]).map ((mateEquiv (derivedUpperStarLowerStarAdjunction A g)
          (derivedUpperStarLowerStarAdjunction B g) α.hom).app M)).app _ ≫
          ((rightDerivedLowerStarProjectionMap B g).app _).app _ :=
  (derivedUpperStarLowerStarAdjunction A g).map_rightAdjointProjectionMap_comp_mateEquiv
    (derivedUpperStarLowerStarAdjunction B g) H M L

end General

section LowerStar

/-- The comparison `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` is the tensor comparison of the left derived functor
of the extension of scalars of étale sheaves `AlgebraicGeometry.Etale.sheafExtendScalars`. -/
lemma derivedExtendScalarsDerivedTensorIso_hom_eq (X : Scheme.{u})
    (M N : _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))) :
    (derivedExtendScalarsDerivedTensorIso hρ ha X M N).hom =
      ((sheafExtendScalars ρ X).leftDerivedTensorComparison.app M).app N := by
  -- in two steps, each of which the kernel checks quickly
  have h₁ : (derivedExtendScalarsDerivedTensorIso hρ ha X M N).hom =
      have := preservesKFlatQuasiIso_extendScalars hρ ha X
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedTensorComparison.app M).app N := by
    rw [derivedExtendScalarsDerivedTensorIso_hom, derivedExtendScalarsMonoidal_eq]
    rfl
  have h₂ : (have := preservesKFlatQuasiIso_extendScalars hρ ha X
      (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedTensorComparison) =
        (sheafExtendScalars ρ X).leftDerivedTensorComparison := rfl
  rw [h₁, ← h₂]

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The inverse of the commutation `Lg^* ⋙ Ψ ≅ Ψ ⋙ Lg^*` of the reduction of coefficients is the
commutation `AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso`. -/
lemma derivedExtendScalarsPullbackIso_inv :
    (derivedExtendScalarsPullbackIso hρ ha g).inv =
      (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g).hom := by
  rw [← cancel_epi (derivedExtendScalarsPullbackIso hρ ha g).hom, Iso.hom_inv_id,
    derivedExtendScalarsPullbackIso_hom, derivedExtendScalarsPullbackMap_eq, Iso.inv_hom_id]

/-- The comparison `Ψ Rg_* ⟶ Rg_* Ψ` of the reduction of coefficients is the mate, along
`Lg^* ⊣ Rg_*`, of `AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso`. -/
lemma derivedExtendScalarsLowerStarMap_eq :
    derivedExtendScalarsLowerStarMap hρ ha g =
      mateEquiv (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g)
        (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g).hom := by
  rw [derivedExtendScalarsLowerStarMap, derivedExtendScalarsPullbackIso_inv]
  rfl

/-- **The reduction of coefficients carries the projection maps of `Rg_*` to the projection
maps**: through `Ψ Rg_* ⟶ Rg_* Ψ`, `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` and `Ψ Lg^* ≅ Lg^* Ψ`, the image
under `Ψ` of the projection map `Rg_* M ⊗ᴸ L ⟶ Rg_*(M ⊗ᴸ Lg^* L)` is the projection map at
`(Ψ M, Ψ L)`. -/
lemma derivedExtendScalars_map_rightDerivedLowerStarProjectionMap
    (M : _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology Z) (ModuleCat.{u + 1} Λ)))
    (L : _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology Y) (ModuleCat.{u + 1} Λ))) :
    (derivedExtendScalars hρ ha Y).map
        (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) g).app M).app L) ≫
      (derivedExtendScalarsLowerStarMap hρ ha g).app
        (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj M).obj
          ((L((g)^*[ModuleCat.{u + 1} Λ])).obj L)) ≫
        (R((g)_*[ModuleCat.{u + 1} Λ'])).map
          ((derivedExtendScalarsDerivedTensorIso hρ ha Z M _).hom ≫
            ((derivedTensor (ModuleCat.{u + 1} Λ') Z).obj _).map
              ((derivedExtendScalarsPullbackMap hρ ha g).app L)) =
      (derivedExtendScalarsDerivedTensorIso hρ ha Y _ L).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ') Y).map
          ((derivedExtendScalarsLowerStarMap hρ ha g).app M)).app _ ≫
          ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ') g).app _).app _ := by
  rw [derivedExtendScalarsLowerStarMap_eq, derivedExtendScalarsPullbackMap_eq,
    derivedExtendScalarsDerivedTensorIso_hom_eq, derivedExtendScalarsDerivedTensorIso_hom_eq]
  -- restated with the instances of this file, which the kernel then compares cheaply
  have H : Adjunction.ComparisonCompatible (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g)
      (leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g)
      (leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ') g)
      (asIso (sheafExtendScalars ρ Z).leftDerivedTensorComparison)
      (asIso (sheafExtendScalars ρ Y).leftDerivedTensorComparison) :=
    comparisonCompatible_leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g
  -- the derived categories here are built on the shortcut instance
  -- `ModuleCat.isGrothendieckAbelian_of_commRing`, which instance search does not find
  exact map_rightDerivedLowerStarProjectionMap_comp_mateEquiv
    (iA := ModuleCat.isGrothendieckAbelian_of_commRing Λ)
    (iB := ModuleCat.isGrothendieckAbelian_of_commRing Λ') _ _ g H M L

end LowerStar

end Etale

end AlgebraicGeometry
