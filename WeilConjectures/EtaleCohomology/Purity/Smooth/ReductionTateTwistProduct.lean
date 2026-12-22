/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorLeftDerived
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwist

/-!
# The Tate twists under the reduction of coefficients and their products

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings of positive characteristics with
principal kernel and `Ψ = L(Λ' ⊗_Λ -)` the derived extension of scalars. On a scheme `X` on which
the characteristics are invertible, the identifications `Ψ Λ_X(m) ≅ Λ'_X(m)`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`) are
`Ψ Λ_X(m) ≅ Ψ(Λ_X(m)[0]) ≅ (Λ' ⊗_Λ Λ_X(m))[0] ≅ Λ'_X(m)[0] ≅ Λ'_X(m)`.

Each step is compatible with the products of the Tate twists: the Tate twists are the Tate sheaves
placed in degree zero compatibly with the products
(`AlgebraicGeometry.Etale.tateTwistObjectAddIso_hom_comp_tateTwistObjectIsoSingleFunctor_hom`), the
flat computation of `Ψ` is compatible with the tensor comparisons
(`AlgebraicGeometry.Etale.singleFunctorObjTensorIso_leftDerived`), and so is the extension of
scalars of the Tate sheaves
(`map_tateTwistSheafAddIso_hom_comp_sheafExtendScalarsTateTwistSheafIso_hom`).
Hence `Ψ Λ_X(m) ≅ Λ'_X(m)` is compatible with the products, along the tensor comparison of `Ψ`
(`AlgebraicGeometry.Etale.leftDerived_map_tateTwistObjectAddIso_hom_comp`).

## Implementation details

In `AlgebraicGeometry.Etale.leftDerived_map_tateTwistObjectAddIso_hom_comp` the identifications
are written out, so that the kernel does not unfold
`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

attribute [local instance high] SymmetricCategory.toBraidedCategory

namespace AlgebraicGeometry.Etale

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'}
  (hρ : Function.Surjective ρ) {a : Λ} (ha : RingHom.ker ρ = Ideal.span {a})
  (X : Scheme.{u}) [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X]

/-- **The reduction of the Tate twists is compatible with their products**, written with the left
derived functor `L(Λ' ⊗_Λ -)`: the identifications
`L(Λ' ⊗_Λ -) Λ_X(n) ≅ L(Λ' ⊗_Λ -)(Λ_X(n)[0]) ≅ (Λ' ⊗_Λ Λ_X(n))[0] ≅ Λ'_X(n)[0] ≅ Λ'_X(n)` carry
`Λ_X(m) ⊗ᴸ Λ_X(m') ≅ Λ_X(m + m')` to `Λ'_X(m) ⊗ᴸ Λ'_X(m') ≅ Λ'_X(m + m')`, along the tensor
comparison of the left derived functor. -/
theorem leftDerived_map_tateTwistObjectAddIso_hom_comp (m m' : ℤ) :
    have := preservesKFlatQuasiIso_extendScalars hρ ha X
    (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctor.map
        (tateTwistObjectAddIso Λ X m m').hom ≫
        (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctor.map
          (tateTwistObjectIsoSingleFunctor Λ X (m + m')).hom ≫
        ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
          (flat_tateTwistSheaf Λ X (m + m'))).hom ≫
        (DerivedCategory.singleFunctor _ 0).map
          (sheafExtendScalarsTateTwistSheafIso ρ X (m + m')).hom ≫
        (tateTwistObjectIsoSingleFunctor Λ' X (m + m')).inv =
      (((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedTensorComparison.app
          (tateTwistObject Λ X m)).app (tateTwistObject Λ X m')) ≫
        (((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctor.map
            (tateTwistObjectIsoSingleFunctor Λ X m).hom ≫
          ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
            (flat_tateTwistSheaf Λ X m)).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (sheafExtendScalarsTateTwistSheafIso ρ X m).hom ≫
          (tateTwistObjectIsoSingleFunctor Λ' X m).inv) ⊗ₘ
        ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctor.map
            (tateTwistObjectIsoSingleFunctor Λ X m').hom ≫
          ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
            (flat_tateTwistSheaf Λ X m')).hom ≫
          (DerivedCategory.singleFunctor _ 0).map (sheafExtendScalarsTateTwistSheafIso ρ X m').hom ≫
          (tateTwistObjectIsoSingleFunctor Λ' X m').inv)) ≫
        (tateTwistObjectAddIso Λ' X m m').hom := by
  intro
  rw [← Functor.map_comp_assoc, tateTwistObjectAddIso_hom_comp_tateTwistObjectIsoSingleFunctor_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_hom_naturality_assoc _ _
    (ObjectProperty.prop_tensor (flat_tateTwistSheaf Λ X m) (flat_tateTwistSheaf Λ X m'))]
  have hb := singleFunctorObjTensorIso_leftDerived (Sheaf.extendScalars X.smallEtaleTopology ρ)
    (flat_tateTwistSheaf Λ X m) (flat_tateTwistSheaf Λ X m')
  have hb' := hb =≫ (DerivedCategory.singleFunctor _ 0).map
    (Functor.Monoidal.μIso (Sheaf.extendScalars X.smallEtaleTopology ρ) (tateTwistSheaf Λ X m)
      (tateTwistSheaf Λ X m')).hom
  rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.Monoidal.μIso_inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id] at hb'
  slice_lhs 2 3 => rw [hb']
  simp only [Category.assoc]
  have hκ := map_tateTwistSheafAddIso_hom_comp_sheafExtendScalarsTateTwistSheafIso_hom ρ X m m'
  have hκ' : (Functor.Monoidal.μIso (Sheaf.extendScalars X.smallEtaleTopology ρ)
      (tateTwistSheaf Λ X m)
      (tateTwistSheaf Λ X m')).hom ≫
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).map (tateTwistSheafAddIso Λ X m m').hom ≫
        (sheafExtendScalarsTateTwistSheafIso ρ X (m + m')).hom) =
      ((sheafExtendScalarsTateTwistSheafIso ρ X m).hom ⊗ₘ
        (sheafExtendScalarsTateTwistSheafIso ρ X m').hom) ≫
        (tateTwistSheafAddIso Λ' X m m').hom := by
    rw [hκ, ← Functor.Monoidal.μIso_inv, Iso.hom_inv_id_assoc]
  have e₂ : (DerivedCategory.singleFunctor _ 0).map
      (Functor.Monoidal.μIso (Sheaf.extendScalars X.smallEtaleTopology ρ) (tateTwistSheaf Λ X m)
        (tateTwistSheaf Λ X m')).hom ≫ (DerivedCategory.singleFunctor _ 0).map
          ((Sheaf.extendScalars X.smallEtaleTopology ρ).map (tateTwistSheafAddIso Λ X m m').hom) ≫
      (DerivedCategory.singleFunctor _ 0).map
        (sheafExtendScalarsTateTwistSheafIso ρ X (m + m')).hom ≫
        (tateTwistObjectIsoSingleFunctor Λ' X (m + m')).inv =
      (DerivedCategory.singleFunctor _ 0).map
        ((sheafExtendScalarsTateTwistSheafIso ρ X m).hom ⊗ₘ
          (sheafExtendScalarsTateTwistSheafIso ρ X m').hom) ≫
      (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafAddIso Λ' X m m').hom ≫
        (tateTwistObjectIsoSingleFunctor Λ' X (m + m')).inv := by
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hκ',
      Functor.map_comp_assoc]
  rw [e₂]
  have hι' := tateTwistObjectAddIso_hom_comp_tateTwistObjectIsoSingleFunctor_hom Λ' X m m'
  have hι'' : (singleFunctorObjTensorIso (tateTwistSheaf Λ' X m) (tateTwistSheaf Λ' X m')
      (flat_tateTwistSheaf Λ' X m)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (tateTwistSheafAddIso Λ' X m m').hom ≫
        (tateTwistObjectIsoSingleFunctor Λ' X (m + m')).inv =
      ((tateTwistObjectIsoSingleFunctor Λ' X m).inv ⊗ₘ
        (tateTwistObjectIsoSingleFunctor Λ' X m').inv) ≫
        (tateTwistObjectAddIso Λ' X m m').hom := by
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, hι', tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  have hn := singleFunctorObjTensorIso_hom_naturality
    (sheafExtendScalarsTateTwistSheafIso ρ X m).hom
    (sheafExtendScalarsTateTwistSheafIso ρ X m').hom
    (Functor.PreservesFlat.flat_obj (F := Sheaf.extendScalars X.smallEtaleTopology ρ)
      (flat_tateTwistSheaf Λ X m)) (flat_tateTwistSheaf Λ' X m)
  rw [← Category.assoc (singleFunctorObjTensorIso _ _ _).hom, ← hn, Category.assoc, hι'']
  have hcn := tensor_comparison_natural
    (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctor
    (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedTensorComparison
    (tateTwistObjectIsoSingleFunctor Λ X m).hom (tateTwistObjectIsoSingleFunctor Λ X m').hom
  rw [← Category.assoc ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctor.map _),
    ← hcn]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

end AlgebraicGeometry.Etale
