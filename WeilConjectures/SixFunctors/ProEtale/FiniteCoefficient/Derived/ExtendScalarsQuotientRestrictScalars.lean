/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RestrictCoextendScalars
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.DerivedAdjunctionQh
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientComparison

/-!
# The commutation of `ν^*` with the derived extension of scalars, in restriction form

Let `φ : Λ →+* Λ'` be a surjective morphism of rings with principal kernel, `Ψ` the derived
extensions of scalars along `φ` of étale and pro-étale sheaves, left adjoint to the restrictions
of scalars `Res`. The commutation `χ : ν^* Ψ ≅ Ψ ν^*`
(`ProEtale.comparisonUpperStarDerivedExtendScalarsIso`) is the mate, under `Ψ ⊣ Res`, of the
commutation `Res ν^* ≅ ν^* Res` of the exact functors `ν^*` and `Res`. This is the form in which
`χ` is used to compute with the base change map of `Rν_*`.

## Main results

- `AlgebraicGeometry.ProEtale.restrictScalarsCompComparisonUpperStar`: the comparison
  `Res ν^* ⟶ ν^* Res`, an isomorphism (`ProEtale.isIso_restrictScalarsCompComparisonUpperStar`).
- `AlgebraicGeometry.ProEtale.derivedRestrictScalarsCompComparisonUpperStarIso`: its derived form.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory Abelian

open scoped CategoryTheory.Functor

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- The small étale site of a scheme is essentially small. -/
local instance (X : Scheme.{u}) : EssentiallySmall.{u + 1} X.Etale :=
  have : LocallySmall.{u + 1} X.Etale :=
    @locallySmall_of_univLE X.Etale _ (@univLE_of_max.{u, u + 1} UnivLE.self)
  essentiallySmall_of_small_of_locallySmall _

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') (X : Scheme.{u})

/-- The comparison `Res ν^* ⟶ ν^* Res` of the restriction of scalars along `φ` with `ν^*`: the
mate, under the extension–restriction adjunctions, of the commutation
`ν^*(Λ' ⊗_Λ F) ≅ Λ' ⊗_Λ ν^* F` (`comparisonUpperStarCompExtendScalarsIso`). -/
noncomputable def restrictScalarsCompComparisonUpperStar :
    Sheaf.restrictScalars X.smallEtaleTopology φ ⋙ ν^*(X)[ModuleCat.{u + 1} Λ] ⟶
      ν^*(X)[ModuleCat.{u + 1} Λ'] ⋙ Sheaf.restrictScalars (Scheme.ProEt.topology X) φ :=
  mateEquiv (Sheaf.extendScalarsAdjunction X.smallEtaleTopology φ)
    (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X) φ)
    (comparisonUpperStarCompExtendScalarsIso φ X).hom

/-- The mate under the adjunctions `ν^* ⊣ ν_*` of `restrictScalarsCompComparisonUpperStar` is the
identity of `ν_* Res = Res ν_*`. -/
lemma mateEquiv_comparisonAdjunction_restrictScalarsCompComparisonUpperStar :
    (mateEquiv (comparisonAdjunction (ModuleCat.{u + 1} Λ') X)
      (comparisonAdjunction (ModuleCat.{u + 1} Λ) X)
      (restrictScalarsCompComparisonUpperStar φ X)) = 𝟙 _ := by
  rw [restrictScalarsCompComparisonUpperStar, iterated_mateEquiv_conjugateEquiv]
  exact Equiv.apply_symm_apply _ _

/-- The mate, under the restriction–coextension adjunctions, of the identity of `ν_* Res = Res ν_*`
is the identity of `ν_* Coext = Coext ν_*`: all four functors are computed sectionwise, and this is
a triangle identity of `Res ⊣ Coext` on modules. -/
lemma mateEquiv_restrictCoextendScalarsAdj_id :
    (mateEquiv (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology X) φ)
      (Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology φ)
      (TwoSquare.mk (ν_*(X)[ModuleCat.{u + 1} Λ'])
        (Sheaf.restrictScalars (Scheme.ProEt.topology X) φ)
        (Sheaf.restrictScalars X.smallEtaleTopology φ) (ν_*(X)[ModuleCat.{u + 1} Λ])
        (𝟙 _))) = 𝟙 _ := by
  ext M : 2
  apply (fullyFaithfulSheafToPresheaf _ _).map_injective
  ext U : 2
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, mateEquiv_apply, Functor.whiskerRight_id',
    Functor.whiskerLeft_id', Category.id_comp, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.comp_id, ObjectProperty.ι_map,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    sheafCompose_map_hom, NatTrans.id_app,
    Sheaf.restrictCoextendScalarsAdj_unit_app_hom_app]
  erw [Category.id_comp]
  exact (ModuleCat.restrictCoextendScalarsAdj φ).right_triangle_components _

/-- **The comparison `Res ν^* ⟶ ν^* Res` is an isomorphism**: by the calculus of iterated mates,
it is conjugate to the mate of the identity of `ν_* Res = Res ν_*` under the
restriction–coextension adjunctions, the identity of `ν_* Coext = Coext ν_*`
(`mateEquiv_restrictCoextendScalarsAdj_id`). -/
instance isIso_restrictScalarsCompComparisonUpperStar :
    IsIso (restrictScalarsCompComparisonUpperStar φ X) := by
  have h := iterated_mateEquiv_conjugateEquiv (comparisonAdjunction (ModuleCat.{u + 1} Λ') X)
    (comparisonAdjunction (ModuleCat.{u + 1} Λ) X)
    (Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology φ)
    (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology X) φ)
    (restrictScalarsCompComparisonUpperStar φ X)
  have h₁ : mateEquiv (comparisonAdjunction (ModuleCat.{u + 1} Λ') X)
      (comparisonAdjunction (ModuleCat.{u + 1} Λ) X) (restrictScalarsCompComparisonUpperStar φ X) =
        TwoSquare.mk (ν_*(X)[ModuleCat.{u + 1} Λ'])
          (Sheaf.restrictScalars (Scheme.ProEt.topology X) φ)
          (Sheaf.restrictScalars X.smallEtaleTopology φ) (ν_*(X)[ModuleCat.{u + 1} Λ]) (𝟙 _) :=
    mateEquiv_comparisonAdjunction_restrictScalarsCompComparisonUpperStar φ X
  rw [h₁, mateEquiv_restrictCoextendScalarsAdj_id] at h
  have : IsIso (conjugateEquiv
      ((comparisonAdjunction (ModuleCat.{u + 1} Λ') X).comp
        (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology X) φ))
      ((Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology φ).comp
        (comparisonAdjunction (ModuleCat.{u + 1} Λ) X))
      (restrictScalarsCompComparisonUpperStar φ X)) := by
    rw [← h]
    infer_instance
  have := conjugateEquiv_symm_iso
    ((comparisonAdjunction (ModuleCat.{u + 1} Λ') X).comp
      (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology X) φ))
    ((Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology φ).comp
      (comparisonAdjunction (ModuleCat.{u + 1} Λ) X))
    (conjugateEquiv
      ((comparisonAdjunction (ModuleCat.{u + 1} Λ') X).comp
        (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology X) φ))
      ((Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology φ).comp
        (comparisonAdjunction (ModuleCat.{u + 1} Λ) X))
      (restrictScalarsCompComparisonUpperStar φ X))
  rwa [Equiv.symm_apply_apply] at this

/-- The commutation `Res ν^* ≅ ν^* Res` of the exact functors `ν^*` and `Res`, on derived
categories (`restrictScalarsCompComparisonUpperStar`). -/
noncomputable def derivedRestrictScalarsCompComparisonUpperStarIso :
    Sheaf.derivedRestrictScalars X.smallEtaleTopology φ ⋙ D(ν^*(X)[ModuleCat.{u + 1} Λ]) ≅
      D(ν^*(X)[ModuleCat.{u + 1} Λ']) ⋙ Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X) φ :=
  Functor.mapDerivedCategorySquareIso (asIso (restrictScalarsCompComparisonUpperStar φ X))

end AlgebraicGeometry.ProEtale
