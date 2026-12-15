/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Conjugate
public import WeilConjectures.CategoryTheory.Sites.SheafComposePushforwardMonoidal
public import WeilConjectures.SixFunctors.ProEtale.Comparison.Monoidal
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientComparison

/-!
# The commutation of `ν^*` with the extension of scalars is monoidal

For a morphism of commutative rings `φ : Λ →+* Λ'` and a scheme `X`, the isomorphism
`ν^*(Λ' ⊗_Λ F) ≅ Λ' ⊗_Λ ν^* F` (`comparisonUpperStarCompExtendScalarsIso`) is compatible with the
monoidal structures of `ν^*` and of the extensions of scalars of étale and pro-étale sheaves
(`map_μIso_comp_comparisonUpperStarCompExtendScalarsIso_hom_app`,
`map_εIso_comp_comparisonUpperStarCompExtendScalarsIso_hom_app`): its inverse is the conjugate of
the identification `ν_* ⋙ Res = Res ⋙ ν_*`, which is monoidal (`isMonoidal_conjugateEquiv_symm`).

## Implementation details

The statements use the structure maps `Functor.Monoidal.μIso` and `Functor.Monoidal.εIso` of the
strong monoidal functors: instance search finds another lax monoidal structure on the extension of
scalars of sheaves, through its definition as a sheafified composite, and a statement in terms of
`Functor.LaxMonoidal.μ` of a composite would use it.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') (X : Scheme.{u})

/-- The inverse of `ν^*(Λ' ⊗_Λ F) ≅ Λ' ⊗_Λ ν^* F` is the conjugate of the identification
`ν_* ⋙ Res = Res ⋙ ν_*`. -/
lemma comparisonUpperStarCompExtendScalarsIso_inv_eq :
    (comparisonUpperStarCompExtendScalarsIso φ X).inv =
      (conjugateEquiv ((comparisonAdjunction _ X).comp
          (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X) φ))
        ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology φ).comp
          (comparisonAdjunction _ X))).symm
        (comparisonLowerStarCompSheafComposeRestrictScalarsIso φ X).symm.hom :=
  rfl

/-- The identification `Res ⋙ ν_* = ν_* ⋙ Res` is monoidal. -/
private lemma isMonoidal_comparisonLowerStarCompSheafComposeRestrictScalarsIso_inv :
    NatTrans.IsMonoidal (comparisonLowerStarCompSheafComposeRestrictScalarsIso φ X).symm.hom :=
  have : NatTrans.IsMonoidal (comparisonLowerStarCompSheafComposeRestrictScalarsIso φ X).hom :=
    Functor.isMonoidal_sheafPushforwardContinuousCompSheafComposeIso_hom
      X.toProEt X.smallEtaleTopology (Scheme.ProEt.topology X)
      (ModuleCat.restrictScalars.{u + 1} φ)
  inferInstanceAs
    (NatTrans.IsMonoidal (comparisonLowerStarCompSheafComposeRestrictScalarsIso φ X).inv)

/-- `ν^*(Λ' ⊗_Λ F) ≅ Λ' ⊗_Λ ν^* F` is compatible with the tensor products. -/
lemma map_μIso_comp_comparisonUpperStarCompExtendScalarsIso_hom_app
    (P Q : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).map
        (Functor.Monoidal.μIso ν^*(X)[ModuleCat.{u + 1} Λ] P Q).hom ≫
      (comparisonUpperStarCompExtendScalarsIso φ X).hom.app (P ⊗ Q) =
    (Functor.Monoidal.μIso (Sheaf.extendScalars (Scheme.ProEt.topology X) φ) _ _).inv ≫
      ((comparisonUpperStarCompExtendScalarsIso φ X).hom.app P ⊗ₘ
        (comparisonUpperStarCompExtendScalarsIso φ X).hom.app Q) ≫
      (Functor.Monoidal.μIso ν^*(X)[ModuleCat.{u + 1} Λ'] _ _).hom ≫
      ν^*(X)[ModuleCat.{u + 1} Λ'].map
        (Functor.Monoidal.μIso (Sheaf.extendScalars X.smallEtaleTopology φ) P Q).hom := by
  have := isMonoidal_comparisonLowerStarCompSheafComposeRestrictScalarsIso_inv φ X
  have hm := (isMonoidal_conjugateEquiv_symm
    ((comparisonAdjunction _ X).comp (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X) φ))
    ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology φ).comp (comparisonAdjunction _ X))
    (comparisonLowerStarCompSheafComposeRestrictScalarsIso φ X).symm.hom).tensor P Q
  rw [← comparisonUpperStarCompExtendScalarsIso_inv_eq] at hm
  have hm₂ : (Functor.Monoidal.μIso ν^*(X)[ModuleCat.{u + 1} Λ'] _ _).hom ≫
      ν^*(X)[ModuleCat.{u + 1} Λ'].map
        (Functor.Monoidal.μIso (Sheaf.extendScalars X.smallEtaleTopology φ) P Q).hom ≫
      (comparisonUpperStarCompExtendScalarsIso φ X).inv.app (P ⊗ Q) =
      ((comparisonUpperStarCompExtendScalarsIso φ X).inv.app P ⊗ₘ
        (comparisonUpperStarCompExtendScalarsIso φ X).inv.app Q) ≫
      (Functor.Monoidal.μIso (Sheaf.extendScalars (Scheme.ProEt.topology X) φ) _ _).hom ≫
      (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).map
        (Functor.Monoidal.μIso ν^*(X)[ModuleCat.{u + 1} Λ] P Q).hom := by
    have e₁ : @Functor.LaxMonoidal.μ _ _ _ _ _ _ (Sheaf.extendScalars X.smallEtaleTopology φ ⋙
        ν^*(X)[ModuleCat.{u + 1} Λ']) (Functor.Monoidal.instComp _ _).toLaxMonoidal P Q =
        (Functor.Monoidal.μIso ν^*(X)[ModuleCat.{u + 1} Λ'] _ _).hom ≫
        ν^*(X)[ModuleCat.{u + 1} Λ'].map
          (Functor.Monoidal.μIso (Sheaf.extendScalars X.smallEtaleTopology φ) P Q).hom := rfl
    have e₂ : @Functor.LaxMonoidal.μ _ _ _ _ _ _ (ν^*(X)[ModuleCat.{u + 1} Λ] ⋙
        Sheaf.extendScalars (Scheme.ProEt.topology X) φ)
        (Functor.Monoidal.instComp _ _).toLaxMonoidal
        P Q =
        (Functor.Monoidal.μIso (Sheaf.extendScalars (Scheme.ProEt.topology X) φ) _ _).hom ≫
        (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).map
          (Functor.Monoidal.μIso ν^*(X)[ModuleCat.{u + 1} Λ] P Q).hom := rfl
    rw [e₁, e₂, Category.assoc] at hm
    exact hm
  have h₃ := congrArg (fun f ↦ ((comparisonUpperStarCompExtendScalarsIso φ X).hom.app P ⊗ₘ
    (comparisonUpperStarCompExtendScalarsIso φ X).hom.app Q) ≫ f ≫
      (comparisonUpperStarCompExtendScalarsIso φ X).hom.app (P ⊗ Q)) hm₂
  simp only [Category.assoc, Iso.inv_hom_id_app, tensorHom_comp_tensorHom_assoc,
    Iso.hom_inv_id_app] at h₃
  erw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp] at h₃
  rw [Iso.eq_inv_comp, ← h₃]

/-- `ν^*(Λ' ⊗_Λ F) ≅ Λ' ⊗_Λ ν^* F` is compatible with the units. -/
lemma map_εIso_comp_comparisonUpperStarCompExtendScalarsIso_hom_app :
    (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).map
        (Functor.Monoidal.εIso ν^*(X)[ModuleCat.{u + 1} Λ]).hom ≫
      (comparisonUpperStarCompExtendScalarsIso φ X).hom.app (𝟙_ _) =
    (Functor.Monoidal.εIso (Sheaf.extendScalars (Scheme.ProEt.topology X) φ)).inv ≫
      (Functor.Monoidal.εIso ν^*(X)[ModuleCat.{u + 1} Λ']).hom ≫
      ν^*(X)[ModuleCat.{u + 1} Λ'].map
        (Functor.Monoidal.εIso (Sheaf.extendScalars X.smallEtaleTopology φ)).hom := by
  have := isMonoidal_comparisonLowerStarCompSheafComposeRestrictScalarsIso_inv φ X
  have hm := (isMonoidal_conjugateEquiv_symm
    ((comparisonAdjunction _ X).comp (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X) φ))
    ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology φ).comp (comparisonAdjunction _ X))
    (comparisonLowerStarCompSheafComposeRestrictScalarsIso φ X).symm.hom).unit
  rw [← comparisonUpperStarCompExtendScalarsIso_inv_eq] at hm
  have e₁ : @Functor.LaxMonoidal.ε _ _ _ _ _ _ (Sheaf.extendScalars X.smallEtaleTopology φ ⋙
      ν^*(X)[ModuleCat.{u + 1} Λ']) (Functor.Monoidal.instComp _ _).toLaxMonoidal =
      (Functor.Monoidal.εIso ν^*(X)[ModuleCat.{u + 1} Λ']).hom ≫
      ν^*(X)[ModuleCat.{u + 1} Λ'].map
        (Functor.Monoidal.εIso (Sheaf.extendScalars X.smallEtaleTopology φ)).hom := rfl
  have e₂ : @Functor.LaxMonoidal.ε _ _ _ _ _ _ (ν^*(X)[ModuleCat.{u + 1} Λ] ⋙
      Sheaf.extendScalars (Scheme.ProEt.topology X) φ)
      (Functor.Monoidal.instComp _ _).toLaxMonoidal =
      (Functor.Monoidal.εIso (Sheaf.extendScalars (Scheme.ProEt.topology X) φ)).hom ≫
      (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).map
        (Functor.Monoidal.εIso ν^*(X)[ModuleCat.{u + 1} Λ]).hom := rfl
  rw [e₁, e₂, Category.assoc] at hm
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hm]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end AlgebraicGeometry.ProEtale
