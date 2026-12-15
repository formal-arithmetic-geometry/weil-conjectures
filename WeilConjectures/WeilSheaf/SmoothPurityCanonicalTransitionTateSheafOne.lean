/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistRootsOfUnityPow
public import WeilConjectures.TateTwist.FiniteRootsOfUnityExtendScalars
public import WeilConjectures.TateTwist.FiniteRootsOfUnityPow
public import WeilConjectures.TateTwist.IntegralReductionTransitionFree
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionTateSheafMonoidal

/-!
# The Tate twist step for `𝒪_{E,X}(1)`

Let `Λ_m = 𝒪_E ⧸ ℓᵐ`, `Φ_m` the comparison `finiteCoefficientModEquivalence` and
`N_m : Φ_m(Λ_m ⊗ 𝒪_{E,X}(1)) ≅ ν^*(Λ_{m,X}(1))`
(`finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso`). This file proves the
hypothesis `h₁` of `etaleReductionTateTwistObjectCompatible_of_tateTwistOne`
(`sheafTransitionTranspose_integralTateTwistOne`), hence the unshifted Tate twist step
`etaleReductionTateTwistObjectCompatible`.

Both sides are maps out of `Λ_n ⊗_{Λ_{n+1}} Φ_{n+1}(Λ_{n+1} ⊗ 𝒪_{E,X}(1))`, whose transposes are
maps out of `Φ_{n+1}(Λ_{n+1} ⊗ μ_{ℓⁿ⁺¹})`, determined by their values on the generators
`μ_{ℓⁿ⁺¹}` (`finiteCoefficientModEquivalence_free_hom_ext`). On the generators:

* the transition of extensions of scalars is the power map `ζ ↦ ζ^ℓ`
  (`unit_app_comp_map_homEquiv_sheafTransitionTranspose_integralTateTwistOne`);
* `N_m` is `μ_{ℓᵐ} ≅ ν^* μ_{ℓᵐ}` followed by the generators of `ν^*(Λ_m ⊗ μ_{ℓᵐ})`
  (`unit_app_comp_map_finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso`);
* the change of coefficients `Λ_n ⊗ Λ_{n+1,X}(1) ≅ Λ_{n,X}(1)` is `ν^*` of the étale power map
  (`unit_app_comp_map_homEquiv_extendScalarsTateSheafIso`);

and the two power maps agree under `ν^* μ ≅ μ`
(`rootsOfUnitySheafPow_comp_comparisonUpperStarRootsOfUnityIso_inv`).
-/

@[expose] public section

universe u

open CategoryTheory Category

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ) {k : Type u} [Field k]
  [NeZero (ℓ : k)]

/-- The identification `Φ(Λ_m ⊗ 𝒪_{E,X}(1)) ≅ ν^*(Λ_m ⊗ μ_{ℓᵐ})` on the generators
`μ_{ℓᵐ} ⟶ Λ_m ⊗ μ_{ℓᵐ}`: it is `μ_{ℓᵐ} ≅ ν^* μ_{ℓᵐ}` followed by the generators of
`ν^*(Λ_m ⊗ μ_{ℓᵐ})`. -/
lemma unit_app_comp_map_finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (m : ℕ) :
    (Mod.freeForgetAdjunction (condensedRingObj (Profinite.integersModPowRingObj ℓ E.val m)
        Y)).unit.app (rootsOfUnitySheaf Y (ℓ ^ m)) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val m))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val m)).functor.map
            (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val m f).inv ≫
          (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val m f).hom) =
      (comparisonUpperStarRootsOfUnityIso Y (ℓ ^ m) (pow_pos (Fact.out : ℓ.Prime).pos m)
          (isUnit_natCast_pow_of_neZero ℓ m f)).inv ≫
        ν^*(Y)[Ab.{u + 1}].map (eqToHom (congrArg Y.rootsOfUnitySheaf
          (ringChar_integersModPowCoeff.{u} ℓ E.val m).symm)) ≫
        (Mod.freeForgetAdjunction (condensedRingObj
          (Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E.val m)) Y)).unit.app
          (ν^*(Y)[Ab.{u + 1}].obj
            (Y.rootsOfUnitySheaf (ringChar (integersModPowCoeff.{u} ℓ E.val m)))) ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val m))
          Ab.{u + 1})).map
          ((comparisonUpperStarFreeIso (PadicAlgCl.integersModPow ℓ E.val m) Y).hom.app
            (Y.rootsOfUnitySheaf (ringChar (integersModPowCoeff.{u} ℓ E.val m)))) := by
  simp only [finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso,
    finiteCoefficientModEquivalenceFreeRootsOfUnityIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have nat := unit_app_comp_map_comparisonUpperStarFreeIso_hom_app_naturality
    (PadicAlgCl.integersModPow ℓ E.val m) Y
    (eqToHom (congrArg Y.rootsOfUnitySheaf (ringChar_integersModPowCoeff.{u} ℓ E.val m).symm))
  have step : (Mod.freeForgetAdjunction (condensedRingObj
        (Profinite.integersModPowRingObj ℓ E.val m) Y)).unit.app (rootsOfUnitySheaf Y (ℓ ^ m)) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val m))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val m)).functor.map
          ((Mod.freeFunctor (condensedRingObj (Profinite.continuousMapRingObj
            (PadicAlgCl.integersModPow ℓ E.val m)) Y)).map
            (comparisonUpperStarRootsOfUnityIso Y (ℓ ^ m) (pow_pos (Fact.out : ℓ.Prime).pos m)
              (isUnit_natCast_pow_of_neZero ℓ m f)).symm.hom)) =
      (comparisonUpperStarRootsOfUnityIso Y (ℓ ^ m) (pow_pos (Fact.out : ℓ.Prime).pos m)
          (isUnit_natCast_pow_of_neZero ℓ m f)).inv ≫
        (Mod.freeForgetAdjunction (condensedRingObj
          (Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E.val m)) Y)).unit.app
          (ν^*(Y)[Ab.{u + 1}].obj (Y.rootsOfUnitySheaf (ℓ ^ m))) :=
    ((Mod.freeForgetAdjunction _).unit.naturality _).symm
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, step,
    Category.assoc, Category.assoc]
  exact congrArg (fun g ↦ (comparisonUpperStarRootsOfUnityIso Y (ℓ ^ m)
    (pow_pos (Fact.out : ℓ.Prime).pos m) (isUnit_natCast_pow_of_neZero ℓ m f)).inv ≫ g) nat

/-- The transposed sheaf transition of `𝒪_{E,X}(1)`, read through the identifications with
`ν^*(Λ_m ⊗ μ_{ℓᵐ})`, on the generators `μ_{ℓⁿ⁺¹}`: it is the power map `μ_{ℓⁿ⁺¹} ⟶ μ_{ℓⁿ}`
followed by the generators of `Λ_n ⊗ μ_{ℓⁿ}`. -/
lemma unit_app_comp_map_homEquiv_sheafTransitionTranspose_integralTateTwistOne {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (n : ℕ) :
    (Mod.freeForgetAdjunction (condensedRingObj (Profinite.integersModPowRingObj ℓ E.val (n + 1))
        Y)).unit.app (rootsOfUnitySheaf Y (ℓ ^ (n + 1))) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val (n + 1)))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val (n + 1) f).inv ≫
          (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology Y)
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).homEquiv _ _
            (sheafTransitionTranspose ℓ E Y n (integralTateTwistOne Y ℓ E.val) ≫
              (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val n
                f).hom)) =
      (eqToHom (congrArg (rootsOfUnitySheaf Y) (pow_succ' ℓ n)) ≫
        rootsOfUnitySheafPow Y (ℓ ^ n) ℓ) ≫
        (Mod.freeForgetAdjunction (condensedRingObj (Profinite.integersModPowRingObj ℓ E.val n)
          Y)).unit.app (rootsOfUnitySheaf Y (ℓ ^ n)) ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          Ab.{u + 1})).map
          ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val n)).functor.map
              (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val n f).inv ≫
            (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val n
              f).hom) := by
  have tri : ∀ {A W V} (a : A ⟶ (Sheaf.restrictScalars (Scheme.ProEt.topology Y)
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).obj W) (b : W ⟶ V),
      (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology Y)
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).homEquiv _ _
        ((Sheaf.extendScalars (Scheme.ProEt.topology Y)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map a ≫
          (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology Y)
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).counit.app W ≫ b) =
        a ≫ (Sheaf.restrictScalars (Scheme.ProEt.topology Y)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map b := by
    intro A W V a b
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_unit, Adjunction.right_triangle_components, Category.id_comp]
  rw [sheafTransitionTranspose, Category.assoc, tri]
  have hD := unit_app_comp_extendScalarsIntegralTateTwistOneIntegersModPowIso_inv_comp ℓ E.val n f
  have hc : (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val (n + 1)))
      Ab.{u + 1})).map ((finiteCoefficientModEquivalenceComapIso Y
        (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app
        ((Mod.extendScalars (integersModPowReduction Y ℓ E.val n)).obj
          (integralTateTwistOne Y ℓ E.val))) = 𝟙 _ :=
    by
    unfold finiteCoefficientModEquivalenceComapIso
    exact Sheaf.sheafCompose_map_isoOfSheafComposeForget₂_hom_app (J := Scheme.ProEt.topology Y)
      (Λ := integersModPowCoeff.{u} ℓ E.val (n + 1)) _ _ _
  simp only [Mod.comp_hom', Category.assoc] at hD
  simp only [Functor.map_comp, Category.assoc, hc]
  erw [Category.id_comp]
  have key : (Mod.freeForgetAdjunction (condensedRingObj
        (Profinite.integersModPowRingObj ℓ E.val (n + 1)) Y)).unit.app
        (rootsOfUnitySheaf Y (ℓ ^ (n + 1))) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val (n + 1)))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
          (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val (n + 1) f).inv) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val (n + 1)))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
          ((Mod.extendScalarsTransition _ _ _
            (integersModPowReduction_comp_integersModPowTransition Y ℓ E.val n)).app
            (integralTateTwistOne Y ℓ E.val))) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val n)).functor.map
          (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val n f).hom) =
      eqToHom (congrArg (rootsOfUnitySheaf Y) (pow_succ' ℓ n)) ≫
        rootsOfUnitySheafPow Y (ℓ ^ n) ℓ ≫
        (Mod.freeForgetAdjunction (condensedRingObj (Profinite.integersModPowRingObj ℓ E.val n)
          Y)).unit.app (rootsOfUnitySheaf Y (ℓ ^ n)) := by
    rw [← Category.assoc (eqToHom _)]
    exact hD
  have split : (sheafCompose _
      (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val (n + 1)))
        Ab.{u + 1})).map ((Sheaf.restrictScalars (Scheme.ProEt.topology Y)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val n f).hom) =
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val n)).functor.map
          (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val n f).hom) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val n)).functor.map
          (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val n f).inv) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          Ab.{u + 1})).map
        (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val n f).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  rw [split]
  have k₂ := congrArg (fun x ↦ x ≫
    (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
        Ab.{u + 1})).map
      ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val n)).functor.map
        (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val n f).inv) ≫
    (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
        Ab.{u + 1})).map
      (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val n f).hom) key
  simp only [Category.assoc] at k₂
  exact k₂

lemma ringChar_integersModPowCoeff_succ (n : ℕ) :
    ringChar (integersModPowCoeff.{u} ℓ E.val (n + 1)) =
      ringChar (integersModPowCoeff.{u} ℓ E.val n) * ℓ := by
  rw [ringChar_integersModPowCoeff, ringChar_integersModPowCoeff, pow_succ]

/-- The change of coefficients `Λ_n ⊗ ν^*(Λ_{n+1} ⊗ μ_{ℓⁿ⁺¹}) ≅ ν^*(Λ_n ⊗ μ_{ℓⁿ})`, read through
`Φ(Λ_{n+1} ⊗ 𝒪_{E,X}(1)) ≅ ν^*(Λ_{n+1} ⊗ μ_{ℓⁿ⁺¹})`, on the generators `μ_{ℓⁿ⁺¹}`: it is
`ν^*` of the étale power map followed by the generators of `ν^*(Λ_n ⊗ μ_{ℓⁿ})`. -/
lemma unit_app_comp_map_homEquiv_extendScalarsTateSheafIso {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Y]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Y] :
    (Mod.freeForgetAdjunction (condensedRingObj (Profinite.integersModPowRingObj ℓ E.val (n + 1))
        Y)).unit.app (rootsOfUnitySheaf Y (ℓ ^ (n + 1))) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val (n + 1)))
          Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val (n + 1) f).inv ≫
          (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology Y)
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).homEquiv _ _
            ((Sheaf.extendScalars (Scheme.ProEt.topology Y)
              (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
              (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val (n + 1)
                f).hom ≫
            (comparisonUpperStarCompExtendScalarsIso
              (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) Y).hom.app
              (Etale.tateSheaf (integersModPowCoeff.{u} ℓ E.val (n + 1)) Y) ≫
            ν^*(Y)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)].map
              (Etale.sheafExtendScalarsTateSheafIso
                (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) Y).hom)) =
      (comparisonUpperStarRootsOfUnityIso Y (ℓ ^ (n + 1))
          (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
          (isUnit_natCast_pow_of_neZero ℓ (n + 1) f)).inv ≫
        ν^*(Y)[Ab.{u + 1}].map (eqToHom (congrArg Y.rootsOfUnitySheaf
          (ringChar_integersModPowCoeff.{u} ℓ E.val (n + 1)).symm)) ≫
        ν^*(Y)[Ab.{u + 1}].map (Y.rootsOfUnityPow _ ℓ _ (ringChar_integersModPowCoeff_succ ℓ E n)) ≫
        (Mod.freeForgetAdjunction (condensedRingObj
          (Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E.val n)) Y)).unit.app
          (ν^*(Y)[Ab.{u + 1}].obj
            (Y.rootsOfUnitySheaf (ringChar (integersModPowCoeff.{u} ℓ E.val n)))) ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          Ab.{u + 1})).map
          ((comparisonUpperStarFreeIso (PadicAlgCl.integersModPow ℓ E.val n) Y).hom.app
            (Y.rootsOfUnitySheaf (ringChar (integersModPowCoeff.{u} ℓ E.val n)))) := by
  have hG := unit_app_comp_map_finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso
    ℓ E f (n + 1)
  have hC := unit_app_comp_map_comparisonUpperStarFreeIso_hom_app_comp_extendScalars Y
    (T := PadicAlgCl.integersModPow ℓ E.val (n + 1)) (T' := PadicAlgCl.integersModPow ℓ E.val n)
    (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)
    (Y.rootsOfUnitySheaf (ringChar (integersModPowCoeff.{u} ℓ E.val (n + 1))))
  have hN := unit_app_comp_map_comparisonUpperStarFreeIso_hom_app_naturality
    (PadicAlgCl.integersModPow ℓ E.val n) Y
    (Y.rootsOfUnityPow _ ℓ _ (ringChar_integersModPowCoeff_succ ℓ E n))
  rw [Etale.sheafExtendScalarsTateSheafIso_hom_eq _ _ _ ℓ _ rfl rfl
    (ringChar_integersModPowCoeff_succ ℓ E n), Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_unit]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp] at hG hC hN ⊢
  unfold Etale.tateSheaf
  rw [reassoc_of% hG, reassoc_of% hC]
  exact congrArg (fun g ↦ _ ≫ _ ≫ g) hN

/-- **The Tate twist step for `𝒪_{E,X}(1)`**: the transposed sheaf transition of `𝒪_{E,X}(1)`,
read through `Φ_m(Λ_m ⊗ 𝒪_{E,X}(1)) ≅ ν^*(Λ_{m,X}(1))`, is `Λ_n ⊗ ν^* ≅ ν^*(Λ_n ⊗ -)` followed
by `ν^*` of the change of coefficients `Λ_n ⊗ Λ_{n+1,X}(1) ≅ Λ_{n,X}(1)`. This is the hypothesis
`h₁` of `etaleReductionTateTwistObjectCompatible_of_tateTwistOne`. -/
theorem sheafTransitionTranspose_integralTateTwistOne [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k))) (n : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    sheafTransitionTranspose ℓ E X.left n (integralTateTwistOne X.left ℓ E.val) ≫
        (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val n
          X.hom).hom =
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
        (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val (n + 1)
          X.hom).hom ≫
      (comparisonUpperStarCompExtendScalarsIso
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom.app
        (Etale.tateSheaf (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left) ≫
      ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)].map
        (Etale.sheafExtendScalarsTateSheafIso
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  apply ((Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X.left)
    (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).homEquiv _ _).injective
  refine (cancel_epi ((finiteCoefficientModEquivalence X.left
    (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
      (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E.val (n + 1) X.hom).inv)).1 ?_
  apply finiteCoefficientModEquivalence_free_hom_ext
  rw [unit_app_comp_map_homEquiv_sheafTransitionTranspose_integralTateTwistOne,
    unit_app_comp_map_homEquiv_extendScalarsTateSheafIso,
    unit_app_comp_map_finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso]
  have hp := rootsOfUnitySheafPow_comp_comparisonUpperStarRootsOfUnityIso_inv X.left (ℓ ^ n)
    _ (ℓ ^ (n + 1)) _ ℓ (ringChar_integersModPowCoeff.{u} ℓ E.val n).symm
    (ringChar_integersModPowCoeff.{u} ℓ E.val (n + 1)).symm
    (ringChar_integersModPowCoeff_succ ℓ E n) (pow_succ' ℓ n)
    (pow_pos (Fact.out : ℓ.Prime).pos n) (isUnit_natCast_pow_of_neZero ℓ n X.hom)
    (pow_pos (Fact.out : ℓ.Prime).pos (n + 1)) (isUnit_natCast_pow_of_neZero ℓ (n + 1) X.hom)
  simp only [Category.assoc] at hp ⊢
  rw [reassoc_of% hp]

/-- **The unshifted Tate twist step**: `EtaleReductionTateTwistObjectCompatible` holds for every
`d ∈ ℕ`. -/
theorem etaleReductionTateTwistObjectCompatible [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (d : ℕ) (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (n : ℕ) :
    EtaleReductionTateTwistObjectCompatible ℓ E d X n :=
  etaleReductionTateTwistObjectCompatible_of_tateTwistOne ℓ E d X n
    (sheafTransitionTranspose_integralTateTwistOne ℓ E X n)

end AlgebraicGeometry.ProEtale.CondensedRing
