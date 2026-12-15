/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.TateSheafPowChangeMapMonoidal
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionTateSheaf
public import WeilConjectures.Tactic.ExactByKernel
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientComparisonMonoidal

/-!
# The Tate twist step on sheaves, by induction on the twist

Let `Λ_m = 𝒪_E ⧸ ℓᵐ`, `T_d = 𝒪_{E,X}(d)`, `Φ_m` the finite-coefficient comparison
`finiteCoefficientModEquivalence`, `N_m(d) : Φ_m(Λ_m ⊗ T_d) ≅ ν^*(Λ_{m,X}(1)^{⊗ d})`
(`finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso`) and `ψ : Λ_{n+1} → Λ_n`.
The unshifted Tate twist step was reduced to a statement about sheaves
(`etaleReductionTateTwistObjectCompatible_of_sheaf`): the sheaf transition
`Φ_{n+1}(Λ_{n+1} ⊗ T_d) ⟶ Res Φ_n(Λ_n ⊗ T_d)`, read through `N`, is `ν^*` of the change of
coefficients `Etale.tateSheafPowChangeMap`. This file reduces that statement, for all `d`, to
statements about `d = 0` and `d = 1` and to monoidality statements:

* `sheafTransition_eq_of_transpose`: the sheaf statement for `d` follows from its transpose under
  `Λ_n ⊗_{Λ_{n+1}} - ⊣ Res`: the transposed transition `σ_T : Λ_n ⊗ Φ_{n+1}(Λ_{n+1} ⊗ T) ⟶
  Φ_n(Λ_n ⊗ T)`, read through `N`, is `Λ_n ⊗ ν^* ≅ ν^*(Λ_n ⊗ -)`
  (`comparisonUpperStarCompExtendScalarsIso`) followed by `ν^*` of
  `Λ_n ⊗ Λ_{n+1,X}(1)^{⊗ d} ≅ Λ_{n,X}(1)^{⊗ d}` (`Etale.sheafExtendScalarsTateSheafPowIso`). The
  restriction comparison `Res ν^* ⟶ ν^* Res` disappears, being the mate of the latter;
* `sheafTransitionTranspose_of_monoidal`: the transposed statement holds for all `d` if it holds for
  `𝒪_{E,X}(1)` and if `σ` is monoidal (for the tensor structures of `Φ`), since
  `comparisonUpperStarCompExtendScalarsIso` is monoidal
  (`map_μIso_comp_comparisonUpperStarCompExtendScalarsIso_hom_app`): all the identifications
  involved are built from their values on `𝒪_{E,X}(1)` by the monoidal structures
  (`Etale.sheafExtendScalarsTateSheafPowIso_succ`);
* `sheafTransition_eq_of_monoidal`: hence the sheaf statement for all `d`, and
  `etaleReductionTateTwistObjectCompatible_of_monoidal`: hence the unshifted Tate twist step.

The family `σ` is a variable linked to its definition by `hσ`, so that the induction does not
unfold it.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

section

variable {ℰ₁ ℰ₀ 𝒮₁ 𝒮₀ : Type*} [Category ℰ₁] [Category ℰ₀] [Category 𝒮₁] [Category 𝒮₀]

/-- The transposition behind `sheafTransition_eq_of_transpose`: if the transpose of `τ` under
`Ep ⊣ rs`, read through `N₀` and `N₁`, is `κ` followed by `ν₀ c`, then `τ`, read through `N₀`, `N₁`
and the mate `r` of `κ`, is `ν₁` of the transpose of `c` under `Ee ⊣ Re`. -/
private theorem comp_inv_mateEquiv_app_eq_of_counit {Ee : ℰ₁ ⥤ ℰ₀} {Re : ℰ₀ ⥤ ℰ₁}
    {Ep : 𝒮₁ ⥤ 𝒮₀} {rs : 𝒮₀ ⥤ 𝒮₁} (adjE : Ee ⊣ Re) (adjP : Ep ⊣ rs) {ν₁ : ℰ₁ ⥤ 𝒮₁}
    {ν₀ : ℰ₀ ⥤ 𝒮₀} (κ : ν₁ ⋙ Ep ⟶ Ee ⋙ ν₀) (r : Re ⋙ ν₁ ⟶ ν₀ ⋙ rs) [IsIso r]
    (hr : mateEquiv adjE adjP κ = r) {Y : 𝒮₁} {Z : 𝒮₀}
    {P₁ : ℰ₁} {P₀ : ℰ₀} (τ : Y ⟶ rs.obj Z) (N₀ : Z ≅ ν₀.obj P₀) (N₁ : Y ≅ ν₁.obj P₁)
    (c : Ee.obj P₁ ≅ P₀)
    (h : Ep.map τ ≫ adjP.counit.app Z ≫ N₀.hom = Ep.map N₁.hom ≫ κ.app P₁ ≫ ν₀.map c.hom) :
    τ ≫ rs.map N₀.hom ≫ (asIso r).inv.app P₀ =
      N₁.hom ≫ ν₁.map (adjE.unit.app P₁ ≫ Re.map c.hom) := by
  subst hr
  rw [← Iso.app_inv, ← Category.assoc, Iso.comp_inv_eq, Iso.app_hom, asIso_hom,
    Functor.map_comp, Category.assoc]
  have hn := (mateEquiv adjE adjP κ).naturality c.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [Category.assoc, hn, ← Category.assoc (ν₁.map _), unit_mateEquiv]
  apply (adjP.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality]
  rw [h]
  congr 1
  erw [adjP.counit_naturality_assoc, adjP.left_triangle_components_assoc]
  rfl

end

section Induction

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {𝓜 𝓜₁ 𝓜₀ 𝒮₁ 𝒮₀ ℰ₁ ℰ₀ : Type*} [Category 𝓜] [MonoidalCategory 𝓜] [Category 𝓜₁]
  [MonoidalCategory 𝓜₁] [Category 𝓜₀] [MonoidalCategory 𝓜₀] [Category 𝒮₁] [MonoidalCategory 𝒮₁]
  [Category 𝒮₀] [MonoidalCategory 𝒮₀] [Category ℰ₁] [MonoidalCategory ℰ₁] [Category ℰ₀]
  [MonoidalCategory ℰ₀]

/-- The inductive step behind `sheafTransitionTranspose_of_monoidal`, for the tensor product
`A ⊗ B`, with all the functors abstract. -/
private theorem transpose_tensor (ext₁ : 𝓜 ⥤ 𝓜₁) (ext₀ : 𝓜 ⥤ 𝓜₀) (Φ₁ : 𝓜₁ ⥤ 𝒮₁)
    (Φ₀ : 𝓜₀ ⥤ 𝒮₀) (ν₁ : ℰ₁ ⥤ 𝒮₁) (ν₀ : ℰ₀ ⥤ 𝒮₀) (Ep : 𝒮₁ ⥤ 𝒮₀) (Ee : ℰ₁ ⥤ ℰ₀)
    [ext₁.Monoidal] [ext₀.Monoidal] [ν₁.Monoidal] [ν₀.Monoidal] [Ep.Monoidal] [Ee.Monoidal]
    (tΦ₁ : ∀ A B : 𝓜₁, Φ₁.obj (A ⊗ B) ≅ Φ₁.obj A ⊗ Φ₁.obj B)
    (tΦ₀ : ∀ A B : 𝓜₀, Φ₀.obj (A ⊗ B) ≅ Φ₀.obj A ⊗ Φ₀.obj B)
    (κ : ∀ P : ℰ₁, Ep.obj (ν₁.obj P) ⟶ ν₀.obj (Ee.obj P))
    {A B : 𝓜} {P₁ Q₁ : ℰ₁} {P₀ Q₀ : ℰ₀}
    (σA : Ep.obj (Φ₁.obj (ext₁.obj A)) ⟶ Φ₀.obj (ext₀.obj A))
    (σB : Ep.obj (Φ₁.obj (ext₁.obj B)) ⟶ Φ₀.obj (ext₀.obj B))
    (σAB : Ep.obj (Φ₁.obj (ext₁.obj (A ⊗ B))) ⟶ Φ₀.obj (ext₀.obj (A ⊗ B)))
    (hσ : σAB = Ep.map (Φ₁.map (δ ext₁ A B) ≫ (tΦ₁ _ _).hom) ≫ δ Ep _ _ ≫ (σA ⊗ₘ σB) ≫
      (tΦ₀ _ _).inv ≫ Φ₀.map (μ ext₀ A B))
    (hκ : Ep.map (Functor.Monoidal.μIso ν₁ P₁ Q₁).hom ≫ κ (P₁ ⊗ Q₁) =
      (Functor.Monoidal.μIso Ep _ _).inv ≫ (κ P₁ ⊗ₘ κ Q₁) ≫ (Functor.Monoidal.μIso ν₀ _ _).hom ≫
        ν₀.map (Functor.Monoidal.μIso Ee P₁ Q₁).hom)
    (N₁A : Φ₁.obj (ext₁.obj A) ≅ ν₁.obj P₁) (N₁B : Φ₁.obj (ext₁.obj B) ≅ ν₁.obj Q₁)
    (N₀A : Φ₀.obj (ext₀.obj A) ≅ ν₀.obj P₀) (N₀B : Φ₀.obj (ext₀.obj B) ≅ ν₀.obj Q₀)
    (cP : Ee.obj P₁ ≅ P₀) (cQ : Ee.obj Q₁ ≅ Q₀)
    (hA : σA ≫ N₀A.hom = Ep.map N₁A.hom ≫ κ P₁ ≫ ν₀.map cP.hom)
    (hB : σB ≫ N₀B.hom = Ep.map N₁B.hom ≫ κ Q₁ ≫ ν₀.map cQ.hom) :
    σAB ≫ (Φ₀.mapIso (Functor.Monoidal.μIso ext₀ A B).symm ≪≫ tΦ₀ _ _ ≪≫ tensorIso N₀A N₀B ≪≫
        Functor.Monoidal.μIso ν₀ P₀ Q₀).hom =
      Ep.map (Φ₁.mapIso (Functor.Monoidal.μIso ext₁ A B).symm ≪≫ tΦ₁ _ _ ≪≫ tensorIso N₁A N₁B ≪≫
        Functor.Monoidal.μIso ν₁ P₁ Q₁).hom ≫ κ (P₁ ⊗ Q₁) ≫
        ν₀.map ((Functor.Monoidal.μIso Ee P₁ Q₁).symm ≪≫ tensorIso cP cQ).hom := by
  subst hσ
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.μIso_hom, tensorIso_hom, Functor.map_comp, Category.assoc] at hκ ⊢
  rw [reassoc_of% hκ, ← Φ₀.map_comp_assoc, Functor.Monoidal.μ_δ, Φ₀.map_id, Category.id_comp,
    Iso.inv_hom_id_assoc, ← ν₀.map_comp_assoc, Functor.Monoidal.μ_δ, ν₀.map_id, Category.id_comp,
    ← μ_natural, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, hA, hB]
  simp only [Category.assoc]

/-- The case of the unit behind `sheafTransitionTranspose_of_monoidal`. -/
private theorem transpose_unit (ext₁ : 𝓜 ⥤ 𝓜₁) (ext₀ : 𝓜 ⥤ 𝓜₀) (Φ₁ : 𝓜₁ ⥤ 𝒮₁)
    (Φ₀ : 𝓜₀ ⥤ 𝒮₀) (ν₁ : ℰ₁ ⥤ 𝒮₁) (ν₀ : ℰ₀ ⥤ 𝒮₀) (Ep : 𝒮₁ ⥤ 𝒮₀) (Ee : ℰ₁ ⥤ ℰ₀)
    [ext₁.Monoidal] [ext₀.Monoidal] [ν₁.Monoidal] [ν₀.Monoidal] [Ep.Monoidal] [Ee.Monoidal]
    (uΦ₁ : Φ₁.obj (𝟙_ 𝓜₁) ≅ 𝟙_ 𝒮₁) (uΦ₀ : Φ₀.obj (𝟙_ 𝓜₀) ≅ 𝟙_ 𝒮₀)
    (κ : ∀ P : ℰ₁, Ep.obj (ν₁.obj P) ⟶ ν₀.obj (Ee.obj P))
    (σ : Ep.obj (Φ₁.obj (ext₁.obj (𝟙_ 𝓜))) ⟶ Φ₀.obj (ext₀.obj (𝟙_ 𝓜)))
    (hσ : σ = Ep.map (Φ₁.map (η ext₁) ≫ uΦ₁.hom) ≫ η Ep ≫ uΦ₀.inv ≫ Φ₀.map (ε ext₀))
    (hκ : Ep.map (Functor.Monoidal.εIso ν₁).hom ≫ κ (𝟙_ ℰ₁) =
      (Functor.Monoidal.εIso Ep).inv ≫ (Functor.Monoidal.εIso ν₀).hom ≫
        ν₀.map (Functor.Monoidal.εIso Ee).hom) :
    σ ≫ (Φ₀.mapIso (Functor.Monoidal.εIso ext₀).symm ≪≫ uΦ₀ ≪≫ Functor.Monoidal.εIso ν₀).hom =
      Ep.map (Φ₁.mapIso (Functor.Monoidal.εIso ext₁).symm ≪≫ uΦ₁ ≪≫
        Functor.Monoidal.εIso ν₁).hom ≫ κ (𝟙_ ℰ₁) ≫
        ν₀.map (Functor.Monoidal.εIso Ee).symm.hom := by
  subst hσ
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.εIso_hom, Functor.map_comp, Category.assoc] at hκ ⊢
  rw [reassoc_of% hκ, ← Φ₀.map_comp_assoc, Functor.Monoidal.ε_η, Φ₀.map_id, Category.id_comp,
    Iso.inv_hom_id_assoc, ← ν₀.map_comp, Functor.Monoidal.ε_η, ν₀.map_id, Category.comp_id]

end Induction

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (d : ℕ)

/-- **The sheaf statement from its transpose.** If the transpose of the sheaf transition
`Φ_{n+1}(Λ_{n+1} ⊗ T_d) ⟶ Res Φ_n(Λ_n ⊗ T_d)` under `Λ_n ⊗_{Λ_{n+1}} - ⊣ Res`, read through
`finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso`, is
`comparisonUpperStarCompExtendScalarsIso` followed by `ν^*` of
`Etale.sheafExtendScalarsTateSheafPowIso`, then the hypothesis of
`etaleReductionTateTwistObjectCompatible_of_sheaf` holds. -/
theorem sheafTransition_eq_of_transpose (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ)
    (hT :
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            ((Mod.extendScalarsTransition _ _ _
              (integersModPowReduction_comp_integersModPowTransition X.left ℓ E.val n)).app
              (integralTateTwistNat X.left ℓ E.val d)) ≫
          (finiteCoefficientModEquivalenceComapIso X.left
            (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj
              (integralTateTwistNat X.left ℓ E.val d))) ≫
        (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).counit.app
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.obj
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj
              (integralTateTwistNat X.left ℓ E.val d))) ≫
        (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val n X.hom d).hom =
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val (n + 1) X.hom
            d).hom ≫
        (comparisonUpperStarCompExtendScalarsIso
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom.app
          (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))
            X.left d) ≫
        ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n))
          CommRing.toRing].map
          (Etale.sheafExtendScalarsTateSheafPowIso
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left d).hom) :
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      (finiteCoefficientModEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
          ((Mod.extendScalarsTransition _ _ _
            (integersModPowReduction_comp_integersModPowTransition X.left ℓ E.val n)).app
            (integralTateTwistNat X.left ℓ E.val d)) ≫
        (finiteCoefficientModEquivalenceComapIso X.left
          (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app
          ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj
            (integralTateTwistNat X.left ℓ E.val d)) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val n X.hom d).hom ≫
        (asIso (restrictScalarsCompComparisonUpperStar
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left)).inv.app
            (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d) =
      (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val (n + 1) X.hom d).hom ≫
        ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))
          CommRing.toRing].map
          (Etale.tateSheafPowChangeMap (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)
            X.left d) := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  rw [Etale.tateSheafPowChangeMap_eq]
  exact comp_inv_mateEquiv_app_eq_of_counit
    (Sheaf.extendScalarsAdjunction X.left.smallEtaleTopology
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
    (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X.left)
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
    (comparisonUpperStarCompExtendScalarsIso
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom
    (restrictScalarsCompComparisonUpperStar
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left) rfl
    _ (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val n X.hom d)
    (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val (n + 1) X.hom d)
    (Etale.sheafExtendScalarsTateSheafPowIso
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left d) hT

/-- **The transposed sheaf statement by induction on the twist.** Let `σ_T` be the transpose of the
sheaf transition of `T`. If `σ` is monoidal for the tensor structures of `Φ` (`hσ₀`, `hσ₂`) and
if the transposed statement holds for
`𝒪_{E,X}(1)` (`h₁`), then it holds for every `𝒪_{E,X}(d)`, `d ∈ ℕ`. -/
theorem sheafTransitionTranspose_of_monoidal (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ)
    (σ : ∀ T : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X.left),
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).obj
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.obj
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val (n + 1))).obj T)) ⟶
        (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val n)).functor.obj
          ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj T))
    (hσ₀ :
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val (n + 1))
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val n)
      σ (𝟙_ _) = (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            (Functor.OplaxMonoidal.η _) ≫ (finiteCoefficientModEquivalenceUnitIso X.left _).hom) ≫
        Functor.OplaxMonoidal.η _ ≫ (finiteCoefficientModEquivalenceUnitIso X.left _).inv ≫
        (finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.map (Functor.LaxMonoidal.ε _))
    (hσ₂ : ∀ A B,
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val (n + 1))
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val n)
      σ (A ⊗ B) = (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            (Functor.OplaxMonoidal.δ _ A B) ≫
            (((finiteCoefficientModEquivalenceTensorIso X.left _).app _).app _).hom) ≫
        Functor.OplaxMonoidal.δ _ _ _ ≫ (σ A ⊗ₘ σ B) ≫
        (((finiteCoefficientModEquivalenceTensorIso X.left _).app _).app _).inv ≫
        (finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.map (Functor.LaxMonoidal.μ _ A B))
    (h₁ :
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      σ (integralTateTwistOne X.left ℓ E.val) ≫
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
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom)
    (d : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    σ (integralTateTwistNat X.left ℓ E.val d) ≫
        (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E.val n X.hom
          d).hom =
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E.val (n + 1)
            X.hom d).hom ≫
        (comparisonUpperStarCompExtendScalarsIso
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom.app
          (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left d) ≫
        ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)].map
          (Etale.sheafExtendScalarsTateSheafPowIso
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left d).hom := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  let := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val (n + 1))
  have hκ₀ := map_εIso_comp_comparisonUpperStarCompExtendScalarsIso_hom_app
    (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left
  have hκ₂ := map_μIso_comp_comparisonUpperStarCompExtendScalarsIso_hom_app
    (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left
  let := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val n)
  induction d with
  | zero =>
    rw [Etale.sheafExtendScalarsTateSheafPowIso_zero]
    exact transpose_unit (Mod.extendScalars (integersModPowReduction X.left ℓ E.val (n + 1)))
      (Mod.extendScalars (integersModPowReduction X.left ℓ E.val n))
      (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor
      (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val n)).functor
      ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val (n + 1))]
      ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)]
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
      (Sheaf.extendScalars X.left.smallEtaleTopology
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
      (finiteCoefficientModEquivalenceUnitIso X.left _)
      (finiteCoefficientModEquivalenceUnitIso X.left _)
      (fun P ↦ (comparisonUpperStarCompExtendScalarsIso
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom.app P)
      (σ (𝟙_ _)) hσ₀ hκ₀
  | succ d ih =>
    rw [Etale.sheafExtendScalarsTateSheafPowIso_succ]
    exact_by_kernel transpose_tensor
      (Mod.extendScalars (integersModPowReduction X.left ℓ E.val (n + 1)))
      (Mod.extendScalars (integersModPowReduction X.left ℓ E.val n))
      (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor
      (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val n)).functor
      ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val (n + 1))]
      ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)]
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
      (Sheaf.extendScalars X.left.smallEtaleTopology
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
      (fun A B ↦ ((finiteCoefficientModEquivalenceTensorIso X.left _).app A).app B)
      (fun A B ↦ ((finiteCoefficientModEquivalenceTensorIso X.left _).app A).app B)
      (fun P ↦ (comparisonUpperStarCompExtendScalarsIso
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom.app P)
      (σ (integralTateTwistNat X.left ℓ E.val d)) (σ (integralTateTwistOne X.left ℓ E.val))
      (σ (integralTateTwistNat X.left ℓ E.val d ⊗ integralTateTwistOne X.left ℓ E.val))
      (hσ₂ (integralTateTwistNat X.left ℓ E.val d) (integralTateTwistOne X.left ℓ E.val))
      (hκ₂ (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left d)
        (Etale.tateSheaf (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left))
      (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E.val (n + 1) X.hom d)
      (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val (n + 1) X.hom)
      (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E.val n X.hom d)
      (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso ℓ E.val n X.hom)
      (Etale.sheafExtendScalarsTateSheafPowIso
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left d)
      (Etale.sheafExtendScalarsTateSheafIso
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left) ih h₁

/-- **The sheaf statement for all twists.** The hypothesis of
`etaleReductionTateTwistObjectCompatible_of_sheaf` holds for every `d ∈ ℕ` if the transposed sheaf
transition `σ` (`hσ`) is monoidal (`hσ₀`, `hσ₂`) and if the transposed statement holds for
`𝒪_{E,X}(1)` (`h₁`). -/
theorem sheafTransition_eq_of_monoidal (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ)
    (σ : ∀ T : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X.left),
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).obj
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.obj
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val (n + 1))).obj T)) ⟶
        (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val n)).functor.obj
          ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj T))
    (hσ : ∀ T, σ T =
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            ((Mod.extendScalarsTransition _ _ _
              (integersModPowReduction_comp_integersModPowTransition X.left ℓ E.val n)).app T) ≫
          (finiteCoefficientModEquivalenceComapIso X.left
            (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj T)) ≫
        (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).counit.app
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.obj
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj T)))
    (hσ₀ :
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val (n + 1))
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val n)
      σ (𝟙_ _) = (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            (Functor.OplaxMonoidal.η _) ≫ (finiteCoefficientModEquivalenceUnitIso X.left _).hom) ≫
        Functor.OplaxMonoidal.η _ ≫ (finiteCoefficientModEquivalenceUnitIso X.left _).inv ≫
        (finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.map (Functor.LaxMonoidal.ε _))
    (hσ₂ : ∀ A B,
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val (n + 1))
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val n)
      σ (A ⊗ B) = (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            (Functor.OplaxMonoidal.δ _ A B) ≫
            (((finiteCoefficientModEquivalenceTensorIso X.left _).app _).app _).hom) ≫
        Functor.OplaxMonoidal.δ _ _ _ ≫ (σ A ⊗ₘ σ B) ≫
        (((finiteCoefficientModEquivalenceTensorIso X.left _).app _).app _).inv ≫
        (finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.map (Functor.LaxMonoidal.μ _ A B))
    (h₁ :
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      σ (integralTateTwistOne X.left ℓ E.val) ≫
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
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom)
    (d : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
        ((Mod.extendScalarsTransition _ _ _
          (integersModPowReduction_comp_integersModPowTransition X.left ℓ E.val n)).app
          (integralTateTwistNat X.left ℓ E.val d)) ≫
      (finiteCoefficientModEquivalenceComapIso X.left
        (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app
        ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj
          (integralTateTwistNat X.left ℓ E.val d)) ≫
      (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
        (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val n X.hom d).hom ≫
      (asIso (restrictScalarsCompComparisonUpperStar
        (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left)).inv.app
          (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d) =
    (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val (n + 1) X.hom d).hom ≫
      ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))
        CommRing.toRing].map
        (Etale.tateSheafPowChangeMap (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)
          X.left d) := by
  have h := sheafTransitionTranspose_of_monoidal ℓ E X n σ hσ₀ hσ₂ h₁ d
  rw [hσ] at h
  exact_by_kernel sheafTransition_eq_of_transpose ℓ E d X n h

/-- **The unshifted Tate twist step from monoidality and `d = 1`**:
`EtaleReductionTateTwistObjectCompatible` holds if the transposed sheaf transition `σ` (`hσ`) is
monoidal (`hσ₀`, `hσ₂`) and if the transposed statement holds for `𝒪_{E,X}(1)` (`h₁`). -/
theorem etaleReductionTateTwistObjectCompatible_of_monoidal (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ)
    (σ : ∀ T : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X.left),
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).obj
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.obj
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val (n + 1))).obj T)) ⟶
        (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val n)).functor.obj
          ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj T))
    (hσ : ∀ T, σ T =
      (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            ((Mod.extendScalarsTransition _ _ _
              (integersModPowReduction_comp_integersModPowTransition X.left ℓ E.val n)).app T) ≫
          (finiteCoefficientModEquivalenceComapIso X.left
            (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj T)) ≫
        (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).counit.app
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.obj
            ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj T)))
    (hσ₀ :
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val (n + 1))
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val n)
      σ (𝟙_ _) = (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            (Functor.OplaxMonoidal.η _) ≫ (finiteCoefficientModEquivalenceUnitIso X.left _).hom) ≫
        Functor.OplaxMonoidal.η _ ≫ (finiteCoefficientModEquivalenceUnitIso X.left _).inv ≫
        (finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.map (Functor.LaxMonoidal.ε _))
    (hσ₂ : ∀ A B,
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val (n + 1))
      letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E.val n)
      σ (A ⊗ B) = (Sheaf.extendScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          ((finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
            (Functor.OplaxMonoidal.δ _ A B) ≫
            (((finiteCoefficientModEquivalenceTensorIso X.left _).app _).app _).hom) ≫
        Functor.OplaxMonoidal.δ _ _ _ ≫ (σ A ⊗ₘ σ B) ≫
        (((finiteCoefficientModEquivalenceTensorIso X.left _).app _).app _).inv ≫
        (finiteCoefficientModEquivalence X.left
            (PadicAlgCl.integersModPow ℓ E.val n)).functor.map (Functor.LaxMonoidal.μ _ A B))
    (h₁ :
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      σ (integralTateTwistOne X.left ℓ E.val) ≫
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
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom) :
    EtaleReductionTateTwistObjectCompatible ℓ E d X n :=
  etaleReductionTateTwistObjectCompatible_of_sheaf ℓ E d X n
    (sheafTransition_eq_of_monoidal ℓ E X n σ hσ hσ₀ hσ₂ h₁ d)

end AlgebraicGeometry.ProEtale.CondensedRing
