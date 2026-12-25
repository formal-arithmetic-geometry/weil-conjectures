/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/

module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistTranspose
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionTranspose
public import WeilConjectures.TateTwist.ComparisonSingleNaturality
public import WeilConjectures.TateTwist.ComparisonSingleRestrictScalarsHom
public import WeilConjectures.TateTwist.IntegralReductionSingle
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionTate
import WeilConjectures.Tactic.TransportExact

/-!
# The Tate twist step of the compatibility of the canonical orientations, on the pro-étale site

The unshifted Tate twist step `EtaleReductionTateTwistObjectCompatible` compares two
isomorphisms `Ψ(ρ(red_{n+1} 𝒪_{E,X}(d))) ≅ Λ_{n,X}(d)`. Under `Ψ ⊣ Res`, the transposes of both
are `Rν_*` of morphisms of pro-étale complexes out of `Φ(red_{n+1} 𝒪_{E,X}(d))`. The step thus
follows from the following statement on the pro-étale site
(`etaleReductionTateTwistObjectCompatible_of_finiteCoefficient`): through
`Φ(red_m 𝒪_{E,X}(d)) ≅ ν^*(Λ_{m,X}(1)^{⊗ d})[0]`
(`finiteCoefficientDerivedEquivalenceIntegralTateTwistIso`), the condensed transition
`red_{n+1} 𝒪_{E,X}(d) ⟶ Res(red_n 𝒪_{E,X}(d))` is `ν^*` of the change of coefficients
`Λ_{n+1,X}(1)^{⊗ d} ⟶ Res Λ_{n,X}(1)^{⊗ d}` of the Tate sheaves (`Etale.tateSheafPowChangeMap`).
-/


@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

/-- The bookkeeping behind `etaleReductionTateTwistObjectCompatible_of_finiteCoefficient`: let
`adj : Ψ ⊣ Res` and `ω : Rν₀ ⋙ Res ⟶ Resₚ ⋙ Rν₁`. If `ι₁ = Rν₁ φ₁ ≫ r₁ ≫ t₁`,
`ι₀ = Rν₀ φ₀ ≫ r₀ ≫ t₀`, the transpose of `β` followed by `ω` is `Rν₁ (σ₁ ≫ σ₂)`, the
transpose of `D` is `t₁⁻¹ ≫ k ≫ c ≫ Res t₀`, `Res r₀ = ω ≫ Rν₁ (z₁ ≫ z₂) ≫ r' ≫ c`,
`r₁ ≫ k = Rν₁ m ≫ r'` and `σ₁ ≫ σ₂ ≫ Resₚ φ₀ ≫ z₁ ≫ z₂ = φ₁ ≫ m`, then
`Ψ ι₁ ≫ D = β ≫ ι₀`. -/
private lemma map_comp_eq_of_transpose {E₀ E₁ P₀ P₁ : Type*}
    [Category* E₀] [Category* E₁] [Category* P₀] [Category* P₁] {Ψ : E₁ ⥤ E₀} {Res : E₀ ⥤ E₁}
    (adj : Ψ ⊣ Res) (Rν₀ : P₀ ⥤ E₀) (Rν₁ : P₁ ⥤ E₁) (Resₚ : P₀ ⥤ P₁)
    (ω : Rν₀ ⋙ Res ⟶ Resₚ ⋙ Rν₁) {a Q₁ Q₁' : P₁} {b Q₀ : P₀} {τ₁ S₁ S' : E₁} {τ₀ S₀ : E₀}
    {ι₁ : Rν₁.obj a ⟶ τ₁} {D : Ψ.obj τ₁ ⟶ τ₀} {β : Ψ.obj (Rν₁.obj a) ⟶ Rν₀.obj b}
    {ι₀ : Rν₀.obj b ⟶ τ₀} {φ₁ : a ⟶ Q₁} {r₁ : Rν₁.obj Q₁ ⟶ S₁} {t₁ : S₁ ⟶ τ₁}
    {φ₀ : b ⟶ Q₀} {r₀ : Rν₀.obj Q₀ ⟶ S₀} {t₀ : S₀ ⟶ τ₀} {a' : P₁} {σ₁ : a ⟶ a'}
    {σ₂ : a' ⟶ Resₚ.obj b} {k : S₁ ⟶ S'} {c : S' ⟶ Res.obj S₀} {Q₂ : P₁}
    {z₁ : Resₚ.obj Q₀ ⟶ Q₂} {z₂ : Q₂ ⟶ Q₁'} {r' : Rν₁.obj Q₁' ⟶ S'} {m : Q₁ ⟶ Q₁'}
    (hι₁ : ι₁ = Rν₁.map φ₁ ≫ r₁ ≫ t₁) (hι₀ : ι₀ = Rν₀.map φ₀ ≫ r₀ ≫ t₀)
    (htr : adj.unit.app (Rν₁.obj a) ≫ Res.map β ≫ ω.app b = Rν₁.map (σ₁ ≫ σ₂))
    (hD : t₁ ≫ adj.unit.app τ₁ ≫ Res.map D = k ≫ c ≫ Res.map t₀)
    (hr₀ : Res.map r₀ = ω.app Q₀ ≫ Rν₁.map (z₁ ≫ z₂) ≫ r' ≫ c) (hr₁ : r₁ ≫ k = Rν₁.map m ≫ r')
    (hC : σ₁ ≫ σ₂ ≫ Resₚ.map φ₀ ≫ z₁ ≫ z₂ = φ₁ ≫ m) :
    Ψ.map ι₁ ≫ D = β ≫ ι₀ := by
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  have hη := adj.unit.naturality ι₁
  have hω := ω.naturality φ₀
  simp only [Functor.id_map, Functor.comp_map] at hη hω
  subst hι₁ hι₀
  rw [Res.map_comp, ← reassoc_of% hη]
  rw [hD, reassoc_of% hr₁, Res.map_comp, Res.map_comp, Res.map_comp, hr₀]
  simp only [Category.assoc]
  rw [reassoc_of% hω, reassoc_of% htr, ← Rν₁.map_comp_assoc, ← Rν₁.map_comp_assoc,
    ← Rν₁.map_comp_assoc]
  simp only [Category.assoc, hC]

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (d : ℕ)

/-- **The unshifted Tate twist step, reduced to the pro-étale site.** If, through
`Φ(red_m 𝒪_{E,X}(d)) ≅ ν^*(Λ_{m,X}(1)^{⊗ d})[0]`
(`finiteCoefficientDerivedEquivalenceIntegralTateTwistIso`), the condensed transition
`red_{n+1} 𝒪_{E,X}(d) ⟶ Res(red_n 𝒪_{E,X}(d))`, read on the pro-étale site and followed by
`Res(ν^* S[0]) ≅ ν^*(Res S)[0]`, is `ν^*` of the change of coefficients
`Λ_{n+1,X}(1)^{⊗ d} ⟶ Res Λ_{n,X}(1)^{⊗ d}` (`Etale.tateSheafPowChangeMap`), then
`EtaleReductionTateTwistObjectCompatible ℓ E d X n` holds. -/
theorem etaleReductionTateTwistObjectCompatible_of_finiteCoefficient (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ)
    (h : haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      (finiteCoefficientDerivedEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
          ((Mod.derivedExtendMapDerivedCategoryAdjunction
              (integersModPowTransition X.left ℓ E.val n)).unit.app
              ((boundedConstructible _).ι.obj
                ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val (n + 1)).obj
                  (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
            (Mod.comap (integersModPowTransition X.left ℓ E.val n)).mapDerivedCategory.map
              ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E.val n X.left).hom.app
                (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
        (finiteCoefficientDerivedEquivalenceComapIso X.left
          (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app ((boundedConstructible _).ι.obj
            ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val n).obj
              (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
        (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E.val n X d).hom ≫
        (Functor.mapDerivedCategorySingleFunctor
          (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)) 0).hom.app
              (ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n))
                CommRing.toRing].obj
              (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d)) ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((asIso (restrictScalarsCompComparisonUpperStar
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left)).inv.app
              (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d)) =
      (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E.val (n + 1) X d).hom ≫
        (DerivedCategory.singleFunctor _ 0).map
          (ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n +
              1)))
            CommRing.toRing].map
            (Etale.tateSheafPowChangeMap (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val
                n)
              X.left d))) :
    EtaleReductionTateTwistObjectCompatible ℓ E d X n := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  apply map_comp_eq_of_transpose
    (Etale.derivedExtendScalarsAdjunction
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left)
    (R(ν_*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n))
      CommRing.toRing]))
    (R(ν_*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))
      CommRing.toRing]))
    (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X.left)
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
    (derivedRestrictScalarsCompComparisonLowerStarMap _ X.left)
  case hC => exact h
  case hι₁ => exact etaleReductionIntegralTateTwistIso_hom_eq ℓ E.val (n + 1) X d
  case hι₀ =>
    have h2 := (etaleReductionIntegralTateTwistIso_hom_eq ℓ E.val n X d)
    exact h2
  case hD =>
    have h3 := (Etale.unit_app_comp_map_derivedExtendScalarsTateObjectIso_hom X.left
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) d)
    exact h3
  case hr₁ =>
    have h4 := (rightDerivedComparisonLowerStarSingleFunctorIso_hom_comp_map X.left
      (Etale.tateSheafPowChangeMap (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)
        X.left d))
    exact h4
  case hr₀ =>
    transport_exact derivedRestrictScalars_map_rightDerivedComparisonLowerStarSingleFunctorIso_hom
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left
      (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d)
  case htr =>
    transport_exact unit_app_comp_map_etaleReductionExtendScalarsIsoApp_hom ℓ E.val n X
      (integralTateTwistBoundedConstructible ℓ E.val X.hom d)

end AlgebraicGeometry.ProEtale.CondensedRing
