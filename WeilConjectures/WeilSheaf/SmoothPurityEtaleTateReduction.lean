/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonBaseChangeSingle
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarCoherence
public import WeilConjectures.TateTwist.EtaleTateSheafPowPullback
public import WeilConjectures.TateTwist.IntegralReductionSingle
public import WeilConjectures.WeilSheaf.SmoothPurityFiniteTateDerivedReading
public import WeilConjectures.Tactic.TransportRewrite

/-!
# The reduction modulo `ℓⁿ` of the canonical pullback of the integral Tate twists

For a morphism `g : X' ⟶ X` of separated `k`-schemes of finite type, the integral Tate twists
`𝒪_{E,X}(d)` come with the canonical pullback identification `g^* 𝒪_{E,X}(d) ≅ 𝒪_{E,X'}(d)`
(`ProEtale.upperStarIntegralTateTwistDerivedIso`, built from the pullbacks of the roots of unity).
This file shows that its reduction modulo `ℓⁿ`, read on the small étale site, is the pullback
identification `Lg^* Λ_X(d) ≅ Λ_{X'}(d)` of the étale Tate twists
(`Etale.leftDerivedUpperStarTateObjectIso`), through the reductions of the integral Tate twists
(`ProEtale.CondensedRing.etaleReductionIntegralTateTwistIso`) and the commutation of the reduction
with pullback (`ProEtale.CondensedRing.etaleReductionUpperStarIso`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [NeZero (ℓ : k)] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) {X X' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]

/-- The isomorphism `Φ(red 𝒪_{E,Y}(d)) ≅ ν^*(Λ_Y(1)^{⊗ d})[0]` is `Φ` of the reduction of the
integral Tate twist, followed by the commutation of `Φ` with the complexes in degree zero and the
reading `Φ(Λ_Y(1)^{⊗ d}) ≅ ν^*(Λ_Y(1)^{⊗ d})` of the tensor powers of the finite Tate line. -/
lemma finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_hom_eq_reading
    (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] (d : ℕ) :
    (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n Y d).hom =
      (finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
          (purityReduceIntegralTateDerivedIso ℓ E n Y.hom d).hom ≫
        ((finiteCoefficientModEquivalence Y.left
          (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.app
            (purityFiniteTatePower ℓ E n Y.left d) ≫
          (DerivedCategory.singleFunctor _ 0).map
            (purityFiniteTatePowerReadingIso ℓ E n Y.hom d).hom := by
  simp only [finiteCoefficientDerivedEquivalenceIntegralTateTwistIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom,
    finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso_eq,
    Functor.map_comp, Category.assoc, purityReduceIntegralTateDerivedIso,
    purityExtendScalarsFlatSingleIso]
  have hQ : (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).hom.app
      (integralTateTwistBoundedConstructible ℓ E Y.hom d) = 𝟙 _ := rfl
  rw [hQ]
  -- The two sides spell the categories of sheaves of modules with different instances: rewriting
  -- with `rw` or closing with `rfl` would make the kernel compare them inside the whole equation.
  transport_erw [CategoryTheory.Functor.map_id, Category.id_comp]
  transport_rw [reassoc_of% (((finiteCoefficientModEquivalence Y.left
    (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.naturality
      (purityReduceIntegralTatePowerIso ℓ E n Y.hom d).hom).symm]
  transport_rfl

/-- **The finite reduction of the canonical pullback of the integral Tate twists, on the
pro-étale site**: through the commutations of the reduction modulo `ℓⁿ`, of the
finite-coefficient comparison and of `ν^*` with the pullbacks, the reduction of the canonical
pullback identification `g^* 𝒪_{E,X}(d) ≅ 𝒪_{E,X'}(d)` is `ν^*` of the pullback map of the
tensor powers of the étale Tate sheaves. -/
lemma finiteCoefficientDerivedEquivalence_map_upperStarIntegralTateTwistDerivedIso
    (g : X' ⟶ X) (d : ℕ) :
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso g.left
        (PadicAlgCl.integersModPow ℓ E n)).inv.app
        (((boundedConstructibleIntegersModPowReduction X.left ℓ E n).obj
          (integralTateTwistBoundedConstructible ℓ E X.hom d)).obj) ≫
      (finiteCoefficientDerivedEquivalence X'.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((integersModPowReductionUpperStarIso ℓ E n g.left).inv.app
          (integralTateTwistBoundedConstructible ℓ E X.hom d).obj) ≫
      (finiteCoefficientDerivedEquivalence X'.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((L(Mod.extendScalars (integersModPowReduction X'.left ℓ E n))).map
          (upperStarIntegralTateTwistDerivedIso ℓ E g.left X.hom d).hom) ≫
      (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X' d).hom =
    L(ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left).map
        (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X d).hom ≫
      (ProEtale.singleFunctorCompLeftDerivedUpperStarIso _ g.left).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          g.left).hom.app _ ≫
        ν^*(X'.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)].map
          (Etale.upperStarTateSheafPowMap (integersModPowCoeff.{u} ℓ E n) g.left d)) := by
  have hf : g.left ≫ X.hom = X'.hom := Over.w g
  have he := upperStarIntegralTateTwistDerivedIso_hom_comp_reduction ℓ E n g.left X.hom d
  have hc := purityFiniteTateDerivedPullbackIso_reading ℓ E n g.left X.hom d
  rw [hf] at he hc
  -- Here and below, the lemmas and the goal spell the categories of sheaves of modules with
  -- different instances: `transport_rw` keeps the kernel from comparing them inside the goal.
  transport_rw [finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_hom_eq_reading ℓ E n X' d,
    finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_hom_eq_reading ℓ E n X d]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, integersModPowReductionUpperStarIso,
    Category.assoc]
  transport_erw [he]
  rw [Functor.map_comp, Category.assoc]
  have hn := (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso g.left
    (PadicAlgCl.integersModPow ℓ E n)).inv.naturality
    (purityReduceIntegralTateDerivedIso ℓ E n X.hom d).hom
  simp only [Functor.comp_map] at hn
  transport_erw [← reassoc_of% hn, hc]
  repeat rewrite [Functor.map_comp]
  repeat rewrite [Category.assoc]
  transport_rfl

variable [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

/-- The canonical pullback identification `g^* 𝒪_{E,X}(d) ≅ 𝒪_{E,X'}(d)` of the integral Tate
twists (`upperStarIntegralTateTwistDerivedIso`), in the bounded constructible derived
categories. -/
noncomputable def upperStarIntegralTateTwistBoundedConstructibleIso (g : X' ⟶ X) (d : ℕ) :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).obj
        (integralTateTwistBoundedConstructible ℓ E X.hom d) ≅
      integralTateTwistBoundedConstructible ℓ E X'.hom d :=
  ObjectProperty.isoMk _ (upperStarIntegralTateTwistDerivedIso ℓ E g.left X.hom d)

/-- **The reduction modulo `ℓⁿ` of the canonical pullback of the integral Tate twists**: through
the reductions of the integral Tate twists `red(𝒪_{E,X}(d)) ≅ Λ_X(d)`
(`etaleReductionIntegralTateTwistIso`) and the commutation of the reduction with pullback
(`etaleReductionUpperStarIso`), the reduction of the canonical pullback identification
`g^* 𝒪_{E,X}(d) ≅ 𝒪_{E,X'}(d)` (`upperStarIntegralTateTwistBoundedConstructibleIso`) is the
pullback identification `Lg^* Λ_X(d) ≅ Λ_{X'}(d)` of the étale Tate twists. -/
theorem etaleReduction_map_upperStarIntegralTateTwistBoundedConstructibleIso
    (g : X' ⟶ X) (d : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X'.left :=
      HasInvertibleExponent.of_hom X'.hom
    (etaleReductionUpperStarIso ℓ E n g).inv.app
        (integralTateTwistBoundedConstructible ℓ E X.hom d) ≫
      (etaleReduction ℓ E n X').map
        (upperStarIntegralTateTwistBoundedConstructibleIso ℓ E g d).hom ≫
      (etaleReductionIntegralTateTwistIso ℓ E n X' d).hom =
    L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left).map
        (etaleReductionIntegralTateTwistIso ℓ E n X d).hom ≫
      (Etale.leftDerivedUpperStarTateObjectIso g.left d).hom := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X'.left :=
    HasInvertibleExponent.of_hom X'.hom
  have hP := finiteCoefficientDerivedEquivalence_map_upperStarIntegralTateTwistDerivedIso ℓ E n g d
  have hC := Etale.leftDerivedUpperStarTateObjectIso_hom_comp_tateObjectNatIsoSingleFunctor_hom
    (integersModPowCoeff.{u} ℓ E n) g.left d
  have hB := rightDerivedComparisonBaseChange_app_singleFunctor (integersModPowCoeff.{u} ℓ E n)
    g.left (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E n) X.left d)
  rw [← cancel_mono (Etale.tateObjectNatIsoSingleFunctor (integersModPowCoeff.{u} ℓ E n)
    X'.left d).hom]
  have hAX : (etaleReductionIntegralTateTwistIso ℓ E n X d).hom ≫
      (Etale.tateObjectNatIsoSingleFunctor (integersModPowCoeff.{u} ℓ E n) X.left d).hom =
      R(ν_*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
          (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X d).hom ≫
        (rightDerivedComparisonLowerStarSingleFunctorIso (integersModPowCoeff.{u} ℓ E n) X.left
          (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E n) X.left d)).hom := by
    rw [etaleReductionIntegralTateTwistIso_hom_eq]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Category.assoc]
  rw [hC, ← Functor.map_comp_assoc, hAX, etaleReductionUpperStarIso_inv_app,
    finiteEtaleReadingUpperStarIso_inv_app, etaleReductionIntegralTateTwistIso_hom_eq]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
  have hN := (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
    g.left).naturality (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X d).hom
  have hc' := rightDerivedComparisonLowerStarSingleFunctorIso_hom_comp_map X'.left
    (Etale.upperStarTateSheafPowMap (integersModPowCoeff.{u} ℓ E n) g.left d)
  simp only [Functor.comp_map] at hN
  rw [← reassoc_of% hB]
  erw [hc']
  rw [reassoc_of% hN]
  congr 1
  simp only [etaleReduction, finiteEtaleReading, Functor.comp_map, ObjectProperty.ι_map]
  have hP' := congrArg (fun φ ↦
    R(ν_*(X'.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map φ ≫
    (rightDerivedComparisonLowerStarSingleFunctorIso (integersModPowCoeff.{u} ℓ E n) X'.left
      (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E n) X'.left d)).hom) hP
  simp only [Functor.map_comp, Category.assoc] at hP' ⊢
  rw [boundedConstructibleUpperStarIntegersModPowReductionIso_inv_app_hom]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  transport_exact hP'

end AlgebraicGeometry.ProEtale.CondensedRing
