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
  simp only [finiteCoefficientDerivedEquivalenceIntegralTateTwistIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso_eq,
    Functor.map_comp, Category.assoc]
  have hcompat : ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      [IsSeparated Y.hom] (M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧),
      (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).hom.app M = 𝟙 _ :=
    fun _ _ _ _ _ ↦ rfl
  have hΦS : ∀ (Y : Over (Spec (.of k))) {M N} (a : M ⟶ N),
      ((finiteCoefficientModEquivalence Y.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.app M ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((finiteCoefficientModEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor.map a) =
      (finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((DerivedCategory.singleFunctor _ 0).map a) ≫
      ((finiteCoefficientModEquivalence Y.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.app N :=
    fun Y _ _ a ↦ ((((finiteCoefficientModEquivalence Y.left
      (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.naturality
        a).symm)
  simp only [hcompat]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp only [Category.id_comp]
  rw [reassoc_of% (hΦS X' (purityReduceIntegralTatePowerIso ℓ E n X'.hom d).hom)]
  simp only [← Functor.map_comp_assoc]
  rw [reassoc_of% (hΦS X (purityReduceIntegralTatePowerIso ℓ E n X.hom d).hom)]
  simp only [purityDerivedCoefficientExtension, purityDerivedPullback, purityReduceIntegralTateDerivedIso,
    purityExtendScalarsFlatSingleIso, Iso.trans_hom, Functor.mapIso_hom] at he
  simp only [integersModPowReductionUpperStarIso]
  erw [he]
  rw [Functor.map_comp, Category.assoc]
  have hn := (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso g.left
    (PadicAlgCl.integersModPow ℓ E n)).inv.naturality
    (purityReduceIntegralTateDerivedIso ℓ E n X.hom d).hom
  simp only [Functor.comp_map, purityReduceIntegralTateDerivedIso, purityExtendScalarsFlatSingleIso,
    Iso.trans_hom, Functor.mapIso_hom] at hn
  erw [← reassoc_of% hn, hc]
  simp only [Functor.map_comp, Category.assoc]

end AlgebraicGeometry.ProEtale.CondensedRing
