/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReadingExtendScalarsUpperStar
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransition
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarReading
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.IntegralReductionUpperShriek
public import WeilConjectures.WeilSheaf.SmoothPurityCoefficientPullComp

/-!
# The pullback comparison of the étale reduction and the change of level

For a morphism `f : Z ⟶ Y` and a bounded constructible `𝒪_E`-complex `K` on `Y`, the reduction
comparisons `υ_m : (f^* K)_m ≅ f^*(K_m)` of the étale readings of the reductions modulo `ℓᵐ`
(`ProEtale.CondensedRing.etaleReductionUpperStarIso`) are compatible with the change of level
`β : Ψ(K_{n+1}) ≅ K_n` (`ProEtale.CondensedRing.etaleReductionExtendScalarsIso`) and with the
commutation `Ψ Lf^* ≅ Lf^* Ψ` of `Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ` with the étale pullback
(`ProEtale.CondensedRing.map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso`).

* `ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_hom_app_comp_transition`: the
  condensed step, from the composition of the commutations of the changes of coefficients with
  pullback (`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp`).
* The étale reading step is `ProEtale.derivedExtendScalarsPullbackMap_app_comp_finiteEtaleReading`.

The condensed step is first restated with the commutation of the change of level with pullback
spelled as in the generic statements on finite coefficient rings
(`ProEtale.CondensedRing.map_derivedUpperStarExtendScalarsIso_hom_app_comp_transition`): the two
spellings are compared once, at the level of isomorphisms, where the comparison is cheap for the
kernel.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {Z Y : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (f : Z ⟶ Y)

/-- **The condensed step**: the commutation of the condensed change of level
`𝒪_E ⧸ ℓⁿ⁺¹ ⟶ 𝒪_E ⧸ ℓⁿ` with the pullback is compatible with the reduction comparisons
`(f^* K)_m ≅ f^* (K_m)` and the transitivity isomorphisms
`(𝒪_E ⧸ ℓⁿ) ⊗ᴸ K_{n+1} ≅ K_n`. -/
theorem derivedUpperStarExtendScalarsIso_hom_app_comp_transition
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (derivedUpperStarExtendScalarsIso (Profinite.integersModPowRingObjTransition ℓ E n)
        f.left).hom.app
        ((boundedConstructible _).ι.obj ((boundedConstructibleIntegersModPowReduction Y.left ℓ E
          (n + 1)).obj K)) ≫
      (L((f.left)^*⟦Profinite.integersModPowRingObj ℓ E n⟧)).map
        ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n Y.left).hom.app K) ≫
      (boundedConstructibleUpperStarCompatibility _ ℓ f).inv.app
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K) =
    (Mod.extendScalars (integersModPowTransition Z.left ℓ E n)).leftDerivedFunctor.map
        ((boundedConstructibleUpperStarCompatibility _ ℓ f).inv.app
            ((boundedConstructibleIntegersModPowReduction Y.left ℓ E (n + 1)).obj K) ≫
          (boundedConstructible _).ι.map
            ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E (n + 1) f).inv.app K)) ≫
      (boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n Z.left).hom.app
        ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj K) ≫
      (boundedConstructible _).ι.map
        ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).hom.app K) := by
  have hc := derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp
    (Profinite.padicIntegersRingObjToIntegersModPow ℓ E (n + 1))
    (Profinite.integersModPowRingObjTransition ℓ E n)
    (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) f.left
    (Profinite.padicIntegersRingObjToIntegersModPow_comp_integersModPowRingObjTransition ℓ E n)
    ((boundedConstructible _).ι.obj K)
  simp only [boundedConstructibleIntegersModPowReductionTransitionIso_hom_app,
    boundedConstructibleIntegersModPowReductionCompatibility,
    boundedConstructibleUpperStarCompatibility, ObjectProperty.liftCompιIso, Iso.refl_hom,
    Iso.refl_inv, NatTrans.id_app, ObjectProperty.ι_map, Functor.comp_obj, ObjectProperty.ι_obj,
    ObjectProperty.lift_obj_obj, Category.id_comp, Category.comp_id]
  rw [boundedConstructibleUpperStarIntegersModPowReductionIso_inv_app_hom,
    boundedConstructibleUpperStarIntegersModPowReductionIso_hom_app_hom]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.id_comp]
  simp only [integersModPowReductionUpperStarIso]
  erw [hc]
  erw [Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The condensed step `derivedUpperStarExtendScalarsIso_hom_app_comp_transition`, read by
`Rν_* Φ`, with the commutation of the change of level with pullback spelled as in the generic
statements on finite coefficient rings. -/
theorem map_derivedUpperStarExtendScalarsIso_hom_app_comp_transition
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    R(ν_*(Z.left)[ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))]).map
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u}
          (PadicAlgCl.integersModPowTransition ℓ E n) continuous_of_discreteTopology)
          f.left).hom.app
          ((boundedConstructible _).ι.obj
            ((boundedConstructibleIntegersModPowReduction Y.left ℓ E (n + 1)).obj K)))) ≫
    R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((L(CondensedRing.upperStar (Profinite.continuousMapRingObj
          (PadicAlgCl.integersModPow ℓ E n)) f.left)).map
          ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n Y.left).hom.app K))) ≫
    R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E n) ℓ
          f).inv.app ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K))) =
  R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((Mod.extendScalars (coefficientMap (Profinite.continuousMapRingObjMap.{u}
          (PadicAlgCl.integersModPowTransition ℓ E n) continuous_of_discreteTopology)
            Z.left)).leftDerivedFunctor.map
          ((boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E (n + 1))
            ℓ f).inv.app
              ((boundedConstructibleIntegersModPowReduction Y.left ℓ E (n + 1)).obj K)))) ≫
    R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((Mod.extendScalars (coefficientMap (Profinite.continuousMapRingObjMap.{u}
          (PadicAlgCl.integersModPowTransition ℓ E n) continuous_of_discreteTopology)
            Z.left)).leftDerivedFunctor.map
          ((boundedConstructible _).ι.map
            ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E (n + 1) f).inv.app K)))) ≫
    R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n Z.left).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj K))) ≫
    R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((boundedConstructible _).ι.map
          ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n f).hom.app K))) := by
  have h := congrArg (fun x ↦
    (R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).map
      ((finiteCoefficientDerivedEquivalence Z.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.map x))
    (derivedUpperStarExtendScalarsIso_hom_app_comp_transition ℓ E n f K)
  simp only [Functor.map_comp, Category.assoc] at h
  have e₁ : derivedUpperStarExtendScalarsIso (Profinite.integersModPowRingObjTransition ℓ E n)
      f.left = derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u}
        (PadicAlgCl.integersModPowTransition ℓ E n) continuous_of_discreteTopology) f.left := rfl
  rw [e₁] at h
  exact h

/-- **The pullback comparison of the étale reduction is compatible with the change of level**:
for a morphism `f : Z ⟶ Y` and a bounded constructible `𝒪_E`-complex `K` on `Y`, the reduction
comparisons `υ_m : (f^* K)_m ≅ f^*(K_m)` (`etaleReductionUpperStarIso`) are compatible with
`β : Ψ(K_{n+1}) ≅ K_n` (`etaleReductionExtendScalarsIso`) and with the commutation
`Ψ Lf^* ≅ Lf^* Ψ` (`Etale.derivedExtendScalarsPullbackIso`). -/
theorem map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (integersModPowDerivedExtendScalars ℓ E n Z.left).map
        ((etaleReductionUpperStarIso ℓ E (n + 1) f).hom.app K) ≫
      (Etale.derivedExtendScalarsPullbackIso
        (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E n) f.left).hom.app
        ((etaleReduction ℓ E (n + 1) Y).obj K) ≫
      (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).map
        ((etaleReductionExtendScalarsIso ℓ E n Y).hom.app K) =
    (etaleReductionExtendScalarsIso ℓ E n Z).hom.app _ ≫
      (etaleReductionUpperStarIso ℓ E n f).hom.app K := by
  rw [etaleReductionUpperStarIso_hom_app, etaleReductionUpperStarIso_hom_app,
    ← cancel_mono ((finiteEtaleReadingUpperStarIso ℓ E n f).inv.app
      ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K)),
    ← cancel_epi ((integersModPowDerivedExtendScalars ℓ E n Z.left).map
      ((finiteEtaleReading ℓ E (n + 1) Z).map
        ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E (n + 1) f).inv.app K)))]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  rw [← cancel_epi ((integersModPowDerivedExtendScalars ℓ E n Z.left).map
    ((finiteEtaleReadingUpperStarIso ℓ E (n + 1) f).inv.app
      ((boundedConstructibleIntegersModPowReduction Y.left ℓ E (n + 1)).obj K))),
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [finiteEtaleReadingUpperStarIso_inv_app, finiteEtaleReadingUpperStarIso_inv_app,
    etaleReductionExtendScalarsIso_hom_app, etaleReductionExtendScalarsIso_hom_app,
    finiteEtaleReadingExtendScalarsMap_app, finiteEtaleReadingExtendScalarsMap_app,
    Etale.derivedExtendScalarsPullbackIso_hom]
  simp only [finiteEtaleReading, Functor.comp_map, Functor.map_comp, Category.assoc]
  have hn1 := (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
    f.left).naturality ((finiteCoefficientDerivedEquivalence Y.left
      (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n Y.left).hom.app K))
  have hn2 := (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f.left
    (PadicAlgCl.integersModPow ℓ E n)).inv.naturality
      ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E n Y.left).hom.app K)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn1 hn2
  erw [reassoc_of% hn1]
  have hn2' := congrArg (R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).map hn2
  simp only [Functor.map_comp] at hn2'
  erw [reassoc_of% hn2']
  have hR := derivedExtendScalarsPullbackMap_app_comp_finiteEtaleReading
    (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
    (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E n) f.left
    ((boundedConstructible _).ι.obj ((boundedConstructibleIntegersModPowReduction Y.left ℓ E
      (n + 1)).obj K))
  simp only [Functor.map_comp, Category.assoc] at hR
  erw [reassoc_of% hR]
  have hn3a := (derivedExtendScalarsComparisonLowerStarMap
    (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
    (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E n) Z.left).naturality
    ((finiteCoefficientDerivedEquivalence Z.left
      (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.map
      ((boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E (n + 1)) ℓ
        f).inv.app ((boundedConstructibleIntegersModPowReduction Y.left ℓ E (n + 1)).obj K)))
  have hn3b := (derivedExtendScalarsComparisonLowerStarMap
    (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
    (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E n) Z.left).naturality
    ((finiteCoefficientDerivedEquivalence Z.left
      (PadicAlgCl.integersModPow ℓ E (n + 1))).functor.map
      ((boundedConstructible _).ι.map
        ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E (n + 1) f).inv.app K)))
  have hn4a := congrArg (R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).map
    ((finiteCoefficientDerivedEquivalenceExtendScalarsIso Z.left
      (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom.naturality
      ((boundedConstructibleUpperStarCompatibility (Profinite.integersModPowRingObj ℓ E (n + 1)) ℓ
        f).inv.app ((boundedConstructibleIntegersModPowReduction Y.left ℓ E (n + 1)).obj K)))
  have hn4b := congrArg (R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).map
    ((finiteCoefficientDerivedEquivalenceExtendScalarsIso Z.left
      (PadicAlgCl.integersModPowTransition_surjective ℓ E n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E n)).hom.naturality
      ((boundedConstructible _).ι.map
        ((boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E (n + 1) f).inv.app K)))
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn3a hn3b hn4a hn4b
  simp only [Functor.map_comp] at hn4a hn4b
  erw [reassoc_of% hn3b, reassoc_of% hn3a, reassoc_of% hn4b, reassoc_of% hn4a]
  rw [map_derivedUpperStarExtendScalarsIso_hom_app_comp_transition]
  rfl

end AlgebraicGeometry.ProEtale.CondensedRing
