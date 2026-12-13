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
commutation `Ψ Lf^* ≅ Lf^* Ψ` of `Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ` with the étale pullback.

* `ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_hom_app_comp_transition`: the
  condensed step, from the composition of the commutations of the changes of coefficients with
  pullback (`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_hom_app_of_coefficient_comp`).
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

end AlgebraicGeometry.ProEtale.CondensedRing
