/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMate
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionMates
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionProper

/-!
# The reduction comparison of a proper pushforward through the mate of the pullback comparison

For a proper `p`, the mate `Rp_* ⋙ red ⟶ red ⋙ Rp_*` of the inverse of the pullback comparison
`ProEtale.CondensedRing.etaleReductionUpperStarIso` is `etaleReductionLowerStarMateIso`
(`ProEtale.CondensedRing.mateEquiv_etaleReductionUpperStarIso_inv`). Hence the canonical
reduction comparison `etaleReductionLowerShriekIso` of `Rp_!`, followed by the reduction of
`Rp_! ≅ Rp_*` and by `etaleReductionLowerStarMateIso`, is the étale `Rp_! ≅ Rp_*`
(`ProEtale.CondensedRing.etaleReductionLowerShriekIso_inv_app_comp_lowerStarMateIso`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

attribute [local instance] HasCompactification.of_over

-- the braiding of `ModuleCat` as in `etaleReductionLowerShriekIso_inv_app_comp`
attribute [local instance high] SymmetricCategory.toBraidedCategory

/-- The mate of the inverse of the pullback comparison `etaleReductionUpperStarIso` under the
adjunctions `Lp^* ⊣ Rp_*` is `etaleReductionLowerStarMateIso`: both are compatible with the units
(`etaleReduction_map_unit_comp_etaleReductionLowerStarMateIso`). -/
lemma mateEquiv_etaleReductionUpperStarIso_inv (p : X ⟶ Y) :
    mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E p)
        (Etale.derivedUpperStarLowerStarAdjunction
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left)
        (etaleReductionUpperStarIso ℓ E n p).inv =
      (etaleReductionLowerStarMateIso ℓ E n p).hom :=
  (Adjunction.isMateSquare_iff _ _ _ _).1 (Adjunction.IsMateSquare.of_unit fun K ↦ by
    simpa using etaleReduction_map_unit_comp_etaleReductionLowerStarMateIso ℓ E n p K)

/-- **The reduction comparison of `Rp_!` through `Rp_! ≅ Rp_*`**: for a proper `p`, `γ⁻¹`
(`etaleReductionLowerShriekIso`), followed by `red(Rp_! ≅ Rp_*)` and by
`etaleReductionLowerStarMateIso`, is the isomorphism `Rp_! ≅ Rp_*` of étale complexes. -/
theorem etaleReductionLowerShriekIso_inv_app_comp_lowerStarMateIso (p : X ⟶ Y) [IsProper p.left]
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionLowerShriekIso ℓ E n p).inv.app M ≫
        (etaleReduction ℓ E n Y).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E p).hom.app M) ≫
        (etaleReductionLowerStarMateIso ℓ E n p).hom.app M =
      (Functor.whiskerLeft (etaleReduction ℓ E n X)
        (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) p.left).hom).app M := by
  rw [← mateEquiv_etaleReductionUpperStarIso_inv]
  exact etaleReductionLowerShriekIso_inv_app_comp ℓ E n p M

end AlgebraicGeometry.ProEtale.CondensedRing
