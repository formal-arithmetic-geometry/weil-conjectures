/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Cartier.CartierReductionPullback
public import WeilConjectures.AlgebraicGeometry.CartierReductionData
public import WeilConjectures.AlgebraicGeometry.ProEtaleRootsOfUnityInverseImage
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalFiniteCartierLineRootEtale
import WeilConjectures.SixFunctors.ProEtale.Comparison.UpperStarUnit
import WeilConjectures.WeilSheaf.SmoothPurityFiniteRootReading

/-! # The finite Cartier line transport preserves the roots of unity

Let `A` be a commutative ring killed by `N`. The line transport `geoCartierLinePullback` of a
transport of finite Tate lines preserves the roots of unity, compared through the direct-image
map of the roots of unity (`geoCartierLinePullback_root`).

## Implementation details

Both sides are compared after precomposition with `cartierRootsIso` and transposition along
`ν^* ⊣ ν_*`. The pro-étale inverse image of the roots of unity is read off from
`purity_cartierRootsIso_pullback`, the commutation of the comparison pullbacks with pullback is
transposed by `homEquiv_homEquiv_comparisonUpperStarUpperStarIso_hom_app_comp`, and the remaining
étale statement is `Etale.OrdinaryFiniteTwistTransport.rootMap_line`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

/-- The line transport of a transport `t` of finite Tate lines preserves the roots of unity: its
adjoint transpose, after the roots of unity on `Z`, is the direct-image map of the roots of unity
followed by the roots of unity on `Z'`. -/
theorem geoCartierLinePullback_root (A : Type (u + 1)) [CommRing A] (N : ℕ) (hN : 0 < N)
    (hA : (N : A) = 0) (t : Etale.OrdinaryFiniteTwistTransport A N hA) {Z Z' : Scheme.{u}}
    (g : Z' ⟶ Z) (hZ : IsUnit (N : Γ(Z, ⊤))) (hZ' : IsUnit (N : Γ(Z', ⊤))) :
    cartierProRootMap A N hA Z hN hZ ≫
        (cartierForget A Z).map
          (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g).homEquiv _ _)
            (geoCartierLinePullback A N hA t g hZ).hom) =
      Scheme.proEtaleRootsOfUnityDirectImageMap g N ≫
        (lowerStar Ab.{u + 1} g).map (cartierProRootMap A N hA Z' hN hZ') := by
  have : NeZero N := ⟨hN.ne'⟩
  have : Finite (ULift.{u + 1} (ZMod N)) := Finite.of_equiv (ZMod N) Equiv.ulift.symm
  have hp := purity_cartierRootsIso_pullback (ULift.{u + 1} (ZMod N)) N hN
    (by simp) g hZ hZ'
  rw [purity_comparisonCoefficientPullbackIso_eq, Iso.symm_inv] at hp
  have hβ : (cartierRootsIso Z N hN hZ).hom ≫ Scheme.proEtaleRootsOfUnityDirectImageMap g N =
      (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} g).homEquiv _ _
        ((comparisonUpperStarUpperStarIso Ab.{u + 1} g).hom.app (Z.rootsOfUnitySheaf N) ≫
          (comparisonUpperStar Ab.{u + 1} Z').map
            (Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf N g) ≫
          (cartierRootsIso Z' N hN hZ').hom) := by
    rw [← hp, Adjunction.homEquiv_naturality_left]
    exact congrArg _ (Equiv.apply_symm_apply _ _).symm
  have hR : (comparisonAdjunction Ab.{u + 1} Z).homEquiv _ _
      ((cartierRootsIso Z N hN hZ).hom ≫ Scheme.proEtaleRootsOfUnityDirectImageMap g N ≫
        (lowerStar Ab.{u + 1} g).map (cartierProRootMap A N hA Z' hN hZ')) =
      (Etale.upperStarLowerStarAdjunction Ab.{u + 1} g).homEquiv _ _
          (Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf N g) ≫
        (Etale.lowerStar Ab.{u + 1} g).map (Etale.ordinaryFiniteRootMap A N hA Z' ≫
          (Etale.moduleAbelianForget A Z').map ((comparisonAdjunction (ModuleCat.{u + 1} A)
            Z').unit.app (Scheme.finiteEtaleTateLine Z' N A hA))) := by
    rw [reassoc_of% hβ, ← Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc,
      homEquiv_homEquiv_comparisonUpperStarUpperStarIso_hom_app_comp]
    unfold cartierProRootMap cartierForgetComparison
    rw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
      Adjunction.homEquiv_naturality_left]
    erw [Equiv.apply_symm_apply]
    rw [Category.assoc, Adjunction.homEquiv_naturality_right]
  have hF {M : Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} A)}
      (k : (comparisonUpperStar (ModuleCat.{u + 1} A) Z).obj
        (Scheme.finiteEtaleTateLine Z N A hA) ⟶ M) :
      (comparisonLowerStar Ab.{u + 1} Z).map ((cartierForget A Z).map k) =
        (Etale.moduleAbelianForget A Z).map ((comparisonLowerStar (ModuleCat.{u + 1} A) Z).map k) :=
    rfl
  have hL : (comparisonAdjunction Ab.{u + 1} Z).homEquiv _ _
      ((cartierRootsIso Z N hN hZ).hom ≫ cartierProRootMap A N hA Z hN hZ ≫
        (cartierForget A Z).map
          (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g).homEquiv _ _)
            (geoCartierLinePullback A N hA t g hZ).hom)) =
      Etale.ordinaryFiniteRootMap A N hA Z ≫ (Etale.moduleAbelianForget A Z).map
        ((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g).homEquiv _ _
            (t.line g hZ).hom ≫
          (Etale.lowerStar (ModuleCat.{u + 1} A) g).map ((comparisonAdjunction
            (ModuleCat.{u + 1} A) Z').unit.app (Scheme.finiteEtaleTateLine Z' N A hA))) := by
    unfold cartierProRootMap cartierForgetComparison geoCartierLinePullback
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right]
    erw [Equiv.apply_symm_apply]
    rw [hF, ← Functor.map_comp]
    erw [← Adjunction.homEquiv_unit]
    rw [Iso.trans_hom, Iso.app_hom,
      Functor.mapIso_hom, comparisonUpperStarCompUpperStarIso_eq]
    erw [homEquiv_homEquiv_comparisonUpperStarUpperStarIso_hom_app_comp]
    rw [Adjunction.homEquiv_unit (comparisonAdjunction (ModuleCat.{u + 1} A) Z')]
    erw [Adjunction.unit_naturality]
    rw [Adjunction.homEquiv_naturality_right]
    rfl
  rw [← cancel_epi (cartierRootsIso Z N hN hZ).hom]
  apply ((comparisonAdjunction Ab.{u + 1} Z).homEquiv _ _).injective
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [← t.roots_eq g hZ, Functor.map_comp, Functor.map_comp]
  erw [reassoc_of% (t.rootMap_line g hZ)]
  rfl

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
