/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Pbc.PbcAutomorphismLocalReductionComparison
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcAutomorphismLocalReductionComparison
import all WeilConjectures.AlgebraicGeometry.Constant.ConstantAdicRestrictedTower

/-!
# Inverse image of derived scalar-extension adjuncts

The comparison `pbcPullbackExtendIso` between derived scalar extension and exact inverse image
is the mate of the comparison between derived scalar restriction and exact inverse image.
Consequently, inverse image carries the scalar-extension adjunct of a map `K ⟶ Res N` to the
adjunct of its inverse image, followed by the restriction comparison.

## References

* Stacks Tags 06YY and 0D6D
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {Z U : Scheme.{u}} (h : U ⟶ Z) {R S : Sheaf (ProEt.topology Z) CommRingCat.{u + 1}}
  (a : R ⟶ S)

/-- The inverse of the scalar-extension/inverse-image comparison is the mate of the
restriction/inverse-image comparison. -/
theorem pbcPullbackExtendIso_inv_eq_mateEquiv_symm :
    (pbcPullbackExtendIso h a).inv =
      (mateEquiv (pbcDerivedScalarAdjunction a)
        (pbcDerivedScalarAdjunction ((adicTowerInverseImage h).map a))).symm
        (proEtaleRingRestrictionDerivedPullback h R S
          ((adicTowerInverseImage h).obj R) ((adicTowerInverseImage h).obj S)
          a ((adicTowerInverseImage h).map a) (Iso.refl _) (Iso.refl _)
          ((Category.id_comp _).trans (Category.comp_id _).symm)).inv := by
  rw [pbcPullbackExtendIso_inv, scalarDerivedSquare_hom]

/-- Inverse image of a scalar-extension adjunct, through the scalar-extension comparison, is the
adjunct of the inverse image followed by the restriction comparison. -/
theorem pbcPullbackExtendIso_inv_app_comp_map_homEquiv_symm
    (K : DerivedCategory (pbcModules Z R)) (N : DerivedCategory (pbcModules Z S))
    (ρ : K ⟶ (pbcDerivedRestrict a).obj N) :
    (pbcPullbackExtendIso h a).inv.app K ≫ (adicTowerPullback h S).map
        (((pbcDerivedScalarAdjunction a).homEquiv K N).symm ρ) =
      ((pbcDerivedScalarAdjunction ((adicTowerInverseImage h).map a)).homEquiv _ _).symm
        ((adicTowerPullback h R).map ρ ≫ (proEtaleRingRestrictionDerivedPullback h R S
          ((adicTowerInverseImage h).obj R) ((adicTowerInverseImage h).obj S)
          a ((adicTowerInverseImage h).map a) (Iso.refl _) (Iso.refl _)
          ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.app N) := by
  have hc := mateEquiv_counit_symm (pbcDerivedScalarAdjunction a)
    (pbcDerivedScalarAdjunction ((adicTowerInverseImage h).map a))
    (proEtaleRingRestrictionDerivedPullback h R S
      ((adicTowerInverseImage h).obj R) ((adicTowerInverseImage h).obj S)
      a ((adicTowerInverseImage h).map a) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).inv N
  rw [← pbcPullbackExtendIso_inv_eq_mateEquiv_symm] at hc
  have hn := (pbcPullbackExtendIso h a).inv.naturality ρ
  dsimp only [Functor.comp_map] at hn hc
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    Functor.map_comp, Category.assoc, hc, reassoc_of% hn]

end AlgebraicGeometry.Scheme
