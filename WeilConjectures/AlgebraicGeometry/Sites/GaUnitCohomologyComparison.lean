/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.TopologicalInvariance
public import WeilConjectures.AlgebraicGeometry.Sites.GaComparisonPullback

/-!
# Zariski cohomology of `𝒪` and étale cohomology of `𝔾ₐ`

For a scheme `T`, the Zariski cohomology `Hᵠ(T, 𝒪_T)` (the `Ext`-group from the constant sheaf
`ℤ` to the underlying abelian sheaf of `𝒪_T`) maps to the étale cohomology `Hᵠ(T_ét, 𝔾ₐ)`: push
an `Ext`-class forward along the exact functor `ε⁻¹` from abelian Zariski sheaves to abelian
étale sheaves (after lifting the universe of coefficients), and compose with `ε⁻¹ 𝒪_T ⟶ 𝔾ₐ`.
This map is bijective (Stacks 03DW), linear over `Γ(T, 𝒪)`, and natural along étale morphisms.

## Main definitions

- `AlgebraicGeometry.Scheme.unitCohomologyToGaCohomology`: the comparison map.

## Main statements

- `AlgebraicGeometry.Scheme.unitCohomologyToGaCohomology_bijective`: it is bijective.
- `AlgebraicGeometry.Scheme.unitCohomologyToGaCohomology_smul`: it is `Γ(T, 𝒪)`-linear.
- `AlgebraicGeometry.Scheme.unitCohomologyToGaCohomology_naturality`: it is natural along étale
  morphisms.

## References

* Stacks Project, Tag 03DW
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- The comparison `Hᵠ(T, 𝒪_T) ⟶ Hᵠ(T_ét, 𝔾ₐ)` between the Zariski cohomology of the structure
sheaf and the étale cohomology of `𝔾ₐ`. -/
noncomputable def unitCohomologyToGaCohomology (T : Scheme.{u}) (q : ℕ) :
    Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q →+ Sheaf.H T.gaSheaf q :=
  (Abelian.Ext.precompAddEquiv ((zariskiToEtaleConstantIso T).app
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).symm T.gaSheaf q).toAddMonoidHom.comp
    (((zariskiToEtaleAdjunction T).mapExtCounit _ T.gaSheaf q).comp
      ((Abelian.Ext.postcompAddEquiv _ (zariskiULiftStructureSheafIso T) q).toAddMonoidHom.comp
        ((zariskiULift T).mapExtPrecomp (zariskiULiftConstant T) _ q)))

/-- The comparison map is induced by the exact functor `Ψ = L ⋙ ε⁻¹`, precomposed with
`ℤ ⟶ Ψ(ℤ)` and composed with `Ψ(𝒪_T) ⟶ 𝔾ₐ`. -/
lemma unitCohomologyToGaCohomology_apply (T : Scheme.{u}) (q : ℕ)
    (x : Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q) :
    unitCohomologyToGaCohomology T q x =
      (Abelian.Ext.mk₀ (gaComparisonConstant T)).comp
        ((x.mapExactFunctor (zariskiULift T ⋙ zariskiToEtale T)).comp
          (Abelian.Ext.mk₀ (gaComparisonCoeff T)) (add_zero q)) (zero_add q) := by
  rw [Abelian.Ext.comp_mapExactFunctor]
  have h : unitCohomologyToGaCohomology T q x = Abelian.Ext.precompAddEquiv
      ((zariskiToEtaleConstantIso T).app (AddCommGrpCat.of (ULift.{u + 1} ℤ))).symm T.gaSheaf q
      ((zariskiToEtaleAdjunction T).mapExtCounit _ T.gaSheaf q
        (Abelian.Ext.postcompAddEquiv _ (zariskiULiftStructureSheafIso T) q
          ((zariskiULift T).mapExtPrecomp (zariskiULiftConstant T) _ q x))) :=
    rfl
  rw [h, Abelian.Ext.precompAddEquiv_apply, Adjunction.mapExtCounit_apply,
    Abelian.Ext.postcompAddEquiv_apply, Functor.mapExtPrecomp_apply]
  simp only [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.mk₀_comp_mk₀, gaComparisonConstant,
    gaComparisonCoeff, Iso.symm_hom]

/-- **Étale and Zariski cohomology of the structure sheaf agree** (Stacks 03DW). -/
theorem unitCohomologyToGaCohomology_bijective (T : Scheme.{u}) (q : ℕ) :
    Function.Bijective (unitCohomologyToGaCohomology T q) :=
  (Abelian.Ext.precompAddEquiv ((zariskiToEtaleConstantIso T).app
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).symm T.gaSheaf q).bijective.comp
    ((zariskiToEtale_mapExtCounit_gaSheaf_bijective T _ q).comp
      ((Abelian.Ext.postcompAddEquiv _ (zariskiULiftStructureSheafIso T) q).bijective.comp
        (zariskiULift_mapExtPrecomp_bijective T _ q)))

/-- The comparison is linear over `Γ(T, 𝒪)`: it sends multiplication by `a` on Zariski
cohomology to the map induced by multiplication by `a` on `𝔾ₐ`. -/
theorem unitCohomologyToGaCohomology_smul (T : Scheme.{u}) (q : ℕ) (a : Γ(T, ⊤))
    (x : Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q) :
    unitCohomologyToGaCohomology T q (a • x) =
      Sheaf.H.map (gaMul a) q (unitCohomologyToGaCohomology T q x) := by
  have h : a • x = Sheaf.H.map ((SheafOfModules.toSheaf T.ringCatSheaf).map
      (Modules.smulHom (SheafOfModules.unit T.ringCatSheaf) a)) q x := rfl
  rw [h, unitCohomologyToGaCohomology_apply, unitCohomologyToGaCohomology_apply,
    Sheaf.H.map_apply, Sheaf.H.map_apply]
  simp only [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
  rw [map_smulHom_comp_gaComparisonCoeff]

/-- The comparison is natural along étale morphisms `t : T' ⟶ T`: it intertwines the pullback
on Zariski cohomology of `𝒪` with the pullback on étale cohomology followed by `t^* 𝔾ₐ ≅ 𝔾ₐ`. -/
theorem unitCohomologyToGaCohomology_naturality {T T' : Scheme.{u}} (t : T' ⟶ T) [Etale t]
    (q : ℕ) (x : Modules.H (X := T) (SheafOfModules.unit T.ringCatSheaf) q) :
    unitCohomologyToGaCohomology T' q (Modules.unitCohomologyPullback t q x) =
      Sheaf.H.map (upperStarGaSheafToGaSheaf t) q
        (Etale.cohomologyMap t T.gaSheaf q (unitCohomologyToGaCohomology T q x)) := by
  rw [unitCohomologyToGaCohomology_apply, unitCohomologyToGaCohomology_apply,
    Modules.unitCohomologyPullback_apply, Sheaf.H.mapFunctor_apply, Sheaf.H.map_apply,
    Etale.cohomologyMap_apply, Sheaf.H.map_apply]
  simp only [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀_assoc, Abelian.Ext.mk₀_comp_mk₀]
  rw [upperStar_map_gaComparisonCoeff_comp_upperStarGaSheafToGaSheaf]
  conv_rhs => rw [← Abelian.Ext.mk₀_comp_mk₀ ((gaComparisonBaseChange t).app _),
    ← Abelian.Ext.comp_mapExactFunctor,
    ← Abelian.Ext.comp_assoc_of_third_deg_zero
      (x.mapExactFunctor ((zariskiULift T ⋙ zariskiToEtale T) ⋙ Etale.upperStar _ t)),
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀_assoc]
  have hC : (((upperStarConstantSheafIso AddCommGrpCat.{u + 1} t).symm.app
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom ≫
        (Etale.upperStar AddCommGrpCat.{u + 1} t).map (gaComparisonConstant T)) ≫
          (gaComparisonBaseChange t).app ((constantSheaf (Opens.grothendieckTopology T)
            AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) =
      gaComparisonConstant T' ≫
        (zariskiULift T' ⋙ zariskiToEtale T').map (Modules.constIso t).symm.hom := by
    rw [Category.assoc]
    exact upperStarConstantSheafIso_inv_comp_gaComparisonConstant t
  rw [hC, Abelian.Ext.comp_mapExactFunctor x (Modules.invImage t)]

end AlgebraicGeometry.Scheme
