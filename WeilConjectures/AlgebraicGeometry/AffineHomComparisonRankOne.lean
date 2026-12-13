/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.AffineHomComparisonGeneratorExtension
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.InternalHomFree

/-! # Rank-one affine Hom comparison

## References

* Stacks Project, Tags 01HV and 0BQZ
-/

@[expose] public section

set_option autoImplicit false
universe u
open CategoryTheory
namespace AlgebraicGeometry

private noncomputable def rankOneModuleEvalIso {A : Type u} [CommRing A]
    (N : ModuleCat.{u} A) : ModuleCat.of A (ModuleCat.of A A ⟶ N) ≅ N :=
  (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf A A N)).toModuleIso

private theorem section_eval {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    {R : Sheaf J CommRingCat.{u}}
    {N : SheafOfModules.{u} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj R)}
    (h : SheafOfModules.unit _ ⟶ N) :
    affineHomSection _ N h ≫ (SheafOfModules.homObjUnitIso (R := R) N).hom = h := by
  apply N.unitHomEquiv.injective
  rw [SheafOfModules.unitHomEquiv_comp_apply]
  simp only [affineHomSection, Equiv.apply_symm_apply]
  rfl

/-- Generator normalization implies this affine comparison property (Stacks, Tag 01HV). -/
theorem affineHomComparison_chart_rankone {Y : Scheme.{u}} (U : Y.affineOpens) :
    ∀ N : ModuleCat.{u} Γ(Y, U.val),
      IsIso (affineHomComparison U (ModuleCat.of Γ(Y, U.val) Γ(Y, U.val)) N) := by
  intro N
  let A := (Γ(Y, U.val) : Type u)
  let T := affineHomComparisonFunctor U
  let e := affineHomComparisonUnitIso U
  let d := ((SheafOfModules.homFunctor U.val.toScheme.toRingedSpace.sheaf).flip.obj
    (T.obj N)).mapIso e.symm.op ≪≫
    SheafOfModules.homObjUnitIso (R := U.val.toScheme.toRingedSpace.sheaf) (T.obj N)
  have hd : affineHomComparison U (ModuleCat.of A A) N ≫ d.hom =
      T.map (rankOneModuleEvalIso N).hom := by
    apply affineHomGenerator_ext U (ModuleCat.of A (ModuleCat.of A A ⟶ N))
    intro h
    rw [← Category.assoc, affineHomComparison_generator]
    change affineHomSection (R := U.val.toScheme.toRingedSpace.sheaf)
      (T.obj (ModuleCat.of A A)) (T.obj N) (T.map h) ≫
      (SheafOfModules.homObjMap (R := U.val.toScheme.toRingedSpace.sheaf)
        (M := T.obj (ModuleCat.of A A)) (M' := SheafOfModules.unit U.val.toScheme.ringCatSheaf)
        (N := T.obj N) (N' := T.obj N) e.inv
        (𝟙 (T.obj N)) ≫
        (SheafOfModules.homObjUnitIso (R := U.val.toScheme.toRingedSpace.sheaf)
          (T.obj N)).hom) = _
    rw [← Category.assoc, affineHomSection_comp
      (R := U.val.toScheme.toRingedSpace.sheaf) (T.map h) e.inv (𝟙 (T.obj N))]
    rw [Category.comp_id, section_eval (R := U.val.toScheme.toRingedSpace.sheaf)
      (e.inv ≫ T.map h), affineHomGenerator_map]
    dsimp only [affineHomGenerator, comparisonGenerator]
    congr 1
    have hh : h = affineHomElement N (h.hom 1) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change h.hom 1 = (1 : A) • h.hom 1
      exact (one_smul A (h.hom 1)).symm
    exact congrArg T.map hh
  have : IsIso (affineHomComparison U (ModuleCat.of A A) N ≫ d.hom) := by
    rw [hd]
    infer_instance
  exact (isIso_comp_right_iff (affineHomComparison U (ModuleCat.of A A) N) d.hom).mp
    inferInstance

end AlgebraicGeometry
