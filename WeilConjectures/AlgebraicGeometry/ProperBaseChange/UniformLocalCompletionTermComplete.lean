/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.ReconstructionUniformTowerRlimIsIso
public import WeilConjectures.CategoryTheory.ExactProductsRoos.EpiTowerUnit
public import WeilConjectures.AlgebraicGeometry.ProEtaleMilnorEpimorphic
import all Mathlib.Algebra.Homology.Localization
import all WeilConjectures.CategoryTheory.Exact.ExactEquivalenceDerivedSquares

/-!
# The derived completion map on complexes of complete modules

For coefficients `B ⟶ Rₙ` on the small pro-étale site of a scheme, the derived completion map
`K ⟶ Rlim (K ⊗ᴸ Rₙ)` (`localReductionCompletion`) is invertible on a K-flat complex all of whose
terms `M` are complete: the reduction tower `(M ⊗ Rₙ)ₙ` has epimorphic transitions and `M` is
its limit.

## Main definitions

- `LocalReductionComplete`: a module is the limit of its reduction tower, whose transitions
  are epimorphisms.

## Main statements

- `uniformTowerLimit_rightDerivedFunctorUnitQ_isIso_of_epi`: on a complex of towers with
  epimorphic transitions, the ordinary limit computes the derived limit.
- `localReductionCompletion_isIso_of_kFlat`: the derived completion map is invertible on a
  K-flat complex of complete modules.

## Implementation details

On a K-flat complex `P` the derived reduction tower is the strict reduction tower of `P`,
and the derived completion map is the ordinary unit `P ⟶ lim (P ⊗ Rₙ)` followed by the unit
`Q(lim T) ⟶ Rlim(Q T)` of the derived limit. The pro-étale topos is replete, so towers with
epimorphic transitions have epimorphic Roos difference maps (`ProEtale.milnor_epimorphic`), and
the ordinary limit of such a complex of towers computes its derived limit.

## References

* Stacks Tags 0940, 0941, 0BKS and 099M
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

section

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [Abelian.HasKInjectiveResolutions D]

private theorem rightDerivedFunctorUnitQ_eq_app (G : D ⥤ C) [G.Additive]
    (K : CochainComplex D ℤ) :
    G.rightDerivedFunctorUnitQ K =
      G.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj K) := by
  simp only [Functor.rightDerivedFunctorUnitQ, DerivedCategory.quotientCompQhIso,
    HomologicalComplexUpToQuasiIso.quotientCompQhIso, Quotient.lift.isLift,
    NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Iso.refl_hom, Iso.refl_inv]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The unit of the derived adjunction of an adjunction with exact left adjoint, on a
localized complex. -/
private theorem mapDerivedCategoryRightDerivedAdjunction_unit_app_Q
    (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (adj : F ⊣ G)
    (P : CochainComplex C ℤ) :
    adj.mapDerivedCategoryRightDerivedAdjunction.unit.app (DerivedCategory.Q.obj P) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex adj.unit (.up ℤ)).app P) ≫
        G.rightDerivedFunctorUnitQ ((F.mapHomologicalComplex (.up ℤ)).obj P) ≫
        G.rightDerivedFunctor.map (F.mapDerivedCategoryFactors.inv.app P) := by
  rw [rightDerivedFunctorUnitQ_eq_app]
  have hh := (adj.mapHomotopyCategory (.up ℤ)).derivedη_fac_app
    (HomotopyCategory.quasiIso C (.up ℤ))
    F.mapDerivedCategoryFactorsh.hom G.rightDerivedFunctorUnit
    ((HomotopyCategory.quotient _ (.up ℤ)).obj P)
  change adj.mapDerivedCategoryRightDerivedAdjunction.unit.app _ ≫ _ = _ at hh
  rw [F.mapDerivedCategoryFactorsh_hom_app,
    Adjunction.mapHomotopyCategory_unit_app_quotient] at hh
  apply (cancel_mono (G.rightDerivedFunctor.map
    (F.mapDerivedCategoryFactors.hom.app P))).1
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [G.rightDerivedFunctor.map_id, Category.comp_id]
  simp only [DerivedCategory.quotientCompQhIso,
    HomologicalComplexUpToQuasiIso.quotientCompQhIso, Quotient.lift.isLift_hom,
    Quotient.lift.isLift_inv, Functor.mapHomotopyCategoryFactors] at hh
  erw [F.mapDerivedCategory.map_id, (DerivedCategory.Qh (C := D)).map_id,
    Category.id_comp, Category.comp_id, Category.comp_id] at hh
  exact hh

end

/-- On a complex of strict towers of modules on the small pro-étale site with epimorphic
transitions, the ordinary limit computes the derived limit: the unit
`Q(lim I) ⟶ Rlim(Q I)` is an isomorphism. -/
theorem uniformTowerLimit_rightDerivedFunctorUnitQ_isIso_of_epi (Y : Scheme.{u})
    (B : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
    (I : CochainComplex (pbcTowers Y B) ℤ)
    (hI : ∀ (p : ℤ) (n : ℕ), Epi ((I.X p).map (homOfLE (Nat.le_succ n)).op)) :
    IsIso ((uniformTowerLimit Y B).rightDerivedFunctorUnitQ I) := by
  have := pbcModules_hasExactLimitsOfShape_discrete_nat Y B
  exact ExactProductsRoos.isIso_rightDerivedFunctorUnitQ_lim_of_epi I
    (fun p ↦ (ProEtale.milnor_epimorphic.{u + 1, u} Y ((adicLisseForget Y).obj B) (I.X p) (hI p)).1)

variable (Y : Scheme.{u})
  (B : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
  (R : ℕᵒᵖ ⥤ Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
  (π : (Functor.const ℕᵒᵖ).obj B ⟶ R)

/-- A module `M` is complete for the coefficient tower `B ⟶ Rₙ`: the reduction tower
`(M ⊗ Rₙ)ₙ` has epimorphic transitions, and the units `M ⟶ M ⊗ Rₙ` exhibit `M` as its
limit. -/
def LocalReductionComplete (M : pbcModules Y B) : Prop :=
  (∀ n : ℕ, Epi (((localReductionModuleTower Y B R π).obj M).map (homOfLE (Nat.le_succ n)).op)) ∧
    Nonempty (IsLimit (Cone.mk M ((localReductionConstantUnit Y B R π).app M)))

/-- The derived completion map `K ⟶ Rlim (K ⊗ᴸ Rₙ)` is invertible on a K-flat complex of
complete modules. -/
theorem localReductionCompletion_isIso_of_kFlat (P : CochainComplex (pbcModules Y B) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients (R := B) P)
    (hc : ∀ p : ℤ, LocalReductionComplete Y B R π (P.X p)) :
    IsIso ((localReductionCompletion Y B R π).app (DerivedCategory.Q.obj P)) := by
  let T := localReductionModuleTower Y B R π
  let TP := (T.mapHomologicalComplex (.up ℤ)).obj P
  let u := (NatTrans.mapHomologicalComplex (localReductionConstantUnit Y B R π) (.up ℤ)).app P
  let η := (NatTrans.mapHomologicalComplex
    (constLimAdj : uniformConstantTower Y B ⊣ uniformTowerLimit Y B).unit (.up ℤ)).app P
  let Rlim := uniformTowerRlim Y B
  have hcounit : IsIso (localReductionComplexCounit Y B R π P) := by
    rw [localReductionComplexCounit, cochainCounit_app_eq]
    exact (localReductionDerivedData Y B R π).kFlat P hP
  have hU : IsIso ((uniformTowerLimit Y B).rightDerivedFunctorUnitQ TP) :=
    uniformTowerLimit_rightDerivedFunctorUnitQ_isIso_of_epi Y B TP (fun p ↦ (hc p).1)
  have hlim : IsIso (η ≫ ((uniformTowerLimit Y B).mapHomologicalComplex (.up ℤ)).map u) := by
    have (p : ℤ) : IsIso ((η ≫ ((uniformTowerLimit Y B).mapHomologicalComplex
        (.up ℤ)).map u).f p) := by
      obtain ⟨hl⟩ := (hc p).2
      have he : (η ≫ ((uniformTowerLimit Y B).mapHomologicalComplex (.up ℤ)).map u).f p =
          (limit.isoLimitCone ⟨_, hl⟩).inv := by
        apply limit.hom_ext
        intro n
        simp [η, u, constLimAdj, limit.isoLimitCone]
      rw [he]
      infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  have key : (localReductionCompletion Y B R π).app (DerivedCategory.Q.obj P) ≫
      Rlim.map (localReductionComplexCounit Y B R π P) =
      DerivedCategory.Q.map (η ≫ ((uniformTowerLimit Y B).mapHomologicalComplex (.up ℤ)).map u) ≫
        (uniformTowerLimit Y B).rightDerivedFunctorUnitQ TP := by
    have hmap := localReductionConstantMap_app_Q Y B R π P
    dsimp only [localReductionCompletion, NatTrans.comp_app, Functor.whiskerRight_app]
    rw [Category.assoc, ← Functor.map_comp, hmap, uniformTowerAdjunction,
      mapDerivedCategoryRightDerivedAdjunction_unit_app_Q]
    dsimp only [Rlim, uniformTowerRlim]
    simp only [Category.assoc, Functor.map_comp]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Functor.rightDerivedFunctorUnitQ_naturality, ← Category.assoc, ← Functor.map_comp]
  have : IsIso ((localReductionCompletion Y B R π).app (DerivedCategory.Q.obj P) ≫
      Rlim.map (localReductionComplexCounit Y B R π P)) := by
    rw [key]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Rlim.map (localReductionComplexCounit Y B R π P))

end AlgebraicGeometry.Scheme
