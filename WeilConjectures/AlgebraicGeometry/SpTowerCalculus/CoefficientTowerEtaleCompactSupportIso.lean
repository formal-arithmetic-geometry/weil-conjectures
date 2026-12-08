/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerEtaleCompactSupport
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerEtaleCompactSupportLevelsGraph

/-!
# The comparison of étale extension with compact support on towers is invertible

Let `e : X ⟶ Y` be étale with a compactification `c`. On good towers `K`, the comparison
`e_{!,•} K ⟶ Rp_* j_! K` (`towerComparison`) is an isomorphism.

At each level `n`, choose an étale origin `K'` of `K`, realized by `a : Ψ K' ≅ Ev_n K`. The
tower unit `towerUnit` is realized (`realizationSquare_towerUnit`) by the pro-étale unit
`ProEtale.compactificationEtaleUnitOfGraphIso` built from the realized graph isomorphism
`towerGraphRealizationIso`: the unit of `q^* ⊣ q_*`, the graph map and the base change map
are realized by their pro-étale counterparts. By
`etaleDerivedAdjunction_homEquiv_symm_coordinates`, the level `n` of `towerComparison` is
then, up to isomorphisms, the transpose of this unit under `De_! ⊣ Le^*`, which is an
isomorphism (`ProEtale.isIso_homEquiv_symm_compactificationEtaleUnitOfGraphIso`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_towerComparison_app`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_towerComparison`
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Reuse the inherited coefficient-universe sheafification instead of small-site transport.
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e] (c : Compactification e)
  {x : SpTowerShriek.OpenExchange l E b o} (hL : SpTowerShriek.Laws l E b o x)

/-- The tower unit is the unit of `q^* ⊣ q_*`, the direct image of the graph map, and the
inverse of the base change map. -/
theorem towerUnit_app (K : (IsGood l E b X).FullSubcategory) :
    (towerUnit l E b o e c hL).app K =
      (SpTowerShriek.adjunction l E b (o.geometry (pullback.snd c.g e))).unit.app K.obj ≫
        (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).map
          ((towerGraphMap l E b o e c hL).app (goodPlus l E b K)) ≫
        haveI := isIso_towerBaseChange_app l E b o e c hL K.obj K.property
        inv ((towerBaseChange l E b o e c).app
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K.obj)) := by
  simp [towerUnit, towerPreUnit]


/-- **The tower unit is realized by the pro-étale unit.** If `a : Ψ K' ≅ Ev_n K` realizes a
good tower `K` by a complex `K'` bounded below of étale origin, the tower unit
`K ⟶ e^* Rp_* j_! K` is realized by the pro-étale unit built from the realized graph
isomorphism. -/
theorem realizationSquare_towerUnit (K : (IsGood l E b X).FullSubcategory) {n : ℕ}
    [Finite (ULift.{u + 1, u} (SpTowerShriek.R l E n))]
    {K' : LevelSheaves l E n X}
    (hK' : DerivedCategory.plusEtaleOrigin
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) X K')
    (a : (SpTowerShriek.comparisonFiniteRealization l E b X n).obj K' ≅
      (SpTowerShriek.Ev l E X n).obj K.obj) :
    RealizationSquare l E b n a
      (pullRealizationIso o e (pushRealizationIso o c.g (openRealizationIso o c.i a)))
      (compactificationEtaleUnitOfGraphIso (ULift.{u + 1, u} (SpTowerShriek.R l E n)) e c
        ⟨K', hK'⟩ (towerGraphRealizationIso o e c a))
      ((towerUnit l E b o e c hL).app K) := by
  have := isIso_towerBaseChange_app l E b o e c hL K.obj K.property
  have := isIso_derivedBaseChangeMap_app_compactification (ULift.{u + 1, u} (SpTowerShriek.R l E n))
    e c ⟨K', hK'⟩
  have h₁ := realizationSquare_unit (o := o) (pullback.snd c.g e) a
  have h₂ := RealizationSquare.push (o := o) (pullback.snd c.g e)
    (realizationSquare_towerGraphMap e c a hL K.property.1)
  have h₃ := (realizationSquare_baseChange (o := o) e c (openRealizationIso o c.i a)).inv
  rw [towerUnit_app]
  exact h₁.comp (h₂.comp h₃)

/-- Cancelling the last factor of `hsq` in `isIso_towerComparison_app`, over abstract
morphisms, so that it is checked without unfolding the realization functors. -/
private lemma comp_eq_comp_hom_of_comp_inv_eq {C : Type*} [Category C] {x₀ x₁ x₂ x₃ y w : C}
    {A : x₀ ⟶ x₁} {B : x₁ ⟶ x₂} {D : x₂ ⟶ x₃} {q : x₃ ⟶ y} {r : x₀ ⟶ w} {U : w ⟶ y}
    {p : y ⟶ x₃} (h : A ≫ B ≫ D ≫ q = r ≫ U) (hqp : q ≫ p = 𝟙 x₃) :
    A ≫ B ≫ D = r ≫ U ≫ p := by
  rw [← reassoc_of% h, hqp, Category.comp_id]

/-- **The comparison of étale extension with compact support is invertible on good towers.**
At each level, it is the transpose under `De_! ⊣ Le^*` of the pro-étale unit realizing the
tower unit, up to isomorphisms, and that transpose is invertible. -/
theorem isIso_towerComparison_app (K : (IsGood l E b X).FullSubcategory) :
    IsIso ((towerComparison l E b o e c hL).app K) := by
  rw [towerComparison_app, hL.detects]
  intro n
  obtain ⟨og⟩ := K.property.2 n
  have : Finite (ULift.{u + 1, u} (SpTowerShriek.R l E n)) := by
    have := b.finite n
    infer_instance
  have hK' : DerivedCategory.plusEtaleOrigin
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) X og.level.obj :=
    (DerivedCategory.plusEtaleOrigin _ X).prop_of_iso og.witness.iso
      (DerivedCategory.plusEtaleOrigin_mapDerivedCategory_obj og.witness.complex.property)
  have hsq := realizationSquare_towerUnit l E b o e c hL K hK' og.realization
  unfold RealizationSquare at hsq
  simp only [pullRealizationIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_inv] at hsq
  have H := etaleDerivedAdjunction_homEquiv_symm_coordinates l E b o e n
    ((towerUnit l E b o e c hL).app K) og.realization
    (pushRealizationIso o c.g (openRealizationIso o c.i og.realization))
    (compactificationEtaleUnitOfGraphIso (ULift.{u + 1, u} (SpTowerShriek.R l E n)) e c
      ⟨_, hK'⟩ (towerGraphRealizationIso o e c og.realization))
    (comp_eq_comp_hom_of_comp_inv_eq hsq (Iso.inv_hom_id_app _ _))
  erw [H]
  have := isIso_homEquiv_symm_compactificationEtaleUnitOfGraphIso
    (ULift.{u + 1, u} (SpTowerShriek.R l E n)) e c ⟨_, hK'⟩
    (towerGraphRealizationIso o e c og.realization)
  have := Functor.map_isIso (SpTowerShriek.comparisonFiniteRealization l E b Y n)
    (((derivedWeaklyEtaleLowerShriekAdjunction (ULift.{u + 1, u} (SpTowerShriek.R l E n))
      e).homEquiv _ _).symm (compactificationEtaleUnitOfGraphIso
        (ULift.{u + 1, u} (SpTowerShriek.R l E n)) e c ⟨_, hK'⟩
        (towerGraphRealizationIso o e c og.realization)))
  refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)))

/-- **The comparison of étale extension with compact support is an isomorphism** on good
towers. -/
instance isIso_towerComparison : IsIso (towerComparison l E b o e c hL) :=
  (NatTrans.isIso_iff_isIso_app _).2 (isIso_towerComparison_app l E b o e c hL)

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
