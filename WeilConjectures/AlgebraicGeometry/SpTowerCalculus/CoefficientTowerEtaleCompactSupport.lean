/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerEtaleGraph
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerBaseChangeLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerEtaleExtensionLevels

/-!
# The comparison of étale extension with compact support on towers

Let `e : X ⟶ Y` be an étale morphism with a compactification `c = (X ⟶[j] Z ⟶[p] Y)`, and let
`W = Z ×_Y X` with projections `q_Z : W ⟶ Z` and `q : W ⟶ X`. For the recorded operations `o`
on strict varying-coefficient towers, satisfying the compact-support laws, this file constructs
the natural map `η : K ⟶ e^* Rp_* j_! K` on good towers, the tower analogue of
`AlgebraicGeometry.Etale.compactificationEtaleUnit`, and its transpose
`ψ : e_{!,•} K ⟶ Rp_* j_! K` under the étale extension `e_{!,•} ⊣ e^*`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerUnit`: the map
  `K ⟶ q_* q^* K ⟶ q_* q_Z^* j_! K ≅ e^* p_* j_! K` (unit, graph map, inverse base change).
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerComparison`: its transpose
  `e_{!,•} K ⟶ Rp_* j_! K`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Reuse the inherited coefficient-universe sheafification instead of small-site transport.
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e] (c : Compactification e)
  {x : SpTowerShriek.OpenExchange l E b o} (hL : SpTowerShriek.Laws l E b o x)

/-- A good tower, as a bounded below tower. -/
abbrev goodPlus (K : (IsGood l E b X).FullSubcategory) :
    (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E X)).plus.FullSubcategory :=
  ⟨K.obj, K.property.1⟩

/-- **The étale unit of compact support.** The map `K ⟶ e^* Rp_* j_! K` on good towers: the unit
of `q^* ⊣ q_*`, the graph map, and the inverse of the base change map of `p` along `e`. -/
def towerUnit :
    (IsGood l E b X).ι ⟶
      (IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o c ⋙ SpTowerShriek.pull l E b (o.geometry e) where
  app K :=
    haveI := isIso_towerBaseChange_app l E b o e c hL K.obj K.property
    (towerPreUnit l E b o e c hL).app (goodPlus l E b K) ≫
      inv ((towerBaseChange l E b o e c).app
        ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K.obj))
  naturality K K' f := by
    have := isIso_towerBaseChange_app l E b o e c hL K.obj K.property
    have := isIso_towerBaseChange_app l E b o e c hL K'.obj K'.property
    have h₁ := (towerPreUnit l E b o e c hL).naturality
      (ObjectProperty.homMk f.hom : goodPlus l E b K ⟶ goodPlus l E b K')
    have h₂ := (towerBaseChange l E b o e c).naturality
      ((SpTowerShriek.openD l E b (o.openOp c.i)).map f.hom)
    simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ ⊢
    erw [reassoc_of% h₁]
    rw [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [IsIso.eq_inv_comp]
    erw [← reassoc_of% h₂]
    rw [IsIso.hom_inv_id, Category.comp_id]
    rfl

/-- **The comparison of étale extension with compact support.** The natural map
`e_{!,•} K ⟶ Rp_* j_! K` on good towers: the transpose of `towerUnit` under the étale extension
`e_{!,•} ⊣ e^*`. -/
def towerComparison :
    (IsGood l E b X).ι ⋙ (etaleSystemExtension l E b o e).mapDerivedCategory ⟶
      (IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o c :=
  Functor.whiskerRight (towerUnit l E b o e c hL) _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((IsGood l E b X).ι ⋙ SpTowerShriek.F l E b o c)
      (etaleDerivedAdjunction l E b o e).counit ≫
    (Functor.rightUnitor _).hom

theorem towerComparison_app (K : (IsGood l E b X).FullSubcategory) :
    (towerComparison l E b o e c hL).app K =
      ((etaleDerivedAdjunction l E b o e).homEquiv _ _).symm
        ((towerUnit l E b o e c hL).app K) := by
  simp [towerComparison, Adjunction.homEquiv_counit]

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
