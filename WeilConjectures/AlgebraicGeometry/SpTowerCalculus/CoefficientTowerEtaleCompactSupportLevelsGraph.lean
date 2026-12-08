/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerEtaleCompactSupportLevels
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleLowerShriekCompactificationIso

/-!
# Realization of the clopen projection and of the graph map

For a clopen immersion `σ`, the clopen projection `C ⟶ σ_! σ^* C` of towers
(`clopenProjection`) is realized by the unit of `Lσ^* ⊣ Dσ_!`
(`ProEtale.clopenUpperStarLowerShriekAdjunction`). Consequently, for an étale morphism with a
compactification, the tower graph map `towerGraphMap` is realized by the pro-étale graph map
built (`Adjunction.ambiTransfer`) from the realization `towerGraphRealizationIso` of the tower
graph isomorphism.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.realizationSquare_clopenProjection`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.realizationSquare_towerGraphMap`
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

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] {L : D ⥤ C} {S : C ⥤ D}

/-- For adjunctions `L ⊣ S` and `S ⊣ L` whose unit of `S ⊣ L` is a right inverse of the counit
of `L ⊣ S`, the unit of `L ⊣ S` at `T` is the only map `u : T ⟶ S L T` with
`L u` the unit of `S ⊣ L`. -/
theorem eq_unit_app_of_map_eq (adj₁ : L ⊣ S) (adj₂ : S ⊣ L)
    (h : ∀ X, adj₂.unit.app X ≫ adj₁.counit.app X = 𝟙 _) {T : D}
    (u : T ⟶ S.obj (L.obj T)) (hu : L.map u = adj₂.unit.app (L.obj T)) :
    u = adj₁.unit.app T := by
  apply (adj₁.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hu, h,
    adj₁.left_triangle_components]
  rfl

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable {l : ℕ} [Fact l.Prime] {E : Type u} [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {b : SpTowerShriek.Base l E} {o : SpTowerShriek.Operations l E b} {n : ℕ}

namespace RealizationSquare

variable {T : Scheme.{u}} {N₁ N₂ : LevelSheaves l E n T} {K₁ K₂ : SpTowerShriek.D l E T}
  {a₁ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₁ ≅
    (SpTowerShriek.Ev l E T n).obj K₁}
  {a₂ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₂ ≅
    (SpTowerShriek.Ev l E T n).obj K₂}

/-- Every map of towers is realized by the preimage of its conjugate under the realization
equivalence. -/
theorem preimage (x : K₁ ⟶ K₂) :
    RealizationSquare l E b n a₁ a₂
      ((SpTowerShriek.comparisonFiniteRealization l E b T n).preimage
        (a₁.hom ≫ (SpTowerShriek.Ev l E T n).map x ≫ a₂.inv)) x := by
  unfold RealizationSquare
  rw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A map of towers has at most one realization through given realizations. -/
theorem ext {x' y' : N₁ ⟶ N₂} {x : K₁ ⟶ K₂}
    (h₁ : RealizationSquare l E b n a₁ a₂ x' x)
    (h₂ : RealizationSquare l E b n a₁ a₂ y' x) : x' = y' := by
  unfold RealizationSquare at h₁ h₂
  refine (SpTowerShriek.comparisonFiniteRealization l E b T n).map_injective ?_
  rw [← cancel_mono a₂.hom, h₁, h₂]

end RealizationSquare

set_option maxHeartbeats 1000000 in
-- The level operations and the realization use different instance paths for the same derived
-- category, and matching composites across them is slow.
/-- **The clopen projection is realized by the unit of `Lσ^* ⊣ Dσ_!`.** For a clopen immersion
`σ`, the projection `C ⟶ σ_! σ^* C` of a bounded below tower is realized by the unit
`T ⟶ Dσ_! Lσ^* T`. -/
theorem realizationSquare_clopenProjection {X W : Scheme.{u}} (σ : X ⟶ W) [IsOpenImmersion σ]
    [IsClosedImmersion σ] [PreservesFiniteLimits (o.geometry σ).push]
    [PreservesFiniteColimits (o.geometry σ).push] {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x)
    (C : (DerivedCategory.TStructure.t (C := SpTowerShriek.S l E W)).plus.FullSubcategory)
    {T : LevelSheaves l E n W}
    (γ : (SpTowerShriek.comparisonFiniteRealization l E b W n).obj T ≅
      (SpTowerShriek.Ev l E W n).obj C.obj) :
    RealizationSquare l E b n γ (openRealizationIso o σ (pullRealizationIso o σ γ))
      ((clopenUpperStarLowerShriekAdjunction (ULift.{u + 1, u} (SpTowerShriek.R l E n))
        σ).unit.app T)
      ((clopenProjection l E b o σ hL).app C) := by
  have hu := RealizationSquare.preimage (a₁ := γ)
    (a₂ := openRealizationIso o σ (pullRealizationIso o σ γ))
    ((clopenProjection l E b o σ hL).app C)
  have hσ : (SpTowerShriek.pull l E b (o.geometry σ)).map
      ((clopenProjection l E b o σ hL).app C) =
      (o.openOp σ).derivedAdjunction.unit.app
        ((SpTowerShriek.pull l E b (o.geometry σ)).obj C.obj) :=
    pull_map_clopenProjection_app l E b o σ hL C
  have h₂ := realizationSquare_openUnit (o := o) σ (pullRealizationIso o σ γ)
  rw [← hσ] at h₂
  have key := Adjunction.eq_unit_app_of_map_eq
    (clopenUpperStarLowerShriekAdjunction (ULift.{u + 1, u} (SpTowerShriek.R l E n)) σ)
    (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ σ)
    (fun X ↦ by rw [clopenUpperStarLowerShriekAdjunction_counit_app, IsIso.hom_inv_id]) _
    (RealizationSquare.ext (hu.pull σ) h₂)
  rw [← key]
  exact hu

section Graph

variable {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e] (c : Compactification e)
  {K' : LevelSheaves l E n X} {K : SpTowerShriek.D l E X}
  (a : (SpTowerShriek.comparisonFiniteRealization l E b X n).obj K' ≅
    (SpTowerShriek.Ev l E X n).obj K)

variable (o) in
/-- **The realized graph isomorphism.** The isomorphism `Lσ^* Lq^* K' ≅ Lσ^* Lq_Z^* Dj_! K'`
of fixed-scalar complexes realizing the tower graph isomorphism `towerGraphIso` at `K`, through
the realization `a : Ψ K' ≅ Ev_n K`. -/
def towerGraphRealizationIso :
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
        c.selfGraph).leftDerivedFunctor.obj
      ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
        (pullback.snd c.g e)).leftDerivedFunctor.obj K') ≅
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
        c.selfGraph).leftDerivedFunctor.obj
      ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
        (pullback.fst c.g e)).leftDerivedFunctor.obj
          ((openImmersionLowerShriek
            (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
              c.i).mapDerivedCategory.obj
              K')) :=
  (SpTowerShriek.comparisonFiniteRealization l E b X n).preimageIso
    (pullRealizationIso o c.selfGraph (pullRealizationIso o (pullback.snd c.g e) a) ≪≫
      (SpTowerShriek.Ev l E X n).mapIso ((towerGraphIso l E b o e c).app K) ≪≫
      (pullRealizationIso o c.selfGraph
        (pullRealizationIso o (pullback.fst c.g e) (openRealizationIso o c.i a))).symm)

omit [Etale e] in
/-- The realized graph isomorphism realizes the tower graph isomorphism. -/
theorem realizationSquare_towerGraphRealizationIso :
    RealizationSquare l E b n
      (pullRealizationIso o c.selfGraph (pullRealizationIso o (pullback.snd c.g e) a))
      (pullRealizationIso o c.selfGraph
        (pullRealizationIso o (pullback.fst c.g e) (openRealizationIso o c.i a)))
      (towerGraphRealizationIso o e c a).hom ((towerGraphIso l E b o e c).hom.app K) :=
  RealizationSquare.preimage _

set_option maxHeartbeats 1000000 in
-- The level operations and the realization use different instance paths for the same derived
-- category, and matching composites across them is slow.
/-- **The tower graph map is realized by the pro-étale graph map.** The map
`q^* K ⟶ q_Z^* j_! K` of `towerGraphMap` is realized by the `ambiTransfer` of the realized
graph isomorphism. -/
theorem realizationSquare_towerGraphMap {x : SpTowerShriek.OpenExchange l E b o}
    (hL : SpTowerShriek.Laws l E b o x) (hK : DerivedCategory.TStructure.t.plus K) :
    RealizationSquare l E b n (pullRealizationIso o (pullback.snd c.g e) a)
      (pullRealizationIso o (pullback.fst c.g e) (openRealizationIso o c.i a))
      (Adjunction.ambiTransfer
        (clopenUpperStarLowerShriekAdjunction (ULift.{u + 1, u} (SpTowerShriek.R l E n))
          c.selfGraph)
        (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ c.selfGraph)
        (towerGraphRealizationIso o e c a).hom)
      ((towerGraphMap l E b o e c hL).app ⟨K, hK⟩) := by
  have := (preservesFiniteLimits_and_preservesFiniteColimits_push l E b o c.selfGraph hL).1
  have := (preservesFiniteLimits_and_preservesFiniteColimits_push l E b o c.selfGraph hL).2
  have h₁ := realizationSquare_clopenProjection c.selfGraph hL
    ((graphPullPlus l E b o e c).obj ⟨K, hK⟩) (pullRealizationIso o (pullback.snd c.g e) a)
  have h₂ := RealizationSquare.openD (o := o) c.selfGraph
    (realizationSquare_towerGraphRealizationIso (o := o) e c a)
  have h₃ := realizationSquare_openCounit (o := o) c.selfGraph
    (pullRealizationIso o (pullback.fst c.g e) (openRealizationIso o c.i a))
  exact h₁.comp (h₂.comp h₃)

end Graph

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
