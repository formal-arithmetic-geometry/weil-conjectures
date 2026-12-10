/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineLevels
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
public import WeilConjectures.CategoryTheory.Adjunction.RepresentingPairRescale

/-!
# Representing pairs of tower counits after an endomorphism of the target

Let `q : P = ℙ¹_S ⟶ S` be the projective line and `ε : Rq_{*,•} (G K) ⟶ K` any tower map on
levelwise constructible towers, `G = q^*(-)(1)[2]`. For a constructible complex `M` of finite Tor
dimension at level `n`, consider the level `n` map `ε_n : Rq_*((G (L_n M))_n) ⟶ (L_n M)_n`. We
show that `(G (L_n M))_n` with `ε_n` is a representing pair (`β ↦ Rq_*(β) ≫ ε_n` is bijective on
constructible complexes of finite Tor dimension) as soon as `ε_n ≫ e` is one, for any
endomorphism `e` of `(L_n M)_n` (`bijective_levelCounit_of_bijective_comp`).

The point is that every endomorphism of `(L_n M)_n` is level `n` of an endomorphism `φ` of the
tower `L_n M`, since `L_n` is left adjoint to level `n` evaluation with invertible unit, so that
naturality of `ε` intertwines `e` with level `n` of `G φ`
(`CategoryTheory.Functor.bijective_map_comp_of_bijective_map_comp_comp`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

section ProjectiveLine

variable (S : Scheme.{u})

omit [Fact l.Prime] in
/-- If `ℓ` is invertible in the field `k`, it is invertible on every scheme over `k`. -/
private theorem isUnit_natCast_of_hom' (k : Type u) [Field k] [NeZero (l : k)] {T : Scheme.{u}}
    (f : T ⟶ Spec (.of k)) : IsUnit (l : Γ(T, ⊤)) := by
  simpa only [map_natCast] using (isUnit_iff_ne_zero.2 (NeZero.ne (l : k))).map
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

/-- Every endomorphism of level `n` of the tower `L_n M` extended from level `n` is level `n` of
an endomorphism of `L_n M`. -/
theorem exists_levelExtension_endomorphism (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    (n : ℕ) (M : proEtaleDerivedCategory S (SpTowerShriek.R l E n))
    (e : (spDerivedCoefficientEvaluation l E S (q.abelian S) n).obj
        ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M) ⟶
      (spDerivedCoefficientEvaluation l E S (q.abelian S) n).obj
        ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) :
    ∃ φ : (spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M ⟶
        (spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M,
      (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map φ = e := by
  let adj := spDerivedCoefficientLevelAdjunction l E S (q.abelian S) n
  have := spDerivedCoefficientEvaluation_isIso_unit l E S (q.abelian S) adj
  refine ⟨(adj.homEquiv _ _).symm (adj.unit.app M ≫ e), ?_⟩
  have h := adj.homEquiv_unit M _ ((adj.homEquiv _ _).symm (adj.unit.app M ≫ e))
  rw [Equiv.apply_symm_apply] at h
  exact (cancel_epi (adj.unit.app M)).1 h.symm

/-- **Representing pairs of tower counits after an endomorphism.** For any tower map
`ε : Rq_{*,•} (G K) ⟶ K` on levelwise constructible towers, and any endomorphism `e` of level `n`
of the tower `L_n M` extended from a constructible complex `M` of finite Tor dimension at level
`n`: if `β ↦ Rq_*(β) ≫ (ε_{L_n M})_n ≫ e` is bijective on constructible complexes of finite Tor
dimension, then so is `β ↦ Rq_*(β) ≫ (ε_{L_n M})_n`. -/
theorem bijective_levelCounit_of_bijective_comp (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b)
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    {c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)} (t : Twisting l E c)
    (ε : (levelwiseConstructibleTowers l E b q S).ι ⋙
        twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t ⋙
          F l E b o q (projectiveLineCompactification S) ⟶
            (levelwiseConstructibleTowers l E b q S).ι)
    (n : ℕ) (M : proEtaleDerivedCategory S (SpTowerShriek.R l E n))
    (hM : spFiniteConstructibleTor S (SpTowerShriek.R l E n) M)
    (e : (spDerivedCoefficientEvaluation l E S (q.abelian S) n).obj
        ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M) ⟶
      (spDerivedCoefficientEvaluation l E S (q.abelian S) n).obj
        ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M))
    (h : ∀ N : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n),
      spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) N →
      Function.Bijective fun β : N ⟶ (spDerivedCoefficientEvaluation l E
          ℙ(Option (ULift.{u} (Fin 1)); S) (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj
            ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj
              ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) ↦
        (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map β ≫
          (compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).inv.app
            ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj
              ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) ≫
          (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map (ε.app
            ⟨_, levelwiseConstructibleTowers_of_constructible l E b q
              (spConstructibleTorTowers_levelExtension_obj l E (q.abelian S) k n M hM)⟩) ≫ e)
    (N : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n))
    (hN : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) N) :
    Function.Bijective fun β : N ⟶ (spDerivedCoefficientEvaluation l E
        ℙ(Option (ULift.{u} (Fin 1)); S) (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj
          ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj
            ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) ↦
      (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map β ≫
        (compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).inv.app
          ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj
            ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) ≫
        (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map (ε.app
          ⟨_, levelwiseConstructibleTowers_of_constructible l E b q
            (spConstructibleTorTowers_levelExtension_obj l E (q.abelian S) k n M hM)⟩) := by
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let K := (spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M
  let hK := levelwiseConstructibleTowers_of_constructible l E b q
    (spConstructibleTorTowers_levelExtension_obj l E (q.abelian S) k n M hM)
  let G := twistedPullback l E b o q (P ↘ S) t
  let CSE := compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n
  have hP : IsUnit (l : Γ(P, ⊤)) := isUnit_natCast_of_hom' l k (P ↘ S ≫ S ↘ Spec (.of k))
  obtain ⟨φ, hφ⟩ := exists_levelExtension_endomorphism l E S b q n M e
  have hnat : (F l E b o q (projectiveLineCompactification S)).map (G.map φ) ≫ ε.app ⟨K, hK⟩ =
      ε.app ⟨K, hK⟩ ≫ φ :=
    ε.naturality (ObjectProperty.homMk (P := levelwiseConstructibleTowers l E b q S)
      (X := ⟨K, hK⟩) (Y := ⟨K, hK⟩) φ)
  have hCSE : (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map
        ((spDerivedCoefficientEvaluation l E P (q.abelian P) n).map (G.map φ)) ≫
        CSE.inv.app (G.obj K) =
      CSE.inv.app (G.obj K) ≫ (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map
        ((F l E b o q (projectiveLineCompactification S)).map (G.map φ)) :=
    CSE.inv.naturality (G.map φ)
  have hγ : (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map
        ((spDerivedCoefficientEvaluation l E P (q.abelian P) n).map (G.map φ)) ≫
      CSE.inv.app (G.obj K) ≫ (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map
        (ε.app ⟨K, hK⟩) =
      (CSE.inv.app (G.obj K) ≫ (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map
        (ε.app ⟨K, hK⟩)) ≫ e := by
    rw [← Category.assoc]
    erw [hCSE]
    rw [Category.assoc, ← Functor.map_comp, hnat, Functor.map_comp, hφ, Category.assoc]
  have hX : spFiniteConstructibleTor P (SpTowerShriek.R l E n)
      ((spDerivedCoefficientEvaluation l E P (q.abelian P) n).obj (G.obj K)) :=
    spFiniteConstructibleTor_of_iso _
      ((twistedPullbackEvaluationIso l E b o q (P ↘ S) hP t n).app K).symm
      (spFiniteConstructibleTor_levelTwistedPullback l E (P ↘ S) hP c n (hK n))
  exact Functor.bijective_map_comp_of_bijective_map_comp_comp
    (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n) _ _ e hγ
    (by simpa using h _ hX) (by simpa using h N hN)

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
