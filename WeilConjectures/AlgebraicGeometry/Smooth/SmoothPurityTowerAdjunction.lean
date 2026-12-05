/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Basic
public import WeilConjectures.CategoryTheory.Triangulated.BrownRepresentability.Localization
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension

/-!
# The adjunction `Rf_! ⊣ f^!` on constructible towers

Let `E/ℚ_ℓ` be finite and `k` a field in which `ℓ` is invertible. For a smooth morphism
`f : X ⟶ Y` of separated `k`-schemes of finite type, we state that the compactly supported
direct image `Rf_{!,•}` on constructible towers `Dctf(-, 𝒪_E/ℓ^•)` has a right adjoint `f^!_•`,
computed level by level by the finite exceptional inverse images: at level `n` its counit is the
finite counit, so `(f^!_• C_•)_n ≃ f^!_{𝒪_E/ℓⁿ} C_n`.

The statement is made in the tower calculus of
`WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces`: the
constructible tower categories are `SpTowerCalculus.C`, and `Rf_{!,•}` restricted to them is
`SpTowerCalculus.restrictedSupport` (for the compactification `c` of `f`). The level `n`
assertion is phrased with representing pairs: the
level `n` of `f^!_• K_•`, with the level `n` of the counit, represents `Hom(Rf_!(-), K_n)` on
`D^b_ctf(X, 𝒪_E/ℓ^{n+1})`. By uniqueness of representing pairs this identifies the level with the
finite exceptional inverse image and the level counit with the finite counit.

## Main statement

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_adjunction_restrictedSupport`: the
  adjunction `Rf_{!,•} ⊣ f^!_•` on constructible towers, computed level by level.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.bijective_reductionCompactSupport_map_comp`: the
  levels of a representing pair on constructible towers are representing pairs on
  `D^b_ctf(X, 𝒪_E/ℓ^{n+1})`.

## Implementation details

The adjunction is assembled from pointwise representing pairs
(`exists_bijective_restrictedSupport_map_comp`). Their levels are handled by testing against the
left adjoint `L_n` of level evaluation (`spDerivedCoefficientLevelAdjunction`):
`Hom(M, H_n) = Hom(L_n M, H)`, `L_n M` is a constructible tower, and `Rf_{!,•}` commutes with
`L_n` on `D^b_ctf`. The existence of the representing pairs (the trace map of the projective line
and the gluing of local adjunctions in the topos of towers) and the commutation of compact support
with `L_n` are not formalised.
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- **Existence of `f^!_•` on constructible towers, pointwise.** For `f : X ⟶ Y` smooth, separated
and of finite type over a field `k` in which `ℓ` is invertible, every constructible tower `K` on
`Y` admits a representing pair for `Hom(Rf_{!,•}(-), K)` on constructible towers on `X`: an
object `H` with a morphism `ε : Rf_{!,•} H ⟶ K` such that `β ↦ ε ∘ Rf_{!,•}(β)` is a bijection
`Hom(M, H) ≃ Hom(Rf_{!,•} M, K)` for every constructible tower `M`. -/
theorem exists_bijective_restrictedSupport_map_comp (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (x : SpTowerShriek.OpenExchange l E b o) (_hL : SpTowerShriek.Laws l E b o x)
    (q : Coordinates l E b) (h : Preservation l E k b o q) {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Smooth f]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (c : Compactification f)
    (K : C l E b q Y) :
    ∃ (H : C l E b q X) (ε : (restrictedSupport l E k b o q h f c).obj H ⟶ K),
      ∀ M : C l E b q X, Function.Bijective fun β : M ⟶ H ↦
        (restrictedSupport l E k b o q h f c).map β ≫ ε := by
  sorry

/-- **Compact support commutes with the left adjoints of level evaluation.** For `f : X ⟶ Y`
separated and of finite type over a field `k` in which `ℓ` is invertible, and left adjoints `L`,
`L'` of the level `n` evaluations on `X` and `Y`, the mate
`L' (Rf_! M) ⟶ Rf_{!,•} (L M)` of the level `n` comparison of compact support is an
isomorphism for every `M` in `D^b_ctf(X, 𝒪_E/ℓ^{n+1})`. -/
theorem isIso_homEquiv_symm_reductionCompactSupport_map_unit (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (x : SpTowerShriek.OpenExchange l E b o) (_hL : SpTowerShriek.Laws l E b o x)
    (q : Coordinates l E b) {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (c : Compactification f) (n : ℕ)
    (v : Evaluation l E b o q c n)
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E X (q.abelian X)}
    {L' : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (a : L ⊣ spDerivedCoefficientEvaluation l E X (q.abelian X) n)
    (a' : L' ⊣ spDerivedCoefficientEvaluation l E Y (q.abelian Y) n)
    (M : proEtaleDerivedCategory X (SpTowerShriek.R l E n))
    (_hM : spFiniteConstructibleTor X (SpTowerShriek.R l E n) M) :
    IsIso ((a'.homEquiv _ _).symm
      ((reductionCompactSupport (SpTowerShriek.R l E n) c.i c.g).map (a.unit.app M) ≫
        v.comparison.inv.app (L.obj M))) := by
  sorry

/-- **Levels of a representing pair.** If `ε : Rf_{!,•} H ⟶ K` is a representing pair for
`Hom(Rf_{!,•}(-), K)` on constructible towers, then for every level `n` the pair formed by `H_n`
and the level `n` of `ε` represents `Hom(Rf_!(-), K_n)` on `D^b_ctf(X, 𝒪_E/ℓ^{n+1})`. -/
theorem bijective_reductionCompactSupport_map_comp (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (x : SpTowerShriek.OpenExchange l E b o) (hL : SpTowerShriek.Laws l E b o x)
    (q : Coordinates l E b) (h : Preservation l E k b o q) {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (c : Compactification f)
    (n : ℕ) (v : Evaluation l E b o q c n) {K : C l E b q Y} {H : C l E b q X}
    (ε : (restrictedSupport l E k b o q h f c).obj H ⟶ K)
    (hε : ∀ M : C l E b q X, Function.Bijective fun β : M ⟶ H ↦
      (restrictedSupport l E k b o q h f c).map β ≫ ε)
    (M : proEtaleDerivedCategory X (SpTowerShriek.R l E n))
    (hM : spFiniteConstructibleTor X (SpTowerShriek.R l E n) M) :
    Function.Bijective fun β : M ⟶ (spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj
        H.obj ↦
      (reductionCompactSupport (SpTowerShriek.R l E n) c.i c.g).map β ≫
        v.comparison.inv.app H.obj ≫
        (spDerivedCoefficientEvaluation l E Y (q.abelian Y) n).map ε.hom := by
  let a := spDerivedCoefficientLevelAdjunction l E X (q.abelian X) n
  let a' := spDerivedCoefficientLevelAdjunction l E Y (q.abelian Y) n
  refine Adjunction.bijective_map_comp_inv_app_comp_map v.comparison a a' ε.hom M ?_
    (isIso_homEquiv_symm_reductionCompactSupport_map_unit l E k b o x hL q f c n v a a' M hM)
  let M' : C l E b q X :=
    ⟨_, spConstructibleTorTowers_levelExtension_obj l E (q.abelian X) k n M hM⟩
  exact (ObjectProperty.fullyFaithfulι _).homEquiv.bijective.comp
    ((hε M').comp (ObjectProperty.fullyFaithfulι _).homEquiv.symm.bijective)

/-- **The adjunction `Rf_{!,•} ⊣ f^!_•` on constructible towers.** For `f : X ⟶ Y` smooth,
separated and of finite type over a field `k` in which `ℓ` is invertible, and a compactification
`c` of `f`, the compactly supported direct image on constructible towers has a right adjoint `G`
whose levels are the finite exceptional inverse images: for every constructible tower `K` on `Y`
and every level `n`, the pair consisting of `(G K)_n` and the level `n` of the counit
`Rf_{!,•} (G K) ⟶ K` represents `Hom(Rf_!(-), K_n)` on `D^b_ctf(X, 𝒪_E/ℓ^{n+1})`, that is
`β ↦ ε_n ∘ Rf_!(β)` is a bijection `Hom(M, (G K)_n) ≃ Hom(Rf_! M, K_n)`. -/
theorem exists_adjunction_restrictedSupport (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (x : SpTowerShriek.OpenExchange l E b o) (hL : SpTowerShriek.Laws l E b o x)
    (q : Coordinates l E b) (h : Preservation l E k b o q) {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Smooth f]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (c : Compactification f)
    (v : ∀ n : ℕ, Evaluation l E b o q c n) :
    ∃ (G : C l E b q Y ⥤ C l E b q X) (adj : restrictedSupport l E k b o q h f c ⊣ G),
      ∀ (K : C l E b q Y) (n : ℕ) (M : proEtaleDerivedCategory X (SpTowerShriek.R l E n)),
        spFiniteConstructibleTor X (SpTowerShriek.R l E n) M →
        Function.Bijective fun β : M ⟶
            (spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj (G.obj K).obj ↦
          (reductionCompactSupport (SpTowerShriek.R l E n) c.i c.g).map β ≫
            (v n).comparison.inv.app (G.obj K).obj ≫
            (spDerivedCoefficientEvaluation l E Y (q.abelian Y) n).map (adj.counit.app K).hom := by
  choose H ε hε using exists_bijective_restrictedSupport_map_comp l E k b o x hL q h f c
  have := (restrictedSupport l E k b o q h f c).isLeftAdjoint_of_bijective ε fun K M ↦ hε K M
  let adj := Adjunction.ofIsLeftAdjoint (restrictedSupport l E k b o q h f c)
  refine ⟨_, adj, fun K n M hM ↦ ?_⟩
  exact bijective_reductionCompactSupport_map_comp l E k b o x hL q h f c n (v n)
    (adj.counit.app K) (fun M ↦ adj.bijective_map_comp_counit M K) M hM

end AlgebraicGeometry.ProEtale.SpTowerCalculus
