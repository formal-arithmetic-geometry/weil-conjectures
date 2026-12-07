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
public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekLevelExtensionReduction
public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekProperReduction
public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekProperScalarIsIso
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerGluing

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
`L_n` on `D^b_ctf`.

The commutation of compact support with `L_n` is checked level by level
(`spDerivedCoefficientEvaluation_isIso_iff`). Above level `n` both sides vanish. At level `n` the
units of `L_n ⊣ Ev_n` are invertible, so the level `n` of the mate is the invertible map
`Rf_!(η_M) ≫ c⁻¹`. Below level `n` the level `n` statement is transported down by the reduction
maps `ρ : C_n ⊗^L 𝒪_E/ℓ^{m+1} ⟶ C_m` of strict systems, which are natural
(`isIso_spDerivedCoefficientEvaluation_map_of_isIso_of_le`). The reduction of `L_n N` is
invertible. The reduction of `Rf_{!,•}(L_n M) = Rg_*(j_!(L_n M))` is invertible since
`j_!(L_n M) ≅ L_n(j_! M)` has invertible reduction and the proper coefficient-change comparison
is invertible at `j_! M` for `M` in `D^b_ctf` (`SpShriekTransition.isIso_reduction_push`,
`SpShriekTransition.isIso_directImageScalarComparison_app_extensionByZero`).

The representing pairs are glued from étale charts over affine spaces in
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerGluing`
(`hasRepresentingPair_of_smooth`).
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
  obtain ⟨H, hH, ε, hε⟩ := hasRepresentingPair_of_smooth l E k b o x _hL q h f c K.property
  refine ⟨⟨H, hH⟩, ObjectProperty.homMk ε, fun M ↦ ⟨fun β₁ β₂ hβ ↦ ?_, fun φ ↦ ?_⟩⟩
  · exact ObjectProperty.hom_ext _ ((hε M.obj M.property).1 (congrArg (·.hom) hβ))
  · obtain ⟨β, hβ⟩ := (hε M.obj M.property).2 φ.hom
    exact ⟨ObjectProperty.homMk β, ObjectProperty.hom_ext _ hβ⟩

/-- **Compact support commutes with `L_n` at level `n`.** For left adjoints `L`, `L'` of the
level `n` evaluations, the level `n` of the mate `L' (Rf_! M) ⟶ Rf_{!,•} (L M)` of the level `n`
comparison of compact support is an isomorphism, since the units of `L ⊣ Ev_n` and
`L' ⊣ Ev_n` are invertible. -/
theorem isIso_spDerivedCoefficientEvaluation_map_homEquiv_symm_self
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) (n : ℕ)
    (v : Evaluation l E b o q c n)
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E X (q.abelian X)}
    {L' : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (a : L ⊣ spDerivedCoefficientEvaluation l E X (q.abelian X) n)
    (a' : L' ⊣ spDerivedCoefficientEvaluation l E Y (q.abelian Y) n)
    (M : proEtaleDerivedCategory X (SpTowerShriek.R l E n)) :
    IsIso ((spDerivedCoefficientEvaluation l E Y (q.abelian Y) n).map ((a'.homEquiv _ _).symm
      ((reductionCompactSupport (SpTowerShriek.R l E n) c.i c.g).map (a.unit.app M) ≫
        v.comparison.inv.app (L.obj M)))) := by
  have := spDerivedCoefficientEvaluation_isIso_unit l E X (q.abelian X) a
  have := spDerivedCoefficientEvaluation_isIso_unit l E Y (q.abelian Y) a'
  have h := a'.homEquiv_unit _ _ ((a'.homEquiv _ _).symm
    ((reductionCompactSupport (SpTowerShriek.R l E n) c.i c.g).map (a.unit.app M) ≫
      v.comparison.inv.app (L.obj M)))
  rw [Equiv.apply_symm_apply] at h
  have : IsIso (a'.unit.app _ ≫ (spDerivedCoefficientEvaluation l E Y (q.abelian Y) n).map
      ((a'.homEquiv _ _).symm
        ((reductionCompactSupport (SpTowerShriek.R l E n) c.i c.g).map (a.unit.app M) ≫
          v.comparison.inv.app (L.obj M)))) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_left (a'.unit.app _) _

/-- **Transport of invertibility to lower levels.** Let `L`, `L'` be left adjoints of the level
`n` evaluations on `X` and `Y`, and `M` an object of `D^b_ctf(X, 𝒪_E/ℓ^{n+1})`. An arrow
`φ : L' N ⟶ Rf_{!,•} (L M)` which is invertible at level `n` is invertible at every level
`m ≤ n`: in strict system coordinates, the reduction maps from level `n` to level `m` of the
source and of the target are invertible, and they are natural. -/
theorem isIso_spDerivedCoefficientEvaluation_map_of_isIso_of_le
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) {n : ℕ}
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E X (q.abelian X)}
    {L' : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E Y (q.abelian Y)}
    (a : L ⊣ spDerivedCoefficientEvaluation l E X (q.abelian X) n)
    (a' : L' ⊣ spDerivedCoefficientEvaluation l E Y (q.abelian Y) n)
    (M : proEtaleDerivedCategory X (SpTowerShriek.R l E n))
    (hM : spFiniteConstructibleTor X (SpTowerShriek.R l E n) M)
    (N : proEtaleDerivedCategory Y (SpTowerShriek.R l E n))
    (φ : L'.obj N ⟶ (F l E b o q c).obj (L.obj M))
    [hφ : IsIso ((spDerivedCoefficientEvaluation l E Y (q.abelian Y) n).map φ)]
    {m : ℕ} (hm : m ≤ n) :
    IsIso ((spDerivedCoefficientEvaluation l E Y (q.abelian Y) m).map φ) := by
  let aX := realizationLevelAdjunction l E b q X a
  let aZ := realizationLevelAdjunction l E b q c.Z
    (spDerivedCoefficientLevelAdjunction l E c.Z (q.abelian c.Z) n)
  have := isIso_realizationLevelAdjunction_unit l E b q X a
  have := isIso_realizationLevelAdjunction_unit l E b q Y a'
  have := isIso_realizationLevelAdjunction_unit l E b q c.Z
    (spDerivedCoefficientLevelAdjunction l E c.Z (q.abelian c.Z) n)
  let C := (realization l E b X (q.abelian X)).functor.obj (L.obj M)
  let ε := (realization l E b Y (q.abelian Y)).counitIso.hom.app
    ((SpTowerShriek.F l E b o c).obj C)
  have hN := SpShriekTransition.isIso_reduction_openD_obj l E b o c.i hm aX aZ M
  have hχ : IsIso ((directImageScalarComparison (SpShriekTransition.quotientMap l E hm) c.g).app
      ((SpTowerShriek.Ev l E c.Z n).obj ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C))) :=
    (NatTrans.isIso_app_iff_of_iso _
      ((sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) c.i).mapIso (asIso (aX.unit.app M)) ≪≫
        ((SpTowerShriek.openEvaluation l E b (o.openOp c.i) n).app C).symm)).1
      (SpShriekTransition.isIso_directImageScalarComparison_app_extensionByZero l E c hm M hM)
  have : IsIso (WeilConjectures.SemilinearSections.reduction (ProEt.topology Y)
      (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) hm ((b.calculus Y).scalar hm)
      ((𝟭 (SpTowerShriek.D l E Y)).obj ((SpTowerShriek.F l E b o c).obj C))) :=
    SpShriekTransition.isIso_reduction_push l E b o c.g hm _ hN hχ
  have : IsIso (WeilConjectures.SemilinearSections.reduction (ProEt.topology Y)
      (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) hm ((b.calculus Y).scalar hm)
      ((realization l E b Y (q.abelian Y)).functor.obj (L'.obj N))) :=
    WeilConjectures.SemilinearSections.isIso_reduction_obj_of_isIso_unit.{u + 1, u, u + 1}
      _ _ _ hm _ (L := L' ⋙ (realization l E b Y (q.abelian Y)).functor)
      (realizationLevelAdjunction l E b q Y a') N
  have : IsIso ((SpTowerShriek.Ev l E Y n).map
      ((realization l E b Y (q.abelian Y)).functor.map φ ≫ ε)) := by
    have := (NatIso.isIso_map_iff (levelComparison l E b q Y n) φ).2 hφ
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' this inferInstance
  have := WeilConjectures.SemilinearSections.isIso_e_map_of_isIso_reduction.{u + 1, u, u + 1}
    _ _ _ hm ((b.calculus Y).scalar hm)
    ((realization l E b Y (q.abelian Y)).functor.map φ ≫ ε)
  rw [Functor.map_comp] at this
  have := IsIso.of_isIso_comp_right
    ((SpTowerShriek.Ev l E Y m).map ((realization l E b Y (q.abelian Y)).functor.map φ))
    ((SpTowerShriek.Ev l E Y m).map ε)
  exact (NatIso.isIso_map_iff (levelComparison l E b q Y m) φ).1 this

/-- The levels above `n` of `Rf_{!,•} (L M)` vanish, for `L` a left adjoint of level `n`
evaluation. -/
theorem isZero_spDerivedCoefficientEvaluation_compactSupport_obj_of_lt
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
    {m n : ℕ} (hm : n < m)
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E X (q.abelian X)}
    (a : L ⊣ spDerivedCoefficientEvaluation l E X (q.abelian X) n)
    (M : proEtaleDerivedCategory X (SpTowerShriek.R l E n)) :
    Limits.IsZero ((spDerivedCoefficientEvaluation l E Y (q.abelian Y) m).obj
      ((F l E b o q c).obj (L.obj M))) := by
  have hz : Limits.IsZero ((SpTowerShriek.Ev l E X m).obj
      ((realization l E b X (q.abelian X)).functor.obj (L.obj M))) :=
    (isZero_spDerivedCoefficientEvaluation_obj_of_lt l E X (q.abelian X) hm a M).of_iso
      ((levelComparison l E b q X m).app (L.obj M))
  refine (Functor.map_isZero (SpTowerShriek.finiteF l E b c m) hz).of_iso ?_
  exact (levelComparison l E b q Y m).symm.app ((F l E b o q c).obj (L.obj M)) ≪≫
    (SpTowerShriek.Ev l E Y m).mapIso ((realization l E b Y (q.abelian Y)).counitIso.app
      ((SpTowerShriek.F l E b o c).obj
        ((realization l E b X (q.abelian X)).functor.obj (L.obj M)))) ≪≫
    (SpTowerShriek.Fcomparison l E b o c m).app
      ((realization l E b X (q.abelian X)).functor.obj (L.obj M))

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
    (hM : spFiniteConstructibleTor X (SpTowerShriek.R l E n) M) :
    IsIso ((a'.homEquiv _ _).symm
      ((reductionCompactSupport (SpTowerShriek.R l E n) c.i c.g).map (a.unit.app M) ≫
        v.comparison.inv.app (L.obj M))) := by
  rw [spDerivedCoefficientEvaluation_isIso_iff]
  intro m
  rcases le_or_gt m n with hm | hm
  · have := isIso_spDerivedCoefficientEvaluation_map_homEquiv_symm_self l E b o q c n v a a' M
    exact isIso_spDerivedCoefficientEvaluation_map_of_isIso_of_le l E b o q c a a' M hM _ _ hm
  · exact Limits.isIso_of_source_target_iso_zero _
      (isZero_spDerivedCoefficientEvaluation_obj_of_lt l E Y (q.abelian Y) hm a' _).isoZero
      (isZero_spDerivedCoefficientEvaluation_compactSupport_obj_of_lt l E b o q c hm a M).isoZero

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
