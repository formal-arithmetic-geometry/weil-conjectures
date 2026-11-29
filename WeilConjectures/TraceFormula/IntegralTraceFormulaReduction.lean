/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.FrobeniusCorrespondenceOperator
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarCoherence
public import WeilConjectures.TraceFormula.IntegralCompactPullback
public import WeilConjectures.TraceFormula.IntegralPointUnitEnd

/-!

# Reduction of the integral traces modulo `ℓⁿ`

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` with ring of integers `𝒪_E`, `K` a bounded
constructible `𝒪_E`-complex on `X` and `θ : LΦ^* K ⟶ K` an integral Frobenius correspondence
for a proper endomorphism `Φ`. Write `K_n` for the reduction of `K` modulo `ℓⁿ`, read on the
small étale site (`ProEtale.CondensedRing.etaleReduction`), and `θ̄_n : LΦ^* K_n ⟶ K_n` for the
reduction of `θ`. This file states that the traces of the operators of `θ` reduce modulo `ℓⁿ` to
the traces of the operators of `θ̄_n` with coefficients `𝒪_E ⧸ ℓⁿ`
(`ProEtale.CondensedRing.PadicIntegersRingObj.trace_reduction`): both for the operator
`T_{c_m}(θ_m)` on `RΓ_c(X, K)` and for the stalk maps `θ_{m,x}` at the fixed points of `Φ_m`.

## Main results

- `ProEtale.CondensedRing.PadicIntegersRingObj.etaleReductionFrobenius`: the reduction
  `θ̄_n : LΦ^* K_n ⟶ K_n`.
- `ProEtale.CondensedRing.PadicIntegersRingObj.trace_eq_algebraMap_of_pointReduction`: the
  reduction `N ↦ RΓ(s, N_{𝒪_E ⧸ ℓⁿ})` on the point carries integral traces to their reductions
  (stated with `sorry`).
- `ProEtale.CondensedRing.PadicIntegersRingObj.exists_pointReduction_map_frobeniusCompactOperator`:
  the reduction of `T_{c_m}(θ_m)` is `T_{c_m}((θ̄_n)_m)` (stated with `sorry`).
- `ProEtale.CondensedRing.PadicIntegersRingObj.etaleReduction_map_frobeniusCoefficientIterate`,
  `ProEtale.CondensedRing.PadicIntegersRingObj.pointReduction_map_graphStalkMap`: the reductions
  of the iterates `θ_m` and of the stalk maps `θ_{m,x}` are those of `θ̄_n`.
- `ProEtale.CondensedRing.PadicIntegersRingObj.trace_reduction`: the reductions of the integral
  traces.

## Implementation details

The integral traces are endomorphisms of the unit of `Dᵇc(Spec k)⟦𝒪_E⟧`, that is scalars of
`𝒪_E` (`ProEtale.CondensedRing.PadicIntegersRingObj.surjective_integersUnitEndRingHom`); the
traces with coefficients `𝒪_E ⧸ ℓⁿ` are endomorphisms of the unit of `D(𝒪_E ⧸ ℓⁿ)`, that is
scalars of `𝒪_E ⧸ ℓⁿ`. The reduction is taken modulo `ℓⁿ`, as for
`ProEtale.CondensedRing.etaleReduction`, rather than modulo `π_E^n`; the two families of ideals
are cofinal.

The proof of `trace_reduction` transports both traces along the reduction on the point
`pointReduction`. For the stalk maps the comparison is the pullback comparison of the reduction
along `x`, and its compatibility with the iterates comes from the composition and identity laws
of the pullback comparisons (`ProEtale.CondensedRing.etaleReductionUpperStarIso_hom_app_comp`,
`ProEtale.CondensedRing.etaleReductionUpperStarIso_hom_app_id`). The proof is split into several
declarations to keep each of them within the heartbeat limit.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The reduction `𝒪_E →+* 𝒪_E ⧸ ℓⁿ`, with values in the universe-lifted coefficient ring of the
étale reduction. -/
noncomputable def integersModPowCoeffMk : integers ℓ E.1 →+* integersModPowCoeff.{u} ℓ E.1 n :=
  ULift.ringEquiv.symm.toRingHom.comp (integersModPowMk ℓ E.1 n)

/-- The reduction `θ̄_n : LΦ^* K_n ⟶ K_n` modulo `ℓⁿ` of a morphism `θ : LΦ^* K ⟶ K` of bounded
constructible `𝒪_E`-complexes, read on the small étale site. -/
noncomputable def etaleReductionFrobenius {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K) :
    L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) Φ.left).obj
        ((etaleReduction ℓ E.1 n X).obj K) ⟶ (etaleReduction ℓ E.1 n X).obj K :=
  (etaleReductionUpperStarIso ℓ E.1 n Φ).inv.app K ≫ (etaleReduction ℓ E.1 n X).map θ

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'

variable (k) in
/-- The reduction modulo `ℓⁿ` on the point `s = Spec k`, followed by the derived global sections:
`Dᵇc(s)⟦𝒪_E⟧ ⥤ D(𝒪_E ⧸ ℓⁿ)`, `N ↦ RΓ(s, N_{𝒪_E ⧸ ℓⁿ})`. -/
noncomputable abbrev pointReduction :
    Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧ ⥤
      DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) :=
  etaleReduction ℓ E.1 n (point k) ⋙
    Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
      (point k).left

/-- **The reduction modulo `ℓⁿ` carries integral traces on the point to traces modulo `ℓⁿ`**: if
an isomorphism `RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ≅ M` intertwines the reduction of an endomorphism `f` of a
dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧` with an endomorphism `g` of a dualizable `M ∈ D(𝒪_E ⧸ ℓⁿ)`, and the
trace of `f` is the scalar `a ∈ 𝒪_E`, then the trace of `g` is the reduction of `a` modulo `ℓⁿ`. -/
theorem trace_eq_algebraMap_of_pointReduction
    {N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧} [HasRightDual N]
    {M : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))} [HasRightDual M]
    (f : N ⟶ N) (g : M ⟶ M) (e : (pointReduction ℓ k E n).obj N ≅ M)
    (h : (pointReduction ℓ k E n).map f ≫ e.hom = e.hom ≫ g) (a : integers ℓ E.1)
    (ha : trace f = (integersUnitEndRingHom ℓ k E a).asHom) :
    trace g = (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
      (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
      (integersModPowCoeffMk ℓ E n a)).asHom := by
  sorry

/-- **The reduction of the global operator**: the reduction modulo `ℓⁿ` of the operator
`T_{c_m}(θ_m)` on `RΓ_c(X, K)` is the operator `T_{c_m}((θ̄_n)_m)` on `RΓ_c(X, K_n)`, through an
isomorphism `RΓ(s, RΓ_c(X, K)_{𝒪_E ⧸ ℓⁿ}) ≅ RΓ_c(X, K_n)`. -/
theorem exists_pointReduction_map_frobeniusCompactOperator {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) :
    ∃ e : (pointReduction ℓ k E n).obj ((boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).obj K) ≅
        (Etale.compactlySupportedGlobalSections
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) X.hom).obj
            ((etaleReduction ℓ E.1 n X).obj K),
      (pointReduction ℓ k E n).map (frobeniusCompactOperator ℓ E.1 θ m) ≫ e.hom =
        e.hom ≫ Etale.frobeniusCompactOperator (integersModPowCoeff.{u} ℓ E.1 n) Φ.left (Over.w Φ)
          (etaleReductionFrobenius ℓ E n θ) m := by
  sorry

/-- `etaleReduction_map_frobeniusCoefficientIterate` for `m = 0`. -/
private lemma etaleReduction_map_frobeniusCoefficientIterate_zero {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K) :
    (etaleReduction ℓ E.1 n X).map (frobeniusCoefficientIterate θ 0) =
      (etaleReductionUpperStarIso ℓ E.1 n (frobeniusIterate Φ 0)).hom.app K ≫
        (eqToHom (congrArg (fun g ↦ (L(Etale.upperStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) g)).obj
            ((etaleReduction ℓ E.1 n X).obj K)) (frobeniusIterate_left Φ 0)) :
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
            (frobeniusIterate Φ 0).left)).obj ((etaleReduction ℓ E.1 n X).obj K) ⟶
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
            (ProEtale.iterateHom Φ.left 0))).obj ((etaleReduction ℓ E.1 n X).obj K)) ≫
        Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) 0 := by
  have h₀ := etaleReductionUpperStarIso_hom_app_eqToHom ℓ E.1 n (frobeniusIterate_zero Φ) K
  have hid := etaleReductionUpperStarIso_hom_app_id ℓ E.1 n K
  simp only [frobeniusCoefficientIterate, CategoryTheory.Functor.map_comp,
    Etale.weilDatumIterate_zero]
  have h₁ := congrArg (fun t ↦ (etaleReduction ℓ E.1 n X).map
    (eqToHom (congrArg (fun f ↦ (boundedConstructibleUpperStar
      (Profinite.padicIntegersRingObj ℓ E.1) ℓ f).obj K) (frobeniusIterate_zero Φ))) ≫ t)
      hid.symm
  exact h₁.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun t ↦ t ≫ (Etale.leftDerivedUpperStarId
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) X.left).hom.app
        ((etaleReduction ℓ E.1 n X).obj K)) h₀).trans (Category.assoc _ _ _)))

/-- `etaleReduction_map_frobeniusCoefficientIterate` for `m + 1`, from the case `m`. -/
private lemma etaleReduction_map_frobeniusCoefficientIterate_succ {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ)
    (ih :
    (etaleReduction ℓ E.1 n X).map (frobeniusCoefficientIterate θ m) =
      (etaleReductionUpperStarIso ℓ E.1 n (frobeniusIterate Φ m)).hom.app K ≫
        (eqToHom (congrArg (fun g ↦ (L(Etale.upperStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) g)).obj
            ((etaleReduction ℓ E.1 n X).obj K)) (frobeniusIterate_left Φ m)) :
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
            (frobeniusIterate Φ m).left)).obj ((etaleReduction ℓ E.1 n X).obj K) ⟶
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
            (ProEtale.iterateHom Φ.left m))).obj ((etaleReduction ℓ E.1 n X).obj K)) ≫
        Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m) :
    (etaleReduction ℓ E.1 n X).map (frobeniusCoefficientIterate θ (m + 1)) =
      (etaleReductionUpperStarIso ℓ E.1 n (frobeniusIterate Φ (m + 1))).hom.app K ≫
        (eqToHom (congrArg (fun g ↦ (L(Etale.upperStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) g)).obj
            ((etaleReduction ℓ E.1 n X).obj K)) (frobeniusIterate_left Φ (m + 1))) :
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
            (frobeniusIterate Φ (m + 1)).left)).obj ((etaleReduction ℓ E.1 n X).obj K) ⟶
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
            (ProEtale.iterateHom Φ.left (m + 1)))).obj ((etaleReduction ℓ E.1 n X).obj K)) ≫
        Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) (m + 1) := by
  have hc := etaleReductionUpperStarIso_hom_app_comp ℓ E.1 n Φ (frobeniusIterate Φ m) K
  have he := etaleReductionUpperStarIso_hom_app_eqToHom ℓ E.1 n (frobeniusIterate_succ Φ m) K
  have hn := (etaleReductionUpperStarIso ℓ E.1 n Φ).hom.naturality
    (frobeniusCoefficientIterate θ m)
  have hθ : (etaleReduction ℓ E.1 n X).map θ =
      (etaleReductionUpperStarIso ℓ E.1 n Φ).hom.app K ≫ etaleReductionFrobenius ℓ E n θ := by
    simp [etaleReductionFrobenius]
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  simp only [frobeniusCoefficientIterate, CategoryTheory.Functor.map_comp,
    Etale.weilDatumIterate_succ]
  simp only [hθ, reassoc_of% hn, ih, CategoryTheory.Functor.map_comp, Category.assoc]
  simp only [← reassoc_of% hc, reassoc_of% he]
  have key := Etale.eqToHom_comp_leftDerivedUpperStarComp_hom_app
    (Λ := integersModPowCoeff.{u} ℓ E.1 n) Φ.left (g₂' := ProEtale.iterateHom Φ.left m)
    (g₁₂' := ProEtale.iterateHom Φ.left (m + 1)) (frobeniusIterate_left Φ m)
    (by rw [ProEtale.iterateHom_succ, frobeniusIterate_left]; rfl) rfl
    (ProEtale.iterateHom_succ Φ.left m) ((etaleReduction ℓ E.1 n X).obj K)
  simp only [← key]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- The reduction modulo `ℓⁿ` of the iterate `θ_m : LΦ_m^* K ⟶ K` of an integral Frobenius
correspondence is the iterate `(θ̄_n)_m` of its reduction, through the pullback comparison of the
reduction. -/
theorem etaleReduction_map_frobeniusCoefficientIterate {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) :
    (etaleReduction ℓ E.1 n X).map (frobeniusCoefficientIterate θ m) =
      (etaleReductionUpperStarIso ℓ E.1 n (frobeniusIterate Φ m)).hom.app K ≫
        (eqToHom (congrArg (fun g ↦ (L(Etale.upperStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) g)).obj
            ((etaleReduction ℓ E.1 n X).obj K)) (frobeniusIterate_left Φ m)) :
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
            (frobeniusIterate Φ m).left)).obj ((etaleReduction ℓ E.1 n X).obj K) ⟶
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
            (ProEtale.iterateHom Φ.left m))).obj ((etaleReduction ℓ E.1 n X).obj K)) ≫
        Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m := by
  induction m with
  | zero => exact etaleReduction_map_frobeniusCoefficientIterate_zero ℓ E n θ
  | succ m ih => exact etaleReduction_map_frobeniusCoefficientIterate_succ ℓ E n θ m ih

/-- The reduction modulo `ℓⁿ` of the stalk map `θ_{m,x}` of an integral Frobenius correspondence
at a rational point `x` fixed by `Φ_m`, before taking sections over the point. -/
private lemma etaleReduction_map_graphStalkMap {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) (x : FixedPoint Φ m) (hx : x.1.left ≫ ProEtale.iterateHom Φ.left m = x.1.left) :
    (etaleReduction ℓ E.1 n (point k)).map
        (graphStalkMap K (frobeniusIterate Φ m) (frobeniusCoefficientIterate θ m) x.1 x.2) ≫
      (etaleReductionUpperStarIso ℓ E.1 n x.1).hom.app K =
    (etaleReductionUpperStarIso ℓ E.1 n x.1).hom.app K ≫
      (Etale.leftDerivedUpperStarComp _ x.1.left (ProEtale.iterateHom Φ.left m) x.1.left
        hx.symm).hom.app ((etaleReduction ℓ E.1 n X).obj K) ≫
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) x.1.left).map
        (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m) := by
  have hc := etaleReductionUpperStarIso_hom_app_comp ℓ E.1 n x.1 (frobeniusIterate Φ m) K
  have he := etaleReductionUpperStarIso_hom_app_eqToHom ℓ E.1 n x.2.symm K
  have hn := (etaleReductionUpperStarIso ℓ E.1 n x.1).hom.naturality
    (frobeniusCoefficientIterate θ m)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hn
  simp only [graphStalkMap, CategoryTheory.Functor.map_comp, Category.assoc]
  simp only [hn, etaleReduction_map_frobeniusCoefficientIterate,
    CategoryTheory.Functor.map_comp]
  simp only [← reassoc_of% hc, reassoc_of% he]
  have key := Etale.eqToHom_comp_leftDerivedUpperStarComp_hom_app
    (Λ := integersModPowCoeff.{u} ℓ E.1 n) x.1.left (g₂' := ProEtale.iterateHom Φ.left m)
    (g₁₂' := x.1.left) (frobeniusIterate_left Φ m)
    (by rw [← Over.comp_left, x.2]) rfl hx.symm ((etaleReduction ℓ E.1 n X).obj K)
  simp only [← key]
  simp only [Category.assoc]

/-- **The reduction of the stalk maps**: the reduction modulo `ℓⁿ` of the stalk map `θ_{m,x}` of an
integral Frobenius correspondence at a rational point `x` fixed by `Φ_m` is the stalk map
`(θ̄_n)_{m,x}`, through the pullback comparison `RΓ(s, (x^* K)_{𝒪_E ⧸ ℓⁿ}) ≅ RΓ(s, x^* K_n)`. -/
theorem pointReduction_map_graphStalkMap {Φ : X ⟶ X}
    {K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧}
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) (x : FixedPoint Φ m) :
    (pointReduction ℓ k E n).map
        (graphStalkMap K (frobeniusIterate Φ m) (frobeniusCoefficientIterate θ m) x.1 x.2) ≫
      (Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
        (point k).left).map ((etaleReductionUpperStarIso ℓ E.1 n x.1).hom.app K) =
    (Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
        (point k).left).map ((etaleReductionUpperStarIso ℓ E.1 n x.1).hom.app K) ≫
      Etale.frobeniusStalkMap (x := x.1.left) (h := ProEtale.iterateHom Φ.left m)
        (by rw [ProEtale.iterateHom, ← frobeniusIterate_left, ← Over.comp_left, x.2])
        (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m) := by
  simp only [pointReduction, Functor.comp_map, Etale.frobeniusStalkMap,
    ← CategoryTheory.Functor.map_comp]
  exact congrArg (Etale.rightDerivedGlobalSections
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) (point k).left).map
      (etaleReduction_map_graphStalkMap ℓ E n θ m x
        (by rw [ProEtale.iterateHom, ← frobeniusIterate_left, ← Over.comp_left, x.2]))

/-- If an isomorphism `RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ≅ M` intertwines the reduction of an endomorphism `f`
of a dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧` with an endomorphism `g` of a dualizable `M ∈ D(𝒪_E ⧸ ℓⁿ)`,
then the trace of `f` is a scalar `a ∈ 𝒪_E` and the trace of `g` is its reduction modulo `ℓⁿ`. -/
theorem exists_trace_eq_and_trace_eq_of_pointReduction [IsSepClosed k]
    {N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧} [HasRightDual N]
    {M : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))} [HasRightDual M]
    (f : N ⟶ N) (g : M ⟶ M) (e : (pointReduction ℓ k E n).obj N ≅ M)
    (h : (pointReduction ℓ k E n).map f ≫ e.hom = e.hom ≫ g) :
    ∃ a : integers ℓ E.1, trace f = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace g = (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
        (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
        (integersModPowCoeffMk ℓ E n a)).asHom := by
  obtain ⟨a, ha⟩ := surjective_integersUnitEndRingHom ℓ k E (End.of (trace f))
  replace ha : trace f = (integersUnitEndRingHom ℓ k E a).asHom := by rw [ha]
  exact ⟨a, ha, trace_eq_algebraMap_of_pointReduction ℓ E n f g e h a ha⟩

/-- The global part of `trace_reduction`. -/
private lemma trace_reduction_global [IsSepClosed k] {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) [HasRightDual ((boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).obj K)]
    [HasRightDual ((Etale.compactlySupportedGlobalSections
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) X.hom).obj
        ((etaleReduction ℓ E.1 n X).obj K))] :
    ∃ a : integers ℓ E.1,
      trace (frobeniusCompactOperator ℓ E.1 θ m) = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace (Etale.frobeniusCompactOperator (integersModPowCoeff.{u} ℓ E.1 n) Φ.left (Over.w Φ)
        (etaleReductionFrobenius ℓ E n θ) m) =
        (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom := by
  obtain ⟨e, he⟩ := exists_pointReduction_map_frobeniusCompactOperator ℓ E n K θ m
  exact exists_trace_eq_and_trace_eq_of_pointReduction ℓ E n _ _ e he

/-- The local part of `trace_reduction`. -/
private lemma trace_reduction_stalk [IsSepClosed k] {Φ : X ⟶ X}
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) (x : FixedPoint Φ m)
    [HasRightDual ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ x.1).obj
      K)]
    [HasRightDual
      ((Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
        (point k).left).obj
          ((L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) x.1.left)).obj
            ((etaleReduction ℓ E.1 n X).obj K)))] :
    ∃ a : integers ℓ E.1,
      trace (graphStalkMap K (frobeniusIterate Φ m) (frobeniusCoefficientIterate θ m) x.1
        x.2) = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace (Etale.frobeniusStalkMap (x := x.1.left) (h := ProEtale.iterateHom Φ.left m)
        (by rw [ProEtale.iterateHom, ← frobeniusIterate_left, ← Over.comp_left, x.2])
        (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m)) =
        (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom := by
  exact exists_trace_eq_and_trace_eq_of_pointReduction ℓ E n _ _
    ((Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
      (point k).left).mapIso ((etaleReductionUpperStarIso ℓ E.1 n x.1).app K))
    (pointReduction_map_graphStalkMap ℓ E n θ m x)

/-- **The integral traces reduce to the traces modulo `ℓⁿ`**: for a proper endomorphism `Φ`,
an integral Frobenius correspondence `θ : LΦ^* K ⟶ K` and `m, n ∈ ℕ`, the trace of the operator
`T_{c_m}(θ_m)` on `RΓ_c(X, K)` is a scalar `a ∈ 𝒪_E` whose reduction modulo `ℓⁿ` is the trace of
the operator `T_{c_m}((θ̄_n)_m)` on `RΓ_c(X, K_n)`, and the trace of each stalk map `θ_{m,x}` at a
rational point `x` fixed by `Φ_m` is a scalar whose reduction is the trace of `(θ̄_n)_{m,x}`. -/
theorem trace_reduction [IsSepClosed k] {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) [HasRightDual ((boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).obj K)]
    [∀ x : RationalPoint X,
      HasRightDual
        ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ x).obj K)]
    [HasRightDual ((Etale.compactlySupportedGlobalSections
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) X.hom).obj
        ((etaleReduction ℓ E.1 n X).obj K))]
    [∀ x : RationalPoint X, HasRightDual
      ((Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
        (point k).left).obj
          ((L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) x.left)).obj
            ((etaleReduction ℓ E.1 n X).obj K)))] :
    (∃ a : integers ℓ E.1,
      trace (frobeniusCompactOperator ℓ E.1 θ m) = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace (Etale.frobeniusCompactOperator (integersModPowCoeff.{u} ℓ E.1 n) Φ.left (Over.w Φ)
        (etaleReductionFrobenius ℓ E n θ) m) =
        (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom) ∧
    ∀ x : FixedPoint Φ m, ∃ a : integers ℓ E.1,
      trace (graphStalkMap K (frobeniusIterate Φ m) (frobeniusCoefficientIterate θ m) x.1
        x.2) = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace (Etale.frobeniusStalkMap (x := x.1.left) (h := ProEtale.iterateHom Φ.left m)
        (by rw [ProEtale.iterateHom, ← frobeniusIterate_left, ← Over.comp_left, x.2])
        (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m)) =
        (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom := by
  exact ⟨trace_reduction_global ℓ E n K θ m, fun x ↦ trace_reduction_stalk ℓ E n K θ m x⟩

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
