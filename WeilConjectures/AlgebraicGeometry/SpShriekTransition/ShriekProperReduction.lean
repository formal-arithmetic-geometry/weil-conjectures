/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekNormalizedTransitionData
public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekRestrictionPullbackPinning

/-!
# Reductions of the tower direct image

For a morphism `p : Z ⟶ Y` and levels `m ≤ n`, the reduction map
`Rp_*(N)_n ⊗^L 𝒪_E/ℓ^{m+1} ⟶ Rp_*(N)_m` of the tower direct image is an isomorphism as soon as
the reduction of `N` is, and the finite proper coefficient-change comparison is invertible at
`N_n`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpShriekTransition

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The reduction of the generic direct image, from the transition formula. -/
theorem isIso_reduction_genericPush (b : SpTowerShriek.Base l E) {Z Y : Scheme.{u}} {p : Z ⟶ Y}
    (g : SpTowerShriek.Geometry l E b p) {m n : ℕ} (h : m ≤ n)
    (N : SemilinearSections.DS (ProEt.topology Z) g.generic.coefficients
      g.generic.coefficientTransition)
    (hN : IsIso (SemilinearSections.reduction (ProEt.topology Z) g.generic.coefficients
      g.generic.coefficientTransition h (g.generic.target.scalar h) N))
    (hc : IsIso ((g.generic.coefficientMate (ProEt.topology Y) (SpTowerShriek.B l E Y)
      (SpTowerShriek.tau l E Y) (b.calculus Y) (ProEt.topology Z)
      (proEtaleSheafInverseImage p (Type (u + 1))) (proEtaleSheafDirectImage p (Type (u + 1)))
      (proEtaleSheafAdjunction p (Type (u + 1))) h).app
      ((SemilinearSections.e (ProEt.topology Z) g.generic.coefficients
        g.generic.coefficientTransition n).obj N))) :
    IsIso (SemilinearSections.reduction (ProEt.topology Y) (SpTowerShriek.B l E Y)
      (SpTowerShriek.tau l E Y) h ((b.calculus Y).scalar h)
      (g.generic.push.rightDerivedFunctor.obj N)) := by
  have e := g.transitionFormula h N
  have : IsIso (SemilinearSections.reduction (ProEt.topology Y) (SpTowerShriek.B l E Y)
      (SpTowerShriek.tau l E Y) h ((b.calculus Y).scalar h)
      (g.generic.push.rightDerivedFunctor.obj N) ≫ (g.generic.pushEvaluation m).hom.app N) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((g.generic.pushEvaluation m).hom.app N)

/-- Equality transport from generic to tower coefficient coordinates. -/
private theorem exists_genericCoordinates (b : SpTowerShriek.Base l E) {Z Y : Scheme.{u}}
    {C : ℕ → Sheaf (ProEt.topology Z) CommRingCat.{u + 1}} {t : ∀ n : ℕ, C (n + 1) ⟶ C n}
    (hC : C = SpTowerShriek.B l E Z) (ht : t ≍ SpTowerShriek.tau l E Z)
    {A' : SemilinearSections.Data.{u + 1, u, u + 1} (ProEt.topology Z) C t} (hA : A' ≍ b.calculus Z)
    [Abelian.HasKInjectiveResolutions
      (SemilinearSections.Systems.{u + 1, u, u + 1} (ProEt.topology Z) C t)]
    {P : SemilinearSections.Systems.{u + 1, u, u + 1} (ProEt.topology Z) C t ⥤
      SpTowerShriek.S l E Y} [P.Additive]
    {P₀ : SpTowerShriek.S l E Z ⥤ SpTowerShriek.S l E Y} [P₀.Additive] (hP : P₀ ≍ P)
    {m n : ℕ} (h : m ≤ n) (N : SpTowerShriek.D l E Z) :
    ∃ N' : SemilinearSections.DS.{u + 1, u, u + 1} (ProEt.topology Z) C t,
      P₀.rightDerivedFunctor.obj N = P.rightDerivedFunctor.obj N' ∧
      (IsIso (SemilinearSections.reduction (ProEt.topology Z) (SpTowerShriek.B l E Z)
          (SpTowerShriek.tau l E Z) h ((b.calculus Z).scalar h) N) →
        IsIso (SemilinearSections.reduction (ProEt.topology Z) C t h (A'.scalar h) N')) ∧
      (SpTowerShriek.Ev l E Z n).obj N ≍
        (SemilinearSections.e (ProEt.topology Z) C t n).obj N' := by
  subst hC
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hP
  exact ⟨N, rfl, id, HEq.rfl⟩

/-- Equality transport of the coefficient mate to constant-ring coordinates. -/
private theorem isIso_mateEquiv_app_aux (b : SpTowerShriek.Base l E) {Z Y : Scheme.{u}}
    (p : Z ⟶ Y) {m n : ℕ} (h : m ≤ n)
    {C : ℕ → Sheaf (ProEt.topology Z) CommRingCat.{u + 1}} {t : ∀ k : ℕ, C (k + 1) ⟶ C k}
    (hC : C = SpTowerShriek.B l E Z) (ht : t ≍ SpTowerShriek.tau l E Z)
    {A' : SemilinearSections.Data.{u + 1, u, u + 1} (ProEt.topology Z) C t}
    (hA : A' ≍ b.calculus Z)
    {Pk : ∀ k : ℕ, SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y)
      (SpTowerShriek.B l E Y k) ⥤ SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (C k)}
    [∀ k, (Pk k).Additive] [∀ k, Limits.PreservesFiniteLimits (Pk k)]
    [∀ k, Limits.PreservesFiniteColimits (Pk k)]
    {LP : ∀ k : ℕ, SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (C k) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y) (SpTowerShriek.B l E Y k)}
    [∀ k, (LP k).Additive]
    [∀ k, Abelian.HasKInjectiveResolutions
      (SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (C k))]
    {adj : ∀ k, Pk k ⊣ LP k}
    (hlev : ∀ k : ℕ,
      (⟨Pk k, LP k, adj k⟩ :
        Σ L : SemilinearSections.Mod.{u + 1, u, u + 1}
            (ProEt.topology Y) (SpTowerShriek.B l E Y k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (C k),
        Σ P : SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (C k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (ProEt.topology Y) (SpTowerShriek.B l E Y k), L ⊣ P) ≍
      (⟨proEtaleConstantRingPullback (SpTowerShriek.R l E k) p,
        proEtaleConstantRingPushforward (SpTowerShriek.R l E k) p,
        proEtaleConstantRingAdjunction (SpTowerShriek.R l E k) p⟩ :
        Σ L : SemilinearSections.Mod.{u + 1, u, u + 1}
            (ProEt.topology Y) (SpTowerShriek.B l E Y k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (ProEt.topology Z) (SpTowerShriek.B l E Z k),
        Σ P : SemilinearSections.Mod.{u + 1, u, u + 1}
            (ProEt.topology Z) (SpTowerShriek.B l E Z k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (ProEt.topology Y) (SpTowerShriek.B l E Y k), L ⊣ P))
    {dla : ∀ k : ℕ, SemilinearSections.derivedExact (ProEt.topology Y) (ProEt.topology Z)
      (SpTowerShriek.B l E Y k) (C k) (Pk k) ⊣ (LP k).rightDerivedFunctor}
    (hdla : ∀ k, dla k = (adj k).mapDerivedCategoryRightDerivedAdjunction)
    {rp : SemilinearSections.res (SemilinearSections.coefficientMap (ProEt.topology Y)
        (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h) ⋙ Pk n ≅
      Pk m ⋙ SemilinearSections.res (SemilinearSections.coefficientMap (ProEt.topology Z) C t h)}
    (hrp : rp ≍ restrictionPullbackIso l E p h)
    {cP : ((b.calculus Y).scalar h).T ⋙ SemilinearSections.derivedExact (ProEt.topology Y)
        (ProEt.topology Z) (SpTowerShriek.B l E Y m) (C m) (Pk m) ≅
      SemilinearSections.derivedExact (ProEt.topology Y) (ProEt.topology Z)
        (SpTowerShriek.B l E Y n) (C n) (Pk n) ⋙ (A'.scalar h).T}
    (hcP : ∀ P, (A'.scalar h).adjunction.homEquiv _ _ (cP.inv.app P) =
      (SemilinearSections.derivedExact (ProEt.topology Y) (ProEt.topology Z)
        (SpTowerShriek.B l E Y n) (C n) (Pk n)).map
          (((b.calculus Y).scalar h).adjunction.unit.app P) ≫
        (Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryNatIso rp ≪≫
          (Functor.mapDerivedCategoryCompIso _ _).symm).hom.app
          (((b.calculus Y).scalar h).T.obj P))
    (K' : SemilinearSections.D.{u + 1, u, u + 1} (ProEt.topology Z) (C n))
    (K : proEtaleDerivedCategory Z (SpTowerShriek.R l E n)) (hK : K' ≍ K)
    (hχ : IsIso ((directImageScalarComparison (quotientMap l E h) p).app K)) :
    IsIso ((mateEquiv (dla n) (dla m) (TwoSquare.mk _ _ _ _ cP.hom)).app K') := by
  subst hC
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hA
  have hP : Pk = fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p :=
    funext fun k ↦ (Sigma.mk.inj (eq_of_heq (hlev k))).1
  subst hP
  have hL : LP = fun k ↦ proEtaleConstantRingPushforward (SpTowerShriek.R l E k) p :=
    funext fun k ↦ (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (hlev k))).2)).1
  subst hL
  have ha : adj = fun k ↦ proEtaleConstantRingAdjunction (SpTowerShriek.R l E k) p :=
    funext fun k ↦ eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (hlev k))).2)).2
  subst ha
  have hd : dla = fun k ↦ Adjunction.mapDerivedCategoryRightDerivedAdjunction
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E k) p) := funext hdla
  subst hd
  obtain rfl := eq_of_heq hrp
  obtain rfl := eq_of_heq hK
  exact isIso_mateEquiv_app_of_restrictionPullback l E b p h cP hcP _ hχ

/-- **The generic coefficient mate is invertible where the finite proper comparison is.** -/
theorem isIso_genericCoefficientMate_app (b : SpTowerShriek.Base l E) {Z Y : Scheme.{u}}
    {p : Z ⟶ Y} (g : SpTowerShriek.Geometry l E b p) {m n : ℕ} (h : m ≤ n)
    (K' : SemilinearSections.D (ProEt.topology Z) (g.generic.coefficients n))
    (K : proEtaleDerivedCategory Z (SpTowerShriek.R l E n)) (hK : K' ≍ K)
    (hχ : IsIso ((directImageScalarComparison (quotientMap l E h) p).app K)) :
    IsIso ((g.generic.coefficientMate (ProEt.topology Y) (SpTowerShriek.B l E Y)
      (SpTowerShriek.tau l E Y) (b.calculus Y) (ProEt.topology Z)
      (proEtaleSheafInverseImage p (Type (u + 1))) (proEtaleSheafDirectImage p (Type (u + 1)))
      (proEtaleSheafAdjunction p (Type (u + 1))) h).app K') := by
  exact isIso_mateEquiv_app_aux l E b p h g.coefficients g.transitions g.target
    (Pk := fun k ↦ (g.generic.inverseImage k).modules) g.levelAdjunction_eq
    g.generic.derivedLevelAdjunction_canonical (restrictionPullback_heq l E b g h)
    (fun P ↦ g.generic.coefficientPullback_transpose h P) K' K hK hχ

/-- **Reduction of the tower direct image.** For `p : Z ⟶ Y` and `m ≤ n`, the reduction map of
`Rp_* N` from level `n` to level `m` is an isomorphism if the reduction of `N` is and the finite
proper coefficient-change comparison is invertible at `N_n`. -/
theorem isIso_reduction_push (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    {Z Y : Scheme.{u}} (p : Z ⟶ Y) {m n : ℕ} (h : m ≤ n) (N : SpTowerShriek.D l E Z)
    (hN : IsIso (SemilinearSections.reduction (ProEt.topology Z) (SpTowerShriek.B l E Z)
      (SpTowerShriek.tau l E Z) h ((b.calculus Z).scalar h) N))
    (hχ : IsIso ((directImageScalarComparison (quotientMap l E h) p).app
      ((SpTowerShriek.Ev l E Z n).obj N))) :
    IsIso (SemilinearSections.reduction (ProEt.topology Y) (SpTowerShriek.B l E Y)
      (SpTowerShriek.tau l E Y) h ((b.calculus Y).scalar h)
      ((SpTowerShriek.push l E b (o.geometry p)).obj N)) := by
  let g := o.geometry p
  obtain ⟨N', hpush, hred, hev⟩ := exists_genericCoordinates l E b g.coefficients g.transitions
    g.target g.push_eq h N
  change IsIso (SemilinearSections.reduction (ProEt.topology Y) (SpTowerShriek.B l E Y)
    (SpTowerShriek.tau l E Y) h ((b.calculus Y).scalar h) (g.push.rightDerivedFunctor.obj N))
  rw [hpush]
  exact isIso_reduction_genericPush l E b g h N' (hred hN)
    (isIso_genericCoefficientMate_app l E b g h _ _ hev.symm hχ)

end AlgebraicGeometry.ProEtale.SpShriekTransition
