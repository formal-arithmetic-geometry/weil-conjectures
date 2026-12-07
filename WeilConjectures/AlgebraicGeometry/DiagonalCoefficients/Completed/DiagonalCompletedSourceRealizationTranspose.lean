/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullbackCanonicalComparison
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Realization.DiagonalRealizationPullback
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackScalars

/-! # Adjoint transposes of realized completed pullback comparisons

Let `f : X ⟶ S`. A completed comparison `c : f^* M ≅ N` whose realization is read through
identifications `s`, `s'` of the realizations of `M`, `N` and a condensed comparison `e` has an
adjoint transpose whose realization is the realization of the condensed adjoint transpose of `e`,
read through `s` and `s'`. On underlying sheaves, the adjoint transpose of `c`, followed by the
section-preserving comparison of completed direct image with restriction, is therefore computed
from the underlying sheaf maps of `s`, `s'` and the condensed transpose of `e`.

## Implementation details

The underlying sheaf of the restriction of a completed direct image and the direct image of the
underlying sheaf of a restriction are definitionally equal, but checking this unfolds the
completed coefficient rings and is expensive. It is checked once, in
`diagonalTracePush_forget_eq`; all other statements are phrased so that only cheap definitional
equalities occur, through the section-preserving comparison
`DiagonalTrace.diagonalCompletedScalarPush_exists` and `eqToHom`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u v w
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients
open DiagonalTrace

/-- Precomposing with `eqToHom` a morphism heterogeneously equal to another one gives the other
one. -/
theorem comp_eqToHom_eq_of_heq {C : Type*} [Category C] {X Y Y' : C} (h : Y = Y')
    {a : X ⟶ Y} {b : X ⟶ Y'} (hab : HEq a b) : a ≫ eqToHom h = b := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact eq_of_heq hab

/-- On sections, `eqToHom` between sheaves of abelian groups is heterogeneously the identity. -/
theorem Sheaf.eqToHom_hom_app_apply_heq {C : Type v} [Category.{w} C]
    {J : GrothendieckTopology C} {F G : Sheaf J AddCommGrpCat.{u}} (h : F = G) (U : Cᵒᵖ)
    (x : F.obj.obj U) : HEq ((eqToHom h).hom.app U x) x := by
  subst h
  rfl

/-- A composite with a map which is `eqToHom`, computed through a factorization of its source and
of the target of `eqToHom e`. -/
theorem comp_eq_of_eqToHom {C : Type*} [Category C] {Z Q Y Y' : C} (e : Y = Y')
    {A : Z ⟶ Y'} {p : Y' ⟶ Y} (hp : p = eqToHom e.symm) {b : Z ⟶ Q} {t : Q ⟶ Y'}
    (hb : b ≫ t = A) {a : Q ⟶ Y} (h : a ≫ eqToHom e = t) : A ≫ p = b ≫ a := by
  subst hp hb h
  simp

variable (l : ℕ) [Fact l.Prime]

/-- The realization of the adjoint transpose of a completed pullback comparison `c`, read
through the canonical ordinary direct-image comparison, is the condensed adjoint transpose of
the endpoint `e`, read through the identifications `s` and `s'`. -/
theorem completedPull_transpose_realization {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)]
    (eX : CompletedRealization l X) (eS : CompletedRealization l S)
    {M : DiagonalCompleted l S} {N : DiagonalCompleted l X}
    {A : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S}
    {A' : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X}
    (s : eS.F.obj M ≅ A) (s' : eX.F.obj N ≅ A')
    (e : (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).obj A ⟶ A')
    (c : (diagonalRealizationPull l f).obj M ≅ N)
    (hc : (diagonalPullbackOrdinaryComparison l f eX eS).hom.app M ≫
        (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s.hom ≫
          e = eX.F.map c.hom ≫ s'.hom) :
    eS.F.map ((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
        (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)).homEquiv _ _
          c.hom) ≫ (diagonalPullbackRightComparison l f eX eS).hom.app N =
      s.hom ≫ (CondensedRing.upperStarLowerStarAdjunction
          (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).homEquiv _ _ e ≫
        (CondensedRing.lowerStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s'.inv := by
  rw [← diagonalPullbackOrdinaryComparison_transpose l f eX eS M N c.hom]
  have h : (diagonalPullbackOrdinaryComparison l f eX eS).inv.app M ≫ eX.F.map c.hom =
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s.hom ≫
        e ≫ s'.inv := by
    rw [← cancel_epi ((diagonalPullbackOrdinaryComparison l f eX eS).hom.app M),
      Iso.hom_inv_id_app_assoc, reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]
  rw [h, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]

/-- On underlying sheaves, the bridge between completed direct image and the ringed-module right
adjoint is the identity. -/
theorem diagonalPullbackPushBridge_inv_underlying {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)] (N : DiagonalCompleted l X) :
    (diagonalForget l S).map ((diagonalCompletedRestriction l S).map
      ((diagonalPullbackPushBridge l f).inv.app N)) = 𝟙 _ := by
  apply Sheaf.hom_ext
  ext U x
  rfl

/-- The underlying sheaf map of the realization of the adjoint transpose of a completed pullback
comparison `c`, read through the bridge and the chosen ordinary direct-image square. -/
theorem completedPull_transpose_hom {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)]
    (eX : CompletedRealization l X) (eS : CompletedRealization l S)
    {M : DiagonalCompleted l S} {N : DiagonalCompleted l X}
    {A : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S}
    {A' : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X}
    (s : eS.F.obj M ≅ A) (s' : eX.F.obj N ≅ A')
    (e : (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).obj A ⟶ A')
    (c : (diagonalRealizationPull l f).obj M ≅ N)
    (hc : (diagonalPullbackOrdinaryComparison l f eX eS).hom.app M ≫
        (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s.hom ≫
          e = eX.F.map c.hom ≫ s'.hom) :
    (eS.F.map ((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
          (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)).homEquiv _ _
            c.hom)).hom ≫ (eS.F.map ((diagonalPullbackPushBridge l f).inv.app N)).hom ≫
        ((Classical.choice (completedCoefficientOrdinarySquare_exists l f eX eS)).ordinary.hom.app
          N).hom =
      s.hom.hom ≫ ((CondensedRing.upperStarLowerStarAdjunction
          (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).homEquiv _ _ e).hom ≫
        (lowerStar Ab.{u + 1} f).map s'.inv.hom := by
  have h₁ := congrArg (fun φ ↦ φ.hom)
    (completedPull_transpose_realization l f eX eS s s' e c hc)
  simp only [Mod.comp_hom', CondensedRing.lowerStar_map_hom] at h₁
  exact h₁

/-- On underlying sheaves, the realization of the bridge between completed direct image and the
ringed-module right adjoint commutes with the underlying identifications. -/
theorem diagonalPullbackPushBridge_inv_realization {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)] (eS : CompletedRealization l S)
    (N : DiagonalCompleted l X) :
    (eS.F.map ((diagonalPullbackPushBridge l f).inv.app N)).hom ≫
        eS.underlying.hom.app ((diagonalTracePush l f).obj N) =
      eS.underlying.hom.app ((Scheme.proEtaleRingModuleDirectImage f
        (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
        (diagonalPullbackCoefficientIso l f)).obj N) := by
  have hn2 := eS.underlying.hom.naturality ((diagonalPullbackPushBridge l f).inv.app N)
  simp only [Functor.comp_map, Mod.forget_map] at hn2
  rw [diagonalPullbackPushBridge_inv_underlying] at hn2
  erw [Category.comp_id] at hn2
  exact hn2

/-- A map of sheaves of modules which is the identity on sections is `eqToHom` on underlying
sheaves. -/
theorem diagonalForget_map_eq_eqToHom {S : Scheme.{u}} {T T' : DiagonalMod l S} (φ : T ⟶ T')
    (e : (diagonalForget l S).obj T = (diagonalForget l S).obj T')
    (hφ : ∀ (U : S.ProEtᵒᵖ) (x : T.obj.obj U), HEq (φ.hom.app U x) x) :
    (diagonalForget l S).map φ = eqToHom e := by
  apply Sheaf.hom_ext
  ext U x
  exact eq_of_heq ((hφ U x).trans (Sheaf.eqToHom_hom_app_apply_heq e U x).symm)

/-- The underlying sheaf of the restriction of the completed direct image of `N` is the direct
image of the underlying sheaf of the restriction of `N`. -/
theorem diagonalTracePush_forget_eq {X S : Scheme.{u}} (f : X ⟶ S) (N : DiagonalCompleted l X) :
    (lowerStar Ab.{u + 1} f).obj
        ((diagonalForget l X).obj ((diagonalCompletedRestriction l X).obj N)) =
      (diagonalForget l S).obj
        ((diagonalCompletedRestriction l S).obj ((diagonalTracePush l f).obj N)) :=
  rfl

/-- On underlying sheaves, the section-preserving comparison of completed direct image with
restriction is the identity. -/
theorem diagonalCompletedScalarPush_forget {X S : Scheme.{u}} (f : X ⟶ S)
    (N : DiagonalCompleted l X) :
    (diagonalForget l S).map ((diagonalCompletedScalarPush_exists l f).choose.hom.app N) =
      eqToHom (diagonalTracePush_forget_eq l f N).symm := by
  exact diagonalForget_map_eq_eqToHom l _ _ ((diagonalCompletedScalarPush_exists l f).choose_spec N)

/-- The underlying identification of the realization of a completed direct image, followed by
the section-preserving comparison, is the bridge followed by the chosen ordinary direct-image
square and the direct image of the underlying identification. -/
theorem completedRealization_underlying_push {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)]
    (eX : CompletedRealization l X) (eS : CompletedRealization l S) (N : DiagonalCompleted l X) :
    eS.underlying.hom.app ((Scheme.proEtaleRingModuleDirectImage f
        (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
        (diagonalPullbackCoefficientIso l f)).obj N) ≫
      (diagonalForget l S).map ((diagonalCompletedScalarPush_exists l f).choose.hom.app N) =
    (eS.F.map ((diagonalPullbackPushBridge l f).inv.app N)).hom ≫
      ((Classical.choice (completedCoefficientOrdinarySquare_exists l f eX eS)).ordinary.hom.app
        N).hom ≫ (lowerStar Ab.{u + 1} f).map (eX.underlying.hom.app N) := by
  have h := comp_eqToHom_eq_of_heq (diagonalTracePush_forget_eq l f N)
      ((Classical.choice (completedCoefficientOrdinarySquare_exists l f eX eS)).normalization N)
  exact comp_eq_of_eqToHom (diagonalTracePush_forget_eq l f N)
    (diagonalCompletedScalarPush_forget l f N)
    (diagonalPullbackPushBridge_inv_realization l f eS N) h

/-- On underlying sheaves, the adjoint transpose of a completed pullback comparison `c`, followed
by the section-preserving comparison of completed direct image with restriction, is computed from
the underlying sheaf maps of the identifications `s`, `s'` and of the condensed adjoint transpose
of the endpoint `e`. -/
theorem completedPull_transpose_underlying {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIso (diagonalCompletedCoefficientMap l f)]
    (eX : CompletedRealization l X) (eS : CompletedRealization l S)
    {M : DiagonalCompleted l S} {N : DiagonalCompleted l X}
    {A : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) S}
    {A' : Modules (Profinite.continuousMapRingObj.{u} ℤ_[l]) X}
    (s : eS.F.obj M ≅ A) (s' : eX.F.obj N ≅ A')
    (e : (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).obj A ⟶ A')
    (c : (diagonalRealizationPull l f).obj M ≅ N)
    (hc : (diagonalPullbackOrdinaryComparison l f eX eS).hom.app M ≫
        (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).map s.hom ≫
          e = eX.F.map c.hom ≫ s'.hom) :
    (diagonalForget l S).map ((diagonalCompletedRestriction l S).map
        ((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
          (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)).homEquiv _ _
            c.hom)) ≫
      (diagonalForget l S).map ((diagonalCompletedScalarPush_exists l f).choose.hom.app N) =
    eS.underlying.inv.app M ≫ s.hom.hom ≫
      ((CondensedRing.upperStarLowerStarAdjunction
        (Profinite.continuousMapRingObj.{u} ℤ_[l]) f).homEquiv _ _ e).hom ≫
      (lowerStar Ab.{u + 1} f).map s'.inv.hom ≫
        (lowerStar Ab.{u + 1} f).map (eX.underlying.hom.app N) := by
  have hn1 := eS.underlying.hom.naturality
    ((Scheme.proEtaleRingModuleAdjunction f (Scheme.purTwistZlCompletion S l)
      (Scheme.purTwistZlCompletion X l) (diagonalPullbackCoefficientIso l f)).homEquiv _ _ c.hom)
  simp only [Functor.comp_map, Mod.forget_map] at hn1
  rw [← Iso.app_inv, Iso.eq_inv_comp, Iso.app_hom, ← reassoc_of% hn1,
    completedRealization_underlying_push l f eX eS N,
    reassoc_of% (completedPull_transpose_hom l f eX eS s s' e c hc)]

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
