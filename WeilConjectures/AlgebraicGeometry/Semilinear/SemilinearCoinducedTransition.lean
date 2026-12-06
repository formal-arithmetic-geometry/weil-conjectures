/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SemilinearSystemModels
public import WeilConjectures.Algebra.Homology.System.SystemRingedSequenceSite
public import WeilConjectures.Algebra.Homology.SequenceCoinduced.SystemCoinducedAdjunction
import all WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearOrdinaryInverseSystem

/-!
# Modules realized by systems with invertible transitions

Every module `P` over `B n` is the level-`n` evaluation of a strict semilinear system whose
transitions from every level `m ≥ n` down to `n` are invertible (the coinduced system, which is
`P` above `n` and zero below). Consequently two natural transformations out of a scalar
restriction functor agree as soon as they agree after every system transition.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 4096

universe c v r

open CategoryTheory CategoryTheory.Limits Opposite

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace WeilConjectures.SemilinearSections

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  [EssentiallySmall.{max c v r} C]
  (B : ℕ → Sheaf J CommRingCat.{max c v r}) (τ : ∀ n, B (n + 1) ⟶ B n)

/-- The transition of the sequence-site sheaf of a strict system is, up to the level
identifications, the transition of the strict system. -/
private theorem sequenceTransition_eq
    (M : SheafOfModules.StrictRingSystem.{c, v, max c v r} (rings J B τ))
    {m n : ℕ} (h : n ≤ m) :
    (transition.{c, v, max c v r} J B τ h).app
        ((SheafOfModules.strictSystemSequenceEquivalence (rings J B τ)).functor.obj M) =
      (sequenceLevelIso.{c, v, r} J B τ M m).hom ≫ M.transition h ≫
        (res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).map
          (sequenceLevelIso.{c, v, r} J B τ M n).inv := by
  ext U x
  have hh := (transition_exists.{c, v, max c v r} J B τ h).exists.choose_spec
    ((SheafOfModules.strictSystemSequenceEquivalence (rings J B τ)).functor.obj M) U
  refine (congrFun (eq_of_heq hh) x).trans ?_
  change (M.level n).val.map (𝟙 U) ((M.transition h).val.app U x) = _
  rw [PresheafOfModules.map_id]
  rfl

/-- **Coinduced realization.** Every module over `B n` is the level-`n` evaluation of a
strict system whose transition from any level `m ≥ n` down to level `n` is invertible. -/
theorem exists_evaluation_iso_isIso_transition {m n : ℕ} (h : n ≤ m)
    (P : Mod.{c, v, max c v r} J (B n)) :
    ∃ M : Systems.{c, v, max c v r} J B τ,
      Nonempty ((evaluation.{c, v, max c v r} J B τ n).obj M ≅ P) ∧
        IsIso ((transition.{c, v, max c v r} J B τ h).app M) := by
  let N := SheafOfModules.SequenceCoinduced.rightObj (rings J B τ) n P
  refine ⟨(SheafOfModules.strictSystemSequenceEquivalence (rings J B τ)).functor.obj N,
    ⟨sequenceLevelIso.{c, v, r} J B τ N n ≪≫
      SheafOfModules.SequenceCoinduced.rightAboveIso (rings J B τ) n P
        (Nat.le_refl n) ≪≫
      (SheafOfModules.systemScalarRestrictionUnit _
        ((rings J B τ).map_id (op n))).app P⟩, ?_⟩
  rw [sequenceTransition_eq.{c, v, r}]
  have hN : IsIso (N.transition h) := by
    change IsIso (SheafOfModules.SequenceCoinduced.rightTransition (rings J B τ) n P h)
    rw [SheafOfModules.SequenceCoinduced.rightTransition_above (rings J B τ) n P h
      (Nat.le_refl n)]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' (NatIso.inv_app_isIso _ P)
      inferInstance)
  exact IsIso.comp_isIso' (Iso.isIso_hom _)
    (IsIso.comp_isIso' hN ((res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).mapIso
      (sequenceLevelIso.{c, v, r} J B τ N n).symm).isIso_hom)

/-- Two natural transformations out of a scalar restriction functor are equal as soon as
they agree after the transition of every strict system. -/
theorem natTrans_ext_of_transition {m n : ℕ} (h : n ≤ m)
    {G : Mod.{c, v, max c v r} J (B n) ⥤ Mod.{c, v, max c v r} J (B m)}
    (φ ψ : res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h) ⟶ G)
    (hφψ : ∀ M : Systems.{c, v, max c v r} J B τ,
      (transition.{c, v, max c v r} J B τ h).app M ≫
          φ.app ((evaluation.{c, v, max c v r} J B τ n).obj M) =
        (transition.{c, v, max c v r} J B τ h).app M ≫
          ψ.app ((evaluation.{c, v, max c v r} J B τ n).obj M)) :
    φ = ψ := by
  ext P : 2
  obtain ⟨M, ⟨e⟩, _⟩ := exists_evaluation_iso_isIso_transition.{c, v, r} J B τ h P
  rw [← cancel_epi ((res.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h)).map e.hom),
    φ.naturality, ψ.naturality, ← cancel_epi ((transition.{c, v, max c v r} J B τ h).app M),
    reassoc_of% (hφψ M)]

end WeilConjectures.SemilinearSections
