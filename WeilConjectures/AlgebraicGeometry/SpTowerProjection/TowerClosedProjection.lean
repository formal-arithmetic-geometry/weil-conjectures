/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorCompatible
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerProjectionNatTrans
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerIdentity
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ClosedImmersionProjection

/-!
# The projection formula for a closed immersion on towers

Let `f : X ⟶ Y` be a closed immersion into a noetherian scheme. The projection map
`Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` is an isomorphism for all towers `M` on `X` and `B` on `Y`,
without any constructibility assumption: at every level `n` it is the pro-étale projection map
along the closed immersion
(`AlgebraicGeometry.ProEtale.isIso_rightDerivedLowerStarProjectionMap_of_isClosedImmersion`),
transported along the level equivalences, and levels detect isomorphisms of towers.

## Main statements

* `SpTowerProjection.isIso_rightAdjointProjectionMap_levelAdjunction_of_isClosedImmersion`:
  the level `n` projection formula for a closed immersion.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.isIso_finiteProperMap_of_isClosedImmersion`
* `AlgebraicGeometry.ProEtale.SpTowerProjection.isIso_projectionNatTrans_of_isClosedImmersion`:
  the projection formula on towers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

-- Keep lifted coefficient instances on the commutative-ring projection, as in the pro-étale
-- projection formula.
attribute [local instance 2000] CommRing.toRing

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The pro-étale projection formula for a closed immersion, at the coefficients `O_E/ℓ^{n+1}`
(`AlgebraicGeometry.ProEtale.isIso_rightDerivedLowerStarProjectionMap_of_isClosedImmersion`). -/
theorem isIso_rightAdjointProjectionMap_derivedUpperStarLowerStarAdjunction_of_isClosedImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] [IsNoetherian Y] (n : ℕ)
    (M : _root_.DerivedCategory
      (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n)))))
    (L : _root_.DerivedCategory
      (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))))) :
    IsIso ((((derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f).rightAdjointProjectionMap
      (ProEtale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f)).app M).app L) :=
  have := ProEtale.isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isClosedImmersion _ f M L
  (derivedUpperStarLowerStarAdjunction _ f).isIso_rightAdjointProjectionMap_app_app_of_isIso_unit
    _ M L

open Functor in
/-- **The level `n` projection formula for a closed immersion.** Let `f : X ⟶ Y` be a closed
immersion into a noetherian scheme and let `φ` be a comparison `Lf^*(K ⊗ M) ⟶ Lf^*K ⊗ Lf^*M` for
bifunctors `T_X`, `T_Y` on the level `n` derived categories. If the level equivalences carry the
pro-étale derived tensor products to `T_X`, `T_Y` and the pro-étale tensor comparison of `Lf^*`
to `φ`, then the right adjoint projection map of the level `n` adjunction `Lf^* ⊣ Rf_*` and `φ`
is invertible everywhere. -/
theorem isIso_rightAdjointProjectionMap_levelAdjunction_of_isClosedImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] [IsNoetherian Y] (n : ℕ)
    {T_X : proEtaleDerivedCategory X (R l E n) ⥤ proEtaleDerivedCategory X (R l E n) ⥤
      proEtaleDerivedCategory X (R l E n)}
    {T_Y : proEtaleDerivedCategory Y (R l E n) ⥤ proEtaleDerivedCategory Y (R l E n) ⥤
      proEtaleDerivedCategory Y (R l E n)}
    (φ : (postcompose₂.obj (proEtaleConstantRingDerivedPullback (R l E n) f)).obj T_Y ⟶
      (((whiskeringLeft₂ _).obj (proEtaleConstantRingDerivedPullback (R l E n) f)).obj
        (proEtaleConstantRingDerivedPullback (R l E n) f)).obj T_X)
    (α : (levelEquivalence l E Y n).functor ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
      L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) ⋙
        (levelEquivalence l E X n).functor)
    (mX : (postcompose₂.obj (levelEquivalence l E X n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) X) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E X n).functor).obj
        (levelEquivalence l E X n).functor).obj T_X)
    (mY : (postcompose₂.obj (levelEquivalence l E Y n).functor).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) Y) ≅
      (((whiskeringLeft₂ _).obj (levelEquivalence l E Y n).functor).obj
        (levelEquivalence l E Y n).functor).obj T_Y)
    (H : Adjunction.ComparisonCompatible α
      (ProEtale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) φ mX mY)
    (M : proEtaleDerivedCategory X (R l E n)) (L : proEtaleDerivedCategory Y (R l E n)) :
    IsIso ((((levelAdjunction l E f n).rightAdjointProjectionMap φ).app M).app L) := by
  let A := ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))
  have := isIso_rightAdjointProjectionMap_derivedUpperStarLowerStarAdjunction_of_isClosedImmersion
    l E f n ((levelEquivalence l E X n).inverse.obj M) ((levelEquivalence l E Y n).inverse.obj L)
  exact Adjunction.isIso_rightAdjointProjectionMap_of_equivalence
    (derivedUpperStarLowerStarAdjunction A f) (levelAdjunction l E f n)
    (levelEquivalence l E Y n) (levelEquivalence l E X n) α H _ _ this
    ((levelEquivalence l E X n).counitIso.app M) ((levelEquivalence l E Y n).counitIso.app L)

/-- **The finite proper projection formula for a closed immersion.** For a tower geometry `g`
of a closed immersion `f : X ⟶ Y` into a noetherian scheme, the finite proper projection map
`Rf_* N_n ⊗ B_n ⟶ Rf_*(N_n ⊗ Lf^* B_n)` is invertible for all towers `N` and `B`. -/
theorem isIso_finiteProperMap_of_isClosedImmersion (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} [IsClosedImmersion f] [IsNoetherian Y] (g : Geometry l E b f) (n : ℕ)
    (N : D l E X) (B : D l E Y) :
    IsIso (finiteProperMap l E b g n N B) := by
  rw [finiteProperMap_eq_rightAdjointProjectionMap l E b g n (levelTensorPullbackIso l E b g n)
    (levelTensorPullbackIso_hom_app l E b g n)]
  obtain ⟨α, mX, mY, H⟩ := levelTensorCompatible l E b g n
  exact isIso_rightAdjointProjectionMap_levelAdjunction_of_isClosedImmersion l E f n _ α mX mY H
    _ _

/-- **The projection formula on towers for a closed immersion.** For a closed immersion
`f : X ⟶ Y` into a noetherian scheme, the projection map `Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` is an
isomorphism for all towers `M` on `X` and `B` on `Y`. -/
theorem isIso_projectionNatTrans_of_isClosedImmersion (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] [IsNoetherian Y] (M : D l E X) :
    IsIso (projectionNatTrans l E b (o.geometry f) M) := by
  have hC (C : D l E X) : IsIso (projectionNatTrans l E b (o.geometry f)
      ((openD l E b (o.openOp (𝟙 X))).obj C)) := by
    have (B : D l E Y) : IsIso ((projectionNatTrans l E b (o.geometry f)
        ((openD l E b (o.openOp (𝟙 X))).obj C)).app B) :=
      isIso_properMap_of_finite l E b o (Compactification.ofIsProper f) C B fun n ↦
        isIso_finiteProperMap_of_isClosedImmersion l E b (o.geometry f) n _ _
    exact NatIso.isIso_of_isIso_app _
  exact (NatTrans.isIso_app_iff_of_iso
    ((adjunction l E b (o.geometry f)).rightAdjointProjectionMap
      (tensorPullbackBifunctor l E b (o.geometry f)))
    ((SpTowerCalculus.openDIdIso l E b o X).app M)).1 (hC M)

end AlgebraicGeometry.ProEtale.SpTowerProjection
