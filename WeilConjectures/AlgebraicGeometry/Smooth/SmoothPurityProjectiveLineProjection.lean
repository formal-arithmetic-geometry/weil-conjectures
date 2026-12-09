/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerCompactSupportProjectionFormulaCore

/-!
# The projection formula for the projective line on bounded below towers

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible, and `O_E(1)` the Tate line of Chern data on `P`. We show that
the tower projection map `Rq_{*,•}(O_E(1)[2]) ⊗ K ⟶ Rq_{*,•}(O_E(1)[2] ⊗ q^* K)` of the
compactification `(𝟙, q)` is invertible for every bounded below tower `K` on `S`, given its
finite counterpart at every level.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_finiteProperMap_projectiveLine`: at every
  level `n`, the finite proper projection map is invertible.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_projection_projectiveLine`: the tower
  projection map is invertible.

## Implementation details

Invertibility of the tower projection map is tested level by level
(`SpTowerProjection.isIso_projection_iff`). The finite statement is still open (`sorry`): it is
the projection formula for the proper morphism `q` with coefficients `O_E/ℓ^{n+1}`, with the
level `n` Tate line in the first variable and a bounded below complex in the second. The
missing input is the comparison of `SpTowerProjection.finiteProperMap`, which is built from the
specified evaluation comparisons of the tower operations, with the pro-étale projection map of
`q`, and the projection formula for bounded below complexes (the pro-étale projection formula
on master needs constructible inputs of finite Tor dimension).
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

/-- At every level `n`, the finite proper projection map of the projective line
`q : ℙ¹_S ⟶ S` is invertible at the extension by zero along the identity of the twisted Tate
line `O_E(1)[2]` and at every bounded below tower `K` on `S`. -/
theorem isIso_finiteProperMap_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (n : ℕ) (K : SpTowerShriek.D l E S)
    (m : ℤ) (hK : K.IsGE m) :
    IsIso (SpTowerProjection.finiteProperMap l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n
      ((SpTowerShriek.openD l E b (o.openOp (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)))).obj
        ((line l E c)⟦(2 : ℤ)⟧)) K) := by
  sorry

/-- The tower projection map `Rq_{*,•}(O_E(1)[2]) ⊗ K ⟶ Rq_{*,•}(O_E(1)[2] ⊗ q^* K)` of the
projective line `q : ℙ¹_S ⟶ S` is invertible at every bounded below tower `K` on `S`. -/
theorem isIso_projection_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (K : SpTowerShriek.D l E S)
    (m : ℤ) (hK : K.IsGE m) :
    IsIso (SpTowerShriek.projection l E b o (projectiveLineCompactification S)
      ((line l E c)⟦(2 : ℤ)⟧) K) :=
  (SpTowerProjection.isIso_projection_iff l E b o _ _ _).2 fun n ↦
    isIso_finiteProperMap_projectiveLine l E S k b o c n K m hK

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
