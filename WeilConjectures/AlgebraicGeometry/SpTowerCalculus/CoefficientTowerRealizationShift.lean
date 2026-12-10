/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces

/-!
# The realization of coefficient towers is triangulated

The realization `realization l E b T a` of the derived category of coefficient towers on `T` as
the derived category of strict systems is the derived functor of an additive equivalence of
abelian categories. Its functor and its inverse therefore commute with shifts and are
triangulated.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (T : Scheme.{u}) (a : SpCoefficientTowersAbelian l E T)

noncomputable instance : (realization l E b T a).functor.CommShift ℤ := by
  let := a.hasDerived
  let := b.realizationAdditive T
  change ((b.realization T).functor.mapDerivedCategory).CommShift ℤ
  infer_instance

noncomputable instance : (realization l E b T a).inverse.CommShift ℤ := by
  let := a.hasDerived
  let := b.realizationAdditive T
  change ((b.realization T).inverse.mapDerivedCategory).CommShift ℤ
  infer_instance

instance : (realization l E b T a).functor.IsTriangulated := by
  let := a.hasDerived
  let := b.realizationAdditive T
  change ((b.realization T).functor.mapDerivedCategory).IsTriangulated
  infer_instance

instance : (realization l E b T a).inverse.IsTriangulated := by
  let := a.hasDerived
  let := b.realizationAdditive T
  change ((b.realization T).inverse.mapDerivedCategory).IsTriangulated
  infer_instance

end AlgebraicGeometry.ProEtale.SpTowerCalculus
