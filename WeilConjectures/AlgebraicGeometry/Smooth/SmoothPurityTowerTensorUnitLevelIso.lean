/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistTensor
public import WeilConjectures.CategoryTheory.Adjunction.UnitIsoDescent

/-!
# The level unit constraint of strict systems

The unit constraint `tensorUnitIso : O ⊗ - ≅ 𝟭` of strict systems on a scheme `S`, read through
level `n` evaluation and the tensor evaluation, is a natural isomorphism
`Ev_n O ⊗ Ev_n N ≅ Ev_n N` on level `n` evaluations of strict systems. We descend it along level
`n` evaluation, using any left adjoint of level evaluation with invertible unit, to a level `n`
unit constraint `levelTensorUnitIso : Ev_n O ⊗ - ≅ 𝟭` on all level `n` complexes; it does not
depend on that choice (`levelTensorUnitIso_eq`).

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTensorUnitIso`: the level `n` unit constraint.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_tensorUnitIso_hom_app`: the level formula
  for `tensorUnitIso`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (S : Scheme.{u}) (n : ℕ)

/-- The unit constraint of strict systems read through level `n` evaluation:
`Ev_n O ⊗ Ev_n N ≅ Ev_n (O ⊗ N) ≅ Ev_n N`. -/
def evaluatedTensorUnitIso :
    SpTowerShriek.Ev l E S n ⋙ (Functor.curry.obj ((b.calculus S).levelClosed n).tensor).obj
        ((SpTowerShriek.Ev l E S n).obj (unit S (Arings l E S))) ≅
      SpTowerShriek.Ev l E S n ⋙ 𝟭 _ :=
  NatIso.ofComponents
    (fun N ↦ (((b.calculus S).tensorEvaluation n).app (unit S (Arings l E S), N)).symm ≪≫
      (SpTowerShriek.Ev l E S n).mapIso ((tensorUnitIso l E b S).app N)) fun {N N'} f ↦ by
    have h₁ := ((b.calculus S).tensorEvaluation n).inv.naturality
      (Prod.mkHom (𝟙 (unit S (Arings l E S))) f)
    have h₂ := (tensorUnitIso l E b S).hom.naturality f
    dsimp at h₁ h₂ ⊢
    erw [CategoryTheory.Functor.map_id] at h₁
    rw [reassoc_of% h₁, Category.assoc]
    exact congrArg _ (((SpTowerShriek.Ev l E S n).map_comp _ _).symm.trans
      ((congrArg (SpTowerShriek.Ev l E S n).map h₂).trans
        ((SpTowerShriek.Ev l E S n).map_comp _ _)))

/-- **The level `n` unit constraint.** The isomorphism `Ev_n O ⊗ - ≅ 𝟭` of level `n` derived
functors obtained from the unit constraint `tensorUnitIso` of strict systems:
`evaluatedTensorUnitIso` descended along level `n` evaluation, by a left adjoint `L ⊣ Ev_n` with
invertible unit. It does not depend on that adjunction (`levelTensorUnitIso_eq`). -/
def levelTensorUnitIso {L : proEtaleDerivedCategory S (SpTowerShriek.R l E n) ⥤
      SpTowerShriek.D l E S}
    (adj : L ⊣ SpTowerShriek.Ev l E S n) [IsIso adj.unit] :
    (Functor.curry.obj ((b.calculus S).levelClosed n).tensor).obj
        ((SpTowerShriek.Ev l E S n).obj (unit S (Arings l E S))) ≅ 𝟭 _ :=
  adj.isoOfWhiskerLeft (evaluatedTensorUnitIso l E b S n)

/-- On the level `n` evaluation of a strict system, `levelTensorUnitIso` is
`evaluatedTensorUnitIso`. -/
theorem levelTensorUnitIso_hom_app_ev {L : proEtaleDerivedCategory S (SpTowerShriek.R l E n) ⥤
      SpTowerShriek.D l E S}
    (adj : L ⊣ SpTowerShriek.Ev l E S n) [IsIso adj.unit] (N : SpTowerShriek.D l E S) :
    (levelTensorUnitIso l E b S n adj).hom.app ((SpTowerShriek.Ev l E S n).obj N) =
      (evaluatedTensorUnitIso l E b S n).hom.app N :=
  adj.isoOfWhiskerLeft_hom_app_obj _ N

/-- `levelTensorUnitIso` does not depend on the chosen left adjoint of level evaluation. -/
theorem levelTensorUnitIso_eq
    {L L' : proEtaleDerivedCategory S (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E S}
    (adj : L ⊣ SpTowerShriek.Ev l E S n) [IsIso adj.unit]
    (adj' : L' ⊣ SpTowerShriek.Ev l E S n) [IsIso adj'.unit] :
    levelTensorUnitIso l E b S n adj = levelTensorUnitIso l E b S n adj' :=
  Iso.ext (Adjunction.natTrans_ext_of_app_obj adj fun N ↦ by
    rw [levelTensorUnitIso_hom_app_ev, levelTensorUnitIso_hom_app_ev])

/-- **Level formula for the unit constraint.** At level `n`, the unit constraint
`tensorUnitIso : O ⊗ - ≅ 𝟭` of strict systems is the level `n` unit constraint
`levelTensorUnitIso`, through the tensor evaluation. -/
theorem ev_map_tensorUnitIso_hom_app
    {L : proEtaleDerivedCategory S (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E S}
    (adj : L ⊣ SpTowerShriek.Ev l E S n) [IsIso adj.unit] (N : SpTowerShriek.D l E S) :
    (SpTowerShriek.Ev l E S n).map ((tensorUnitIso l E b S).hom.app N) =
      ((b.calculus S).tensorEvaluation n).hom.app (unit S (Arings l E S), N) ≫
        (levelTensorUnitIso l E b S n adj).hom.app ((SpTowerShriek.Ev l E S n).obj N) := by
  rw [levelTensorUnitIso_hom_app_ev]
  simp [evaluatedTensorUnitIso]

/-- **Level formula for the inverse unit constraint.** At level `n`, the inverse of the unit
constraint `tensorUnitIso` of strict systems is the inverse of the level `n` unit constraint
`levelTensorUnitIso`, through the tensor evaluation. -/
theorem ev_map_tensorUnitIso_inv_app
    {L : proEtaleDerivedCategory S (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E S}
    (adj : L ⊣ SpTowerShriek.Ev l E S n) [IsIso adj.unit] (N : SpTowerShriek.D l E S) :
    (SpTowerShriek.Ev l E S n).map ((tensorUnitIso l E b S).inv.app N) ≫
        ((b.calculus S).tensorEvaluation n).hom.app (unit S (Arings l E S), N) =
      (levelTensorUnitIso l E b S n adj).inv.app ((SpTowerShriek.Ev l E S n).obj N) := by
  rw [← cancel_epi ((SpTowerShriek.Ev l E S n).map ((tensorUnitIso l E b S).hom.app N)),
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, ev_map_tensorUnitIso_hom_app l E b S n adj]
  simp

end AlgebraicGeometry.ProEtale.SpTowerCalculus
