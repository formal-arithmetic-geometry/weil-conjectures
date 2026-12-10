/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwist
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerRealizationShift

/-!
# The twisted pullback as a tensor product with the Tate line

The twisted pullback `f^*(-)(1)[2]` of coefficient towers (`twistedPullback`) is defined through
the realization of towers as strict systems, by the inverse image and the tensor/Hom twisting by
the Tate line. We read it in strict systems, and compare the twist with the derived tensor product
by the Tate line.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistedPullbackRealizationIso`: the realization of
  `f^* K (1)[2]` is the twisted inverse image of the realization of `K`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.nonempty_twistShiftIsoTensor`: the twist followed
  by the shift by two is the derived tensor product with the Tate line shifted by two.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.nonempty_tensorUnitIso`: the derived tensor
  product with the coefficient unit is the identity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The realization of the twisted pullback `f^* K (1)[2]` of a tower `K` is the inverse image of
the realization of `K`, followed by the twist and the shift by two. -/
def twistedPullbackRealizationIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}} (f : X ⟶ Y)
    {c : Chern l E X} (t : Twisting l E c) :
    twistedPullback l E b o q f t ⋙ (realization l E b X (q.abelian X)).functor ≅
      (realization l E b Y (q.abelian Y)).functor ⋙
        (SpTowerShriek.pull l E b (o.geometry f) ⋙ t.T l E ⋙ shiftFunctor _ (2 : ℤ)) :=
  let RX := realization l E b X (q.abelian X)
  let RY := realization l E b Y (q.abelian Y)
  let pull := SpTowerShriek.pull l E b (o.geometry f)
  let e : (RY.functor ⋙ pull ⋙ RX.inverse ⋙ RX.functor ⋙ t.T l E ⋙ RX.inverse) ⋙ RX.functor ≅
      RY.functor ⋙ pull ⋙ t.T l E :=
    Functor.isoWhiskerLeft (RY.functor ⋙ pull ⋙ RX.inverse ⋙ RX.functor ⋙ t.T l E)
        RX.counitIso ≪≫
      Functor.isoWhiskerLeft (RY.functor ⋙ pull) (Functor.isoWhiskerRight RX.counitIso (t.T l E))
  (Functor.isoWhiskerLeft (etalePullback l E b o q f ⋙ towerTwist l E b q t)
      (RX.functor.commShiftIso (2 : ℤ)) :) ≪≫
    Functor.isoWhiskerRight e (shiftFunctor _ (2 : ℤ))

/-- If `ℓ` is invertible on `X`, the Tate twist of strict systems followed by the shift by two
is the derived tensor product with the Tate line shifted by two. -/
theorem nonempty_twistShiftIsoTensor (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) (c : Chern l E X) (t : Twisting l E c) :
    Nonempty (t.T l E ⋙ shiftFunctor _ (2 : ℤ) ≅
      (Functor.curry.obj (SpTowerShriek.tensor l E b X)).obj ((line l E c)⟦(2 : ℤ)⟧)) := by
  sorry

/-- The derived tensor product of strict systems with the coefficient unit is the identity. -/
theorem nonempty_tensorUnitIso (b : SpTowerShriek.Base l E) (S : Scheme.{u}) :
    Nonempty ((Functor.curry.obj (SpTowerShriek.tensor l E b S)).obj (unit S (Arings l E S)) ≅
      𝟭 _) := by
  have key {C : Type (u + 2)} [Category.{u + 2} C] [MonoidalCategory C] {U : C}
      (e : U ≅ MonoidalCategory.tensorUnit C) :
      Nonempty ((Functor.curry.obj (MonoidalCategory.tensor C)).obj U ≅ 𝟭 C) :=
    ⟨NatIso.ofComponents (fun K ↦ (MonoidalCategory.tensor C).mapIso (e.prod (Iso.refl K)) ≪≫
      MonoidalCategoryStruct.leftUnitor K) fun f ↦ by
        simp only [Functor.curry_obj_obj_map, Functor.mapIso_hom, Iso.trans_hom, Iso.prod_hom,
          Iso.refl_hom, MonoidalCategory.tensor_map, Functor.id_map, Category.assoc]
        rw [← MonoidalCategory.leftUnitor_naturality f]
        simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
          MonoidalCategory.whisker_exchange_assoc]⟩
  obtain ⟨⟨M, hM⟩⟩ := b.tensorNormalization S
  simp only [SpTowerShriek.tensor]
  rw [← hM]
  exact @key _ _ M.closed.monoidal _
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫
      (RingedSiteDualityModel.unitIso.{u + 1, u, u + 1, u + 2} M).symm)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
