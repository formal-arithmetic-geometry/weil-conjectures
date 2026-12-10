/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerCompactSupportProjectionFormulaCore
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMap

/-!
# The proper projection map on towers as a natural transformation

For a geometry `g` of `f : X ⟶ Y` on strict towers, the proper projection map
`Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` is natural in `B`. We obtain it as a component of the right
adjoint projection map `CategoryTheory.Adjunction.rightAdjointProjectionMap` of `f^* ⊣ Rf_*`,
and show that it is invertible as soon as its levels are.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerProjection.tensorPullbackBifunctor`: the comparison
  `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B` of a geometry, as a morphism of bifunctors.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.projectionNatTrans`: the proper projection map
  `Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` as a natural transformation in `B`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerProjection.projectionNatTrans_app`: its components are the
  maps `SpTowerProjection.properMap`.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.isIso_properMap_of_finite`: the proper projection
  map is invertible if the finite proper projection maps are invertible at every level.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (b : Base l E)

/-- The comparison `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` of a geometry `g` of `f`, as a morphism of
bifunctors. -/
def tensorPullbackBifunctor {X Y : Scheme.{u}} {f : X ⟶ Y} (g : Geometry l E b f) :
    (Functor.postcompose₂.obj (pull l E b g)).obj (Functor.curry.obj (tensor l E b Y)) ⟶
      (((Functor.whiskeringLeft₂ _).obj (pull l E b g)).obj (pull l E b g)).obj
        (Functor.curry.obj (tensor l E b X)) where
  app A :=
    { app B := g.tensorPullback.hom.app (A, B)
      naturality B B' h := by
        simpa using g.tensorPullback.hom.naturality (Prod.mkHom (𝟙 A) h) }
  naturality A A' h := by
    ext B
    simpa using g.tensorPullback.hom.naturality (Prod.mkHom h (𝟙 B))

/-- The proper projection map `Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` of a geometry `g` of `f`, as a
natural transformation in `B`. -/
def projectionNatTrans {X Y : Scheme.{u}} {f : X ⟶ Y} (g : Geometry l E b f) (M : D l E X) :
    (Functor.curry.obj (tensor l E b Y)).obj ((push l E b g).obj M) ⟶
      pull l E b g ⋙ (Functor.curry.obj (tensor l E b X)).obj M ⋙ push l E b g :=
  ((adjunction l E b g).rightAdjointProjectionMap (tensorPullbackBifunctor l E b g)).app M

/-- The components of `projectionNatTrans` at an extension by zero are the proper projection
maps `properMap` of a compactification. -/
theorem projectionNatTrans_app (o : Operations l E b) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (c : Compactification f) (C : D l E X) (B : D l E Y) :
    (projectionNatTrans l E b (o.geometry c.g) ((openD l E b (o.openOp c.i)).obj C)).app B =
      properMap l E b o c C B :=
  rfl

/-- The proper projection map `properMap` of a compactification is invertible if the finite
proper projection maps are invertible at every level. -/
theorem isIso_properMap_of_finite (o : Operations l E b) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (c : Compactification f) (C : D l E X) (B : D l E Y)
    (h : ∀ n : ℕ, IsIso (finiteProperMap l E b (o.geometry c.g) n
      ((openD l E b (o.openOp c.i)).obj C) B)) :
    IsIso (properMap l E b o c C B) := by
  have hp := (isIso_projection_iff l E b o c C B).2 h
  rw [projection_eq_properMap_comp] at hp
  have : IsIso (Prod.mkHom (𝟙 C) ((o.comp c.i c.g).hom.app B ≫
      (eqToIso (congrArg (fun h ↦ pull l E b (o.geometry h)) c.comm.symm)).hom.app B)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  exact IsIso.of_isIso_comp_right _ ((push l E b (o.geometry c.g)).map
    ((o.openTensor c.i C ((pull l E b (o.geometry c.g)).obj B)).hom ≫
      (openD l E b (o.openOp c.i)).map ((tensor l E b X).map
        (Prod.mkHom (𝟙 C) ((o.comp c.i c.g).hom.app B ≫
          (eqToIso (congrArg (fun h ↦ pull l E b (o.geometry h)) c.comm.symm)).hom.app B)))))

end AlgebraicGeometry.ProEtale.SpTowerProjection
