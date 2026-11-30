/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralScalarBoundaryConditions

/-! # Finite-stage coefficient presentations agree with the coefficient-level ones

The coefficient construction is stated for an arbitrary `FieldStage`, while the realizations use
the coefficient fields `Coefficient l (PadicAlgCl l) E` directly. At `finiteField l E` the two
presentations give the same categories, functors and arrows; this file records these
identifications.

## Implementation details

The two presentations carry definitionally equal but syntactically different instance terms
(the field structure is a projection of `finiteField l E` on one side and is found by instance
search on the other). Unifying applied functors across the presentations is very expensive,
whereas unifying the functors themselves is cheap. The identifications are therefore recorded
for categories, category structures and functors, and transported to objects and arrows by
congruence.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
set_option synthInstance.maxSize 2048
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false
attribute [local irreducible] HasDerivedCategory.standard Padic
  CategoryTheory.ScalarLocalization.category
  Padic.coefficientExtensionIntegers Padic.coefficientExtensionUniformizer
attribute [local instance 2000] Shrink.instField
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.LocallyFiniteAdicCompactSupport
open AlgebraicallyClosedCoefficients (Index Coefficient coefficientInclusion)
open ConstructibleExceptionalCoefficients

section Congruence

universe u₁ v₁ u₂ v₂

/-- Functors identified across equal categories send identified arrows to identified arrows. -/
theorem map_heq_congr {C C' : Type u₁} {D D' : Type u₂} [iC : Category.{v₁} C]
    [iC' : Category.{v₁} C'] [iD : Category.{v₂} D] [iD' : Category.{v₂} D'] (hC : C = C')
    (hD : D = D') (hiC : HEq iC iC') (hiD : HEq iD iD') {F : C ⥤ D} {F' : C' ⥤ D'}
    (hF : HEq F F') {A B : C} (g : A ⟶ B) {A' B' : C'} (g' : A' ⟶ B') (hA : HEq A A')
    (hB : HEq B B') (hg : HEq g g') : HEq (F.map g) (F'.map g') := by
  subst hC hD
  cases hiC; cases hiD; cases hF; cases hA; cases hB; cases hg
  rfl

/-- Functors identified across equal categories send identified objects to identified objects. -/
theorem obj_heq_congr {C C' : Type u₁} {D D' : Type u₂} [iC : Category.{v₁} C]
    [iC' : Category.{v₁} C'] [iD : Category.{v₂} D] [iD' : Category.{v₂} D'] (hC : C = C')
    (hD : D = D') (hiC : HEq iC iC') (hiD : HEq iD iD') {F : C ⥤ D} {F' : C' ⥤ D'}
    (hF : HEq F F') {A : C} {A' : C'} (hA : HEq A A') : HEq (F.obj A) (F'.obj A') := by
  subst hC hD
  cases hiC; cases hiD; cases hF; cases hA
  rfl

/-- Identified natural transformations have identified components at identified objects. -/
theorem app_heq_congr {C C' : Type u₁} {D D' : Type u₂} [iC : Category.{v₁} C]
    [iC' : Category.{v₁} C'] [iD : Category.{v₂} D] [iD' : Category.{v₂} D'] (hC : C = C')
    (hD : D = D') (hiC : HEq iC iC') (hiD : HEq iD iD') {F G : C ⥤ D} {F' G' : C' ⥤ D'}
    (hF : HEq F F') (hG : HEq G G') (α : F ⟶ G) (α' : F' ⟶ G') (hα : HEq α α') {A : C} {A' : C'}
    (hA : HEq A A') : HEq (α.app A) (α'.app A') := by
  subst hC hD
  cases hiC; cases hiD; cases hF; cases hG; cases hα; cases hA
  rfl

end Congruence

variable (l : ℕ) [Fact l.Prime] (E : Index l (PadicAlgCl l)) (T : Scheme.{u})

/-- The finite-stage integral category is the coefficient-level one. -/
theorem finiteField_integralCategory :
    (@sfIntegralConstructibleCategory l _ (finiteField l E).carrier (finiteField l E).field
      (finiteField l E).algebra (finiteField l E).finite T) =
      sfIntegralConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) T := rfl

/-- The finite-stage rational category is the coefficient-level one. -/
theorem finiteField_rationalCategory :
    (@sfRationalConstructibleCategory l _ (finiteField l E).carrier (finiteField l E).field
      (finiteField l E).algebra (finiteField l E).finite T) =
      sfRationalConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) T := rfl

/-- The finite-stage integral category structure is the coefficient-level one. -/
theorem finiteField_integralCategory_instance :
    HEq (inferInstance : Category (@sfIntegralConstructibleCategory l _ (finiteField l E).carrier
        (finiteField l E).field (finiteField l E).algebra (finiteField l E).finite T))
      (inferInstance : Category
        (sfIntegralConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) T)) := HEq.rfl

/-- The finite-stage rational category structure is the coefficient-level one. -/
theorem finiteField_rationalCategory_instance :
    HEq (inferInstance : Category (@sfRationalConstructibleCategory l _ (finiteField l E).carrier
        (finiteField l E).field (finiteField l E).algebra (finiteField l E).finite T))
      (inferInstance : Category
        (sfRationalConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) T)) := HEq.rfl

/-- The finite-stage raw localization is the coefficient-level one. -/
theorem finiteField_localization :
    HEq (@sfRationalConstructibleLocalization l _ (finiteField l E).carrier
        (finiteField l E).field (finiteField l E).algebra (finiteField l E).finite T)
      (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) T) := HEq.rfl

/-- The finite-stage raw localization agrees with the coefficient-level one on objects. -/
theorem finiteField_localization_obj
    (S : sfIntegralConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) T) :
    (@sfRationalConstructibleLocalization l _ (finiteField l E).carrier
        (finiteField l E).field (finiteField l E).algebra (finiteField l E).finite T).obj S =
      (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) T).obj S :=
  eq_of_heq (obj_heq_congr (finiteField_integralCategory l E T)
    (finiteField_rationalCategory l E T) (finiteField_integralCategory_instance l E T)
    (finiteField_rationalCategory_instance l E T) (finiteField_localization l E T) HEq.rfl)

/-- The finite-stage raw localization agrees with the coefficient-level one on arrows. -/
theorem finiteField_localization_map_heq
    {S S' : sfIntegralConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) T}
    (g : S ⟶ S') :
    HEq ((@sfRationalConstructibleLocalization l _ (finiteField l E).carrier
        (finiteField l E).field (finiteField l E).algebra (finiteField l E).finite T).map g)
      ((sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) T).map g) :=
  map_heq_congr (finiteField_integralCategory l E T) (finiteField_rationalCategory l E T)
    (finiteField_integralCategory_instance l E T) (finiteField_rationalCategory_instance l E T)
    (finiteField_localization l E T) _ _ HEq.rfl HEq.rfl HEq.rfl

/-- Endpoint-recorded form of `finiteField_localization_map_heq`. -/
theorem finiteField_localization_map
    {S S' : sfIntegralConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) T}
    (g : S ⟶ S') :
    ArrowHEq (C := sfRationalConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) T)
      ((@sfRationalConstructibleLocalization l _ (finiteField l E).carrier
        (finiteField l E).field (finiteField l E).algebra (finiteField l E).finite T).map g)
      ((sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) T).map g) :=
  ⟨finiteField_localization_obj l E T S, finiteField_localization_obj l E T S',
    finiteField_localization_map_heq l E T g⟩

end WeilConjectures.LocallyFiniteAdicCompactSupport
