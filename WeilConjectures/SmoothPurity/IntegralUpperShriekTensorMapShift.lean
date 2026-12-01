/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.CategoryTheory.Triangulated.Generators
public import WeilConjectures.PoincareDuality.ProjectionFormulaShiftIntegral
public import WeilConjectures.SmoothPurity.IntegralUpperShriekTensorMap

/-!
# The integral purity map is a morphism of triangulated functors

Let `f : X ⟶ Y` be a morphism of separated `k`-schemes of finite type and `E ⊆ ℚ̄_ℓ` a finite
extension of `ℚ_ℓ`. Both sides of the purity map
```
γ_{f,K} : Lf^* K ⊗ Rf^! 𝒪_E ⟶ Rf^! K
```
are triangulated functors of `K ∈ Dᵇc(Y)⟦𝒪̲_E⟧`, and `γ_{f,-}` is a natural transformation
compatible with the shifts
(`ProEtale.CondensedRing.PadicIntegersRingObj.upperShriekUnitTensorMapNatTrans`). Hence the
objects `K` for which `γ_{f,K}` is an isomorphism form a triangulated subcategory. This is the
`𝒪_E`-analogue of `WeilConjectures.TraceFormula.PurityTensorMapShift`.

The compatibility with the shifts is obtained by writing the adjoint
`Rf_! (Lf^* K ⊗ Rf^! 𝒪_E) ⟶ K` of `γ_{f,K}` as a composite of natural transformations which
commute with the shifts: the braiding, the inverse of the exceptional projection formula, the
counit of `Rf_! ⊣ Rf^!` at the unit and the left unitor
(`ProEtale.CondensedRing.PadicIntegersRingObj.upperShriekUnitTensorAdjointNatTrans`).

## Main statements

- `PadicIntegersRingObj.upperShriekUnitTensorMap_naturality`: `γ_{f,K}` is natural in `K`.
- `PadicIntegersRingObj.commShift_upperShriekUnitTensorMapNatTrans`: `γ_{f,-}` commutes with
  the shifts.
- `PadicIntegersRingObj.isIso_upperShriekUnitTensorMap_of_triangEnvelope`: if `γ_{f,K}` is an
  isomorphism for `K` in a class `P`, it is one for `K` in the triangulated envelope of `P`.
- `PadicIntegersRingObj.isIso_upperShriekUnitTensorMap_of_distinguished`,
  `PadicIntegersRingObj.isIso_upperShriekUnitTensorMap_shift_iff`: two out of three and shifts.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

attribute [local instance] boundedConstructibleBraiding

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The adjoint `Rf_! (Lf^* K ⊗ Rf^! 𝒪_E) ⟶ K` of the purity map, as a natural transformation in
`K`: the braiding, the inverse of the exceptional projection formula, the counit of
`Rf_! ⊣ Rf^!` at the unit and the left unitor. -/
noncomputable def upperShriekUnitTensorAdjointNatTrans (f : X ⟶ Y) :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ⋙
        (curriedTensor _).flip.obj ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _))) ⋙
      boundedConstructibleLowerShriek ℓ E f ⟶ 𝟭 _ :=
  Functor.whiskerRight (Functor.whiskerLeft
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f)
      (boundedConstructibleBraidingNatTrans₁
        ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _))))
      (boundedConstructibleLowerShriek ℓ E f) ≫
    inv (boundedConstructibleExceptionalProjectionOfCompactificationNatTrans ℓ E
      (compactificationOverField f) ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _))) ≫
    (curriedTensor _).map ((boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app (𝟙_ _)) ≫
    leftUnitorNatTrans _

/-- The components of `upperShriekUnitTensorAdjointNatTrans` are the adjoints of the purity
maps. -/
lemma upperShriekUnitTensorAdjointNatTrans_app (f : X ⟶ Y)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (upperShriekUnitTensorAdjointNatTrans ℓ E f).app K =
      (boundedConstructibleLowerShriek ℓ E f).map (β_ _ _).hom ≫
        inv (((boundedConstructibleExceptionalProjection ℓ E f).app
          ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _))).app K) ≫
        ((boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app (𝟙_ _) ▷ K) ≫
        (λ_ K).hom := by
  simp only [upperShriekUnitTensorAdjointNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, boundedConstructibleBraidingNatTrans₁_app, NatIso.isIso_inv_app,
    curriedTensor_map_app, leftUnitorNatTrans_app]
  rfl

/-- The purity map is the exceptional adjoint of the components of
`upperShriekUnitTensorAdjointNatTrans`. -/
lemma upperShriekUnitTensorMap_eq_homEquiv (f : X ⟶ Y)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    upperShriekUnitTensorMap ℓ E f K =
      (boundedConstructibleUpperShriekAdjunction ℓ E f).homEquiv _ _
        ((upperShriekUnitTensorAdjointNatTrans ℓ E f).app K) := by
  rw [upperShriekUnitTensorAdjointNatTrans_app]
  rfl

/-- The purity map `γ_{f,K}` is natural in `K`. -/
@[reassoc]
lemma upperShriekUnitTensorMap_naturality (f : X ⟶ Y)
    {K K' : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (φ : K ⟶ K') :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).map φ ▷ _ ≫
        upperShriekUnitTensorMap ℓ E f K' =
      upperShriekUnitTensorMap ℓ E f K ≫ (boundedConstructibleUpperShriek ℓ E f).map φ := by
  rw [upperShriekUnitTensorMap_eq_homEquiv, upperShriekUnitTensorMap_eq_homEquiv]
  exact ((boundedConstructibleUpperShriekAdjunction ℓ E f).homEquiv_naturality_left _ _).symm.trans
    ((congrArg _ ((upperShriekUnitTensorAdjointNatTrans ℓ E f).naturality φ)).trans
      ((boundedConstructibleUpperShriekAdjunction ℓ E f).homEquiv_naturality_right _ _))

/-- The adjoint of the purity map commutes with the shifts, being a composite of natural
transformations which do. -/
instance commShift_upperShriekUnitTensorAdjointNatTrans (f : X ⟶ Y) :
    NatTrans.CommShift (upperShriekUnitTensorAdjointNatTrans ℓ E f) ℤ := by
  have := NatTrans.CommShift.of_isIso
    (boundedConstructibleExceptionalProjectionOfCompactificationNatTrans ℓ E
      (compactificationOverField f)
      ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _))) ℤ
  dsimp only [upperShriekUnitTensorAdjointNatTrans]
  infer_instance

/-- The purity map `γ_{f,K} : Lf^* K ⊗ Rf^! 𝒪_E ⟶ Rf^! K`, as a natural transformation in
`K`. -/
@[simps]
noncomputable def upperShriekUnitTensorMapNatTrans (f : X ⟶ Y) :
    boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ⋙
        (curriedTensor _).flip.obj ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _)) ⟶
      𝟭 _ ⋙ boundedConstructibleUpperShriek ℓ E f where
  app K := upperShriekUnitTensorMap ℓ E f K
  naturality _ _ φ := upperShriekUnitTensorMap_naturality ℓ E f φ

/-- The purity map commutes with the shifts. -/
instance commShift_upperShriekUnitTensorMapNatTrans (f : X ⟶ Y) :
    NatTrans.CommShift (upperShriekUnitTensorMapNatTrans ℓ E f) ℤ :=
  NatTrans.CommShift.of_homEquiv (boundedConstructibleUpperShriekAdjunction ℓ E f)
    (upperShriekUnitTensorAdjointNatTrans ℓ E f) _
    (upperShriekUnitTensorMap_eq_homEquiv ℓ E f)

/-- The objects `K` for which the purity map `γ_{f,K}` is an isomorphism form a triangulated
subcategory. -/
instance isTriangulated_isoLocus_upperShriekUnitTensorMapNatTrans (f : X ⟶ Y) :
    (upperShriekUnitTensorMapNatTrans ℓ E f).isoLocus.IsTriangulated := by
  have : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).IsTriangulated :=
    inferInstance
  have : (boundedConstructibleUpperShriek ℓ E f).IsTriangulated := inferInstance
  have : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ⋙
      (curriedTensor _).flip.obj
        ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _))).IsTriangulated := inferInstance
  have : (𝟭 _ ⋙ boundedConstructibleUpperShriek ℓ E f).IsTriangulated := inferInstance
  infer_instance

/-- **Dévissage for the purity map**: if `γ_{f,K}` is an isomorphism for the objects `K` of a
class `P`, it is an isomorphism for every `K` in the triangulated subcategory generated by `P`. -/
lemma isIso_upperShriekUnitTensorMap_of_triangEnvelope (f : X ⟶ Y)
    {P : ObjectProperty (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)}
    (h : ∀ K, P K → IsIso (upperShriekUnitTensorMap ℓ E f K))
    {K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (hK : P.triangEnvelope K) :
    IsIso (upperShriekUnitTensorMap ℓ E f K) :=
  (P.triangEnvelope_le_iff (Q := (upperShriekUnitTensorMapNatTrans ℓ E f).isoLocus)).2 h K hK

/-- **Two out of three for the purity map**: for a distinguished triangle
`K₁ ⟶ K₂ ⟶ K₃ ⟶ K₁[1]` of `Dᵇc(Y)⟦𝒪̲_E⟧`, if `γ_{f,K₁}` and `γ_{f,K₃}` are isomorphisms, so is
`γ_{f,K₂}`. -/
lemma isIso_upperShriekUnitTensorMap_of_distinguished (f : X ⟶ Y)
    (T : Pretriangulated.Triangle (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧))
    (hT : T ∈ Pretriangulated.distinguishedTriangles)
    [IsIso (upperShriekUnitTensorMap ℓ E f T.obj₁)]
    [IsIso (upperShriekUnitTensorMap ℓ E f T.obj₃)] :
    IsIso (upperShriekUnitTensorMap ℓ E f T.obj₂) :=
  ObjectProperty.ext_of_isTriangulatedClosed₂ (upperShriekUnitTensorMapNatTrans ℓ E f).isoLocus T
    hT (inferInstanceAs (IsIso (upperShriekUnitTensorMap ℓ E f T.obj₁)))
    (inferInstanceAs (IsIso (upperShriekUnitTensorMap ℓ E f T.obj₃)))

/-- The purity map `γ_{f,K[n]}` is an isomorphism if and only if `γ_{f,K}` is. -/
lemma isIso_upperShriekUnitTensorMap_shift_iff (f : X ⟶ Y)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (n : ℤ) :
    IsIso (upperShriekUnitTensorMap ℓ E f (K⟦n⟧)) ↔ IsIso (upperShriekUnitTensorMap ℓ E f K) :=
  NatTrans.isIso_app_shift_iff (upperShriekUnitTensorMapNatTrans ℓ E f) K n

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
