/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.ProjectionFormulaBaseChangeIntegral
public import WeilConjectures.SmoothPurity.IntegralUpperShriekBaseChange
public import WeilConjectures.SmoothPurity.IntegralUpperShriekTensorMapBaseChange
public import WeilConjectures.SmoothPurity.RationalAdjunction
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalCompatible
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalUnique

/-!
# The smooth purity isomorphism with coefficients in `𝒪_E`

Let `f : X ⟶ Y` be a morphism of separated `k`-schemes of finite type which is smooth of pure
relative dimension `d`, and `E ⊆ ℚ̄_ℓ` a finite extension of `ℚ_ℓ`. This file specifies the
purity isomorphism, natural in `K ∈ Dᵇc(Y)⟦𝒪̲_E⟧`,
```
γ_{f,𝒪_E}(K) : f^* K (d)[2d] = f^* K ⊗ 𝒪_{E,X}(d)[2d] ≅ f^! K
```
(`ProEtale.CondensedRing.PadicIntegersRingObj.smoothPurityIso`), and proves that it is
compatible with base change
(`ProEtale.CondensedRing.PadicIntegersRingObj.smoothPurityIso_baseChange`).

## The construction

`γ_{f,𝒪_E}(K)` is the composite of `f^* K ⊗ o_f` with the purity map
`f^* K ⊗ Rf^! 𝒪_{E,Y} ⟶ Rf^! K` (`PadicIntegersRingObj.upperShriekUnitTensorMap`, an isomorphism
by `PadicIntegersRingObj.isIso_upperShriekUnitTensorMap`), where
`o_f : 𝒪_{E,X}(d)[2d] ⟶ Rf^! 𝒪_{E,Y}` is the orientation
(`PadicIntegersRingObj.smoothOrientation`): a lift of the canonical finite orientations
(`IsIntegralSmoothOrientation`, `PadicIntegersRingObj.smoothOrientation_spec`), which exists since
the canonical finite orientations are compatible with the change of level
(`exists_isIntegralSmoothOrientation`) and is unique
(`PadicIntegersRingObj.eq_smoothOrientation_of_isIntegralSmoothOrientation`).

## Base change

For a cartesian square with `f` and `f'` smooth of pure relative dimension `d`, the exceptional
base change map `β : g'^* f^! K ⟶ f'^! g^* K` satisfies `β ∘ g'^* γ_f(K) = γ_{f'}(g^* K)`, the
sources being identified by the tensor structure of `g'^*`, the pullback comparison
`g'^* f^* ≅ f'^* g^*` and an isomorphism `g'^* 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X'}(d)[2d]` of the Tate
twists, independent of `K`. The proof combines the base change of the purity map
(`PadicIntegersRingObj.map_upperShriekUnitTensorMap_comp_upperShriekBaseChange`, with the
compatibility of the projection formula with base change
`PadicIntegersRingObj.pfBaseChange_boundedConstructibleExceptionalProjection`) with smooth base
change for `Rf^!` at the unit
(`PadicIntegersRingObj.isIso_upperShriekBaseChange_of_smoothOfRelativeDimension`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (G : C ⥤ D) [G.OplaxMonoidal]

/-- Base change of a twisted map: let `γ = (A ◁ o) ≫ θ` and `γ' = (A' ◁ o') ≫ θ'`. If
`G(θ) ≫ β = δ ≫ (c ▷ _) ≫ (_ ◁ b) ≫ θ'` and `τ ≫ o' = G(o) ≫ b`, then
`G(γ) ≫ β = δ ≫ (c ▷ _) ≫ (_ ◁ τ) ≫ γ'`. -/
private lemma map_whiskerLeft_comp_comp_eq {A T W S : C} {A' T' W' S' : D} (o : T ⟶ W)
    (θ : A ⊗ W ⟶ S) (β : G.obj S ⟶ S') (c : G.obj A ⟶ A') (b : G.obj W ⟶ W') (θ' : A' ⊗ W' ⟶ S')
    (o' : T' ⟶ W') (τ : G.obj T ⟶ T') {γ : A ⊗ T ⟶ S} {γ' : A' ⊗ T' ⟶ S'}
    (hγ : γ = A ◁ o ≫ θ) (hγ' : γ' = A' ◁ o' ≫ θ')
    (h : G.map θ ≫ β = δ G A W ≫ (c ▷ G.obj W) ≫ (A' ◁ b) ≫ θ') (hτ : τ ≫ o' = G.map o ≫ b) :
    G.map γ ≫ β = δ G A T ≫ (c ▷ G.obj T) ≫ (A' ◁ τ) ≫ γ' := by
  subst hγ hγ'
  rw [G.map_comp, Category.assoc, h, ← reassoc_of% (δ_natural_right G A o),
    ← whiskerLeft_comp_assoc, hτ, whiskerLeft_comp_assoc, whisker_exchange_assoc]

end

open Scheme

attribute [local instance] boundedConstructibleBraiding

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

variable {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]

section Orientation

variable (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]

/-- The **orientation** `o_f : 𝒪_{E,X}(d)[2d] ⟶ Rf^! 𝒪_{E,Y}` of a morphism `f` smooth of pure
relative dimension `d`: the unique lift of the canonical finite orientations
(`IsIntegralSmoothOrientation`, see `exists_isIntegralSmoothOrientation`). -/
noncomputable def smoothOrientation :
    boundedConstructibleTateTwist ℓ E X d (2 * d) ⟶
      (boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _) :=
  (exists_isIntegralSmoothOrientation ℓ E f d).choose

/-- The orientation lifts the canonical finite orientations. -/
theorem smoothOrientation_spec : IsIntegralSmoothOrientation ℓ E f d (smoothOrientation ℓ E f d) :=
  (exists_isIntegralSmoothOrientation ℓ E f d).choose_spec

/-- The orientation is the unique lift of the canonical finite orientations. -/
theorem eq_smoothOrientation_of_isIntegralSmoothOrientation
    {φ : boundedConstructibleTateTwist ℓ E X d (2 * d) ⟶
      (boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _)}
    (hφ : IsIntegralSmoothOrientation ℓ E f d φ) : φ = smoothOrientation ℓ E f d :=
  eq_of_isIntegralSmoothOrientation ℓ E f d hφ (smoothOrientation_spec ℓ E f d)

/-- The orientation is an isomorphism. -/
instance isIso_smoothOrientation : IsIso (smoothOrientation ℓ E f d) :=
  isIso_of_isIntegralSmoothOrientation ℓ E f d _ (smoothOrientation_spec ℓ E f d)

/-- The orientation lifts the canonical finite orientations as soon as some morphism does. -/
theorem isIntegralSmoothOrientation_smoothOrientation_of_exists
    (_ : ∃ φ, IsIntegralSmoothOrientation ℓ E f d φ) :
    IsIntegralSmoothOrientation ℓ E f d (smoothOrientation ℓ E f d) :=
  smoothOrientation_spec ℓ E f d

/-- If the canonical finite orientations are compatible with the reduction transitions, the
orientation is the lift of the canonical finite orientations. -/
theorem isIntegralSmoothOrientation_smoothOrientation
    (_ : CanonicalIntegralOrientationCompatible ℓ E f d) :
    IsIntegralSmoothOrientation ℓ E f d (smoothOrientation ℓ E f d) :=
  smoothOrientation_spec ℓ E f d

end Orientation

section Purity

variable (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]

/-- **Smooth purity with coefficients in `𝒪_E`**: the isomorphism
`γ_{f,𝒪_E}(K) : f^* K (d)[2d] ≅ f^! K`, natural in `K ∈ Dᵇc(Y)⟦𝒪̲_E⟧`, composite of
`f^* K ⊗ o_f` (`smoothOrientation`) and the purity map `f^* K ⊗ Rf^! 𝒪_{E,Y} ⟶ Rf^! K`. -/
noncomputable def smoothPurityIso :
    twistedUpperStar ℓ E f d ≅ boundedConstructibleUpperShriek ℓ E.val f :=
  haveI : ∀ K, IsIso ((upperShriekUnitTensorMapNatTrans ℓ E.val f).app K) :=
    isIso_upperShriekUnitTensorMap ℓ E.val f d
  haveI := NatIso.isIso_of_isIso_app (upperShriekUnitTensorMapNatTrans ℓ E.val f)
  Functor.isoWhiskerLeft _ ((curriedTensor _).flip.mapIso (asIso (smoothOrientation ℓ E f d))) ≪≫
    asIso (upperShriekUnitTensorMapNatTrans ℓ E.val f) ≪≫ Functor.leftUnitor _

lemma smoothPurityIso_hom_app (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (smoothPurityIso ℓ E f d).hom.app K =
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).obj K ◁
          smoothOrientation ℓ E f d ≫
        upperShriekUnitTensorMap ℓ E.val f K := by
  simp [smoothPurityIso]

end Purity

section BaseChange

variable {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- **Compatibility of smooth purity with base change**, with coefficients in `𝒪_E`: for a
cartesian square with `f`, `f'` smooth of pure relative dimension `d`, there is an isomorphism
`τ : g'^* 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X'}(d)[2d]` such that for every `K`, the exceptional base change
map `β` satisfies `β ∘ g'^* γ_f(K) = γ_{f'}(g^* K)`, the sources being identified by the tensor
structure of `g'^*`, the comparison `g'^* f^* ≅ f'^* g^*` and `τ`. -/
theorem smoothPurityIso_baseChange (sq : IsPullback g' f' f g) (d : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension d f'.left] :
    ∃ τ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g').obj
        (boundedConstructibleTateTwist ℓ E X d (2 * d)) ≅
          boundedConstructibleTateTwist ℓ E X' d (2 * d),
      ∀ K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧,
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g').map
            ((smoothPurityIso ℓ E f d).hom.app K) ≫
          (upperShriekBaseChange ℓ E.val sq).app K =
        δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g')
            ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).obj K)
            (boundedConstructibleTateTwist ℓ E X d (2 * d)) ≫
          ((boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E.val) ℓ
            sq.toCommSq).inv.app K ▷ _) ≫
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f').obj
              ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj K) ◁
            τ.hom) ≫
          (smoothPurityIso ℓ E f' d).hom.app
            ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj K) :=
                by
  have := isIso_upperShriekBaseChange_of_smoothOfRelativeDimension ℓ E.val sq d
    (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧))
  let b := (upperShriekBaseChange ℓ E.val sq).app
      (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)) ≫
    (boundedConstructibleUpperShriek ℓ E.val f').map
      (η (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g))
  have : IsIso b := inferInstance
  refine ⟨asIso ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g').map
    (smoothOrientation ℓ E f d) ≫ b ≫ inv (smoothOrientation ℓ E f' d)), fun K ↦ ?_⟩
  have h₁ := map_upperShriekUnitTensorMap_comp_upperShriekBaseChange ℓ E.val sq
    (pfBaseChange_boundedConstructibleExceptionalProjection ℓ E.val sq) K
  have h₂ := smoothPurityIso_hom_app ℓ E f d K
  have h₃ := smoothPurityIso_hom_app ℓ E f' d
    ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj K)
  refine map_whiskerLeft_comp_comp_eq _ _ _ _ _ _ _ _ _ h₂ h₃ h₁ ?_
  simp only [asIso_hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rfl

end BaseChange

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
