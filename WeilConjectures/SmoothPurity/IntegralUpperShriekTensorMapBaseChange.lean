/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ExchangeRestriction
public import WeilConjectures.CategoryTheory.Monoidal.ExceptionalTensorMapBaseChange
public import WeilConjectures.CategoryTheory.Monoidal.ProjectionBaseChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalCompIntegral
public import WeilConjectures.SmoothPurity.IntegralUpperShriekTensorMap
public import WeilConjectures.SmoothPurity.UpperShriekBaseChangeReduction

/-!

# The integral purity map under base change

For a cartesian square
```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```
of separated `k`-schemes of finite type, the pullback along `g'` of the purity map
`γ_{f,K} : Lf^* K ⊗ Rf^! 𝒪_E ⟶ Rf^! K` on bounded constructible `𝒪_E`-complexes, followed by the
exceptional base change map `Lg'^* Rf^! K ⟶ Rf'^! Lg^* K`
(`map_upperShriekUnitTensorMap_comp_upperShriekBaseChange`). This is a formal consequence of the
compatibility of the projection formula with compact-support base change, which is taken as the
hypothesis `hPF` (`CategoryTheory.ProjectionBaseChange.PFBaseChange`). This is the
`𝒪_E`-analogue of `WeilConjectures.TraceFormula.PurityBaseChange`.

Consequently, if the purity maps of `f` and `f'` are isomorphisms and the exceptional base change
map is an isomorphism at the unit, it is an isomorphism everywhere
(`ProEtale.CondensedRing.PadicIntegersRingObj.isIso_upperShriekBaseChange_of_isIso_unit`).

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

attribute [local instance] boundedConstructibleBraiding

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

variable {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The exceptional base change map is the exceptional adjoint of the inverse of compact-support
base change followed by the pulled-back counit of `Rf_! ⊣ Rf^!`. -/
lemma homEquiv_symm_upperShriekBaseChange_app (sq : IsPullback g' f' f g)
    (L : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq
    ((boundedConstructibleUpperShriekAdjunction ℓ E f').homEquiv _ _).symm
        ((upperShriekBaseChange ℓ E sq).app L) =
      inv ((boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq).app
          ((boundedConstructibleUpperShriek ℓ E f).obj L)) ≫
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).map
          ((boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app L) := by
  rw [upperShriekBaseChange, Adjunction.mateEquiv_app_eq_homEquiv]
  refine (Equiv.symm_apply_apply _ _).trans ?_
  rw [lowerShriekBaseChangeIso, asIso_inv, NatIso.isIso_inv_app]

/-- **The purity map is compatible with base change**, given the compatibility `hPF` of the
projection formula with compact-support base change: for a cartesian square, the pullback along
`g'` of the purity map `γ_{f,K}` followed by the exceptional base change map is the tensor
structure of `Lg'^*`, the pullback comparison `Lg'^* Lf^* ≅ Lf'^* Lg^*`, the exceptional base
change map at the unit (followed by `Lg^* 𝒪_E ≅ 𝒪_E`), and the purity map `γ_{f', Lg^* K}`. -/
theorem map_upperShriekUnitTensorMap_comp_upperShriekBaseChange (sq : IsPullback g' f' f g)
    (hPF : ProjectionBaseChange.PFBaseChange
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
      (boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq)
      (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
        sq.toCommSq)
      (boundedConstructibleExceptionalProjection ℓ E f)
      (boundedConstructibleExceptionalProjection ℓ E f'))
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g').map
        (upperShriekUnitTensorMap ℓ E f K) ≫ (upperShriekBaseChange ℓ E sq).app K =
      δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj K)
          ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _)) ≫
        ((boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
          sq.toCommSq).inv.app K ▷ _) ≫
        ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f').obj
            ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).obj K) ◁
          ((upperShriekBaseChange ℓ E sq).app (𝟙_ _) ≫
            (boundedConstructibleUpperShriek ℓ E f').map
              (η (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)))) ≫
        upperShriekUnitTensorMap ℓ E f'
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).obj K) :=
  haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq
  ProjectionBaseChange.map_tensorMap_comp_baseChange
    (boundedConstructibleUpperShriekAdjunction ℓ E f')
    (boundedConstructibleUpperShriekAdjunction ℓ E f)
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
    (boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq)
    (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
      sq.toCommSq)
    (boundedConstructibleExceptionalProjection ℓ E f)
    (boundedConstructibleExceptionalProjection ℓ E f') hPF
    (fun A B ↦ boundedConstructibleUpperStar_map_braiding_hom_δ ℓ E g' A B) K
    (upperShriekUnitTensorMap ℓ E f K) (Equiv.symm_apply_apply _ _)
    (upperShriekUnitTensorMap ℓ E f' _) (Equiv.symm_apply_apply _ _)
    ((upperShriekBaseChange ℓ E sq).app K) (homEquiv_symm_upperShriekBaseChange_app ℓ E sq K)
    ((upperShriekBaseChange ℓ E sq).app (𝟙_ _))
    (homEquiv_symm_upperShriekBaseChange_app ℓ E sq (𝟙_ _))

/-- **Base change of `Rf^!` from base change at the unit**: given the compatibility `hPF` of the
projection formula with base change, if the purity maps `γ_{f,K}` and `γ_{f', Lg^* K}` are
isomorphisms and the exceptional base change map is an isomorphism at the unit, then the exceptional
base change map `Lg'^* Rf^! K ⟶ Rf'^! Lg^* K` is an isomorphism. -/
theorem isIso_upperShriekBaseChange_of_isIso_unit (sq : IsPullback g' f' f g)
    (hPF : ProjectionBaseChange.PFBaseChange
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
      (boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq)
      (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
        sq.toCommSq)
      (boundedConstructibleExceptionalProjection ℓ E f)
      (boundedConstructibleExceptionalProjection ℓ E f'))
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    [IsIso (upperShriekUnitTensorMap ℓ E f K)]
    [IsIso (upperShriekUnitTensorMap ℓ E f'
      ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).obj K))]
    [IsIso ((upperShriekBaseChange ℓ E sq).app (𝟙_ _))] :
    IsIso ((upperShriekBaseChange ℓ E sq).app K) := by
  have h := map_upperShriekUnitTensorMap_comp_upperShriekBaseChange ℓ E sq hPF K
  have : IsIso ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g').map
      (upperShriekUnitTensorMap ℓ E f K) ≫ (upperShriekBaseChange ℓ E sq).app K) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g').map
      (upperShriekUnitTensorMap ℓ E f K)) _

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
