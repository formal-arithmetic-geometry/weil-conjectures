/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.Proper
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.CohomologicalDimension
public import WeilConjectures.AlgebraicGeometry.FieldBaseChangeDimension

/-!
# Cohomological dimension of proper base changes

For a coefficient ring `Λ` which is torsion as an additive group, a proper morphism all of whose
geometric fibres have dimension at most `n` has étale cohomological dimension at most `2n`. In
particular, the base change `X ×_Y Y' ⟶ Y'` of a proper morphism `X ⟶ Y`, with `X` of finite type
over a field, along an arbitrary morphism `Y' ⟶ Y` has finite cohomological dimension: its
geometric fibres are geometric fibres of `X ⟶ Y`, of dimension at most `dim X`.

## Implementation details

By proper base change
(`AlgebraicGeometry.Etale.isIso_baseChange_of_isProper_of_isAddTorsion_ring`)
the pullback of `R^q p_* G` to a geometric point is `R^q` of the geometric fibre, which vanishes
for `q > 2n` (`AlgebraicGeometry.Etale.isZero_higherDirectImage_of_two_mul_lt`), and geometric
points detect zero sheaves
(`AlgebraicGeometry.Etale.isZero_of_forall_isZero_upperStar_algClosurePoint`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- Let `Λ` be a coefficient ring which is torsion as an additive group and `p : S ⟶ T` a proper
morphism all of whose geometric fibres `S ×_T Spec Ω` have dimension at most `n`. Then
`R^q p_* G = 0` for every étale sheaf `G` of `Λ`-modules on `S` and every `q > 2n`. -/
theorem Etale.hasFiniteCohomologicalDimensionMorphism_of_isProper_of_topologicalKrullDim_le
    (hΛ : IsAddTorsion Λ) {S T : Scheme.{u}} (p : S ⟶ T) [IsProper p] (n : ℕ)
    (hn : ∀ t : T,
      topologicalKrullDim (pullback p (T.algClosurePoint t) : Scheme.{u}) ≤ (n : WithBot ℕ∞)) :
    Etale.HasFiniteCohomologicalDimensionMorphism Λ p := by
  refine ⟨2 * n, fun G q hq ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = m := ⟨q.toNat, by omega⟩
  refine IsZero.of_iso ?_ (homologyRightDerivedLowerStarSingleIsoHigherDirectImage Λ p G m)
  refine Etale.isZero_of_forall_isZero_upperStar_algClosurePoint Λ _ fun t ↦ ?_
  let x := T.algClosurePoint t
  let sq := IsPullback.of_hasPullback p x
  have := Etale.isIso_baseChange_of_isProper_of_isAddTorsion_ring Λ hΛ sq
  rw [Etale.baseChange_eq_derivedBaseChangeMapPlus] at this
  have : IsProper (pullback.snd p x) := MorphismProperty.pullback_snd _ _ inferInstance
  have hvan := Etale.isZero_higherDirectImage_of_two_mul_lt hΛ (pullback.snd p x)
    (pullback.snd p x) (𝟙 _) (Category.comp_id _) n (hn t)
    ((Etale.upperStar (ModuleCat.{u + 1} Λ) (pullback.fst p x)).obj G) m (by omega)
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj G
  exact IsZero.of_iso hvan
    (((Etale.upperStar (ModuleCat.{u + 1} Λ) x).mapDerivedCategoryPlusHomologyFunctorIso m).app
        ((Etale.lowerStar (ModuleCat.{u + 1} Λ) p).rightDerivedFunctorPlus.obj K) ≪≫
      (DerivedCategory.Plus.homologyFunctor _ m).mapIso
        (asIso ((Etale.derivedBaseChangeMapPlus (ModuleCat.{u + 1} Λ) sq.toCommSq).app K)) ≪≫
      (DerivedCategory.Plus.homologyFunctor _ m).mapIso
        ((Etale.lowerStar (ModuleCat.{u + 1} Λ) (pullback.snd p x)).rightDerivedFunctorPlus.mapIso
          (((Etale.upperStar (ModuleCat.{u + 1} Λ)
            (pullback.fst p x)).mapDerivedCategoryPlusSingleFunctor 0).app G)))

/-- Let `Λ` be a coefficient ring which is torsion as an additive group. For a cartesian square
```
X' --g'--> X
|f'        |f
Y' --g---> Y
```
with `f` proper and `X` of finite type over a field `K`, the base change `f'` has finite
cohomological dimension. No hypothesis is imposed on `g`. -/
theorem Etale.hasFiniteCohomologicalDimensionMorphism_of_isPullback_of_isProper
    (hΛ : IsAddTorsion Λ) {K : Type u} [Field K] {X Y X' Y' : Scheme.{u}}
    (aX : X ⟶ Spec (.of K)) [LocallyOfFiniteType aX] [QuasiCompact aX]
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} [IsProper f]
    (sq : IsPullback g' f' f g) :
    Etale.HasFiniteCohomologicalDimensionMorphism Λ f' := by
  have : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_le_of_locallyOfFiniteType aX
  refine Etale.hasFiniteCohomologicalDimensionMorphism_of_isProper_of_topologicalKrullDim_le Λ hΛ
    f' n fun y ↦ ?_
  let x := Y'.algClosurePoint y
  have hsq := (IsPullback.of_hasPullback f' x).paste_horiz sq
  calc topologicalKrullDim (pullback f' x : Scheme.{u})
      _ = topologicalKrullDim (pullback f (x ≫ g) : Scheme.{u}) :=
        IsHomeomorph.topologicalKrullDim_eq _ hsq.isoPullback.hom.homeomorph.isHomeomorph
      _ ≤ topologicalKrullDim X := topologicalKrullDim_pullback_le f (x ≫ g)
      _ ≤ n := hn

end AlgebraicGeometry
