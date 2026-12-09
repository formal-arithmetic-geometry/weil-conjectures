/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ProperBaseChangeUnbounded
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ProperGeometricFibre
import WeilConjectures.SixFunctors.ProEtale.BaseChange.UnboundedComparisonBaseChange
import WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedDirectImageComparison
import WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedDirectImageComparisonFiniteCD
import WeilConjectures.AlgebraicGeometry.Finite.FiniteClassicalUnboundedComparison
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.Proper
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.ProperCohomologicalDimension

/-!
# Proper base change for unbounded classical complexes along arbitrary morphisms

Let `f : X ⟶ Y` be a proper morphism of schemes of finite type over a finite or algebraically
closed field `k`, and `Λ` a finite `ℓ`-primary ring. For every morphism `g : Y' ⟶ Y`, not
necessarily of finite type over `k`, and every unbounded complex `K ∈ D(X_proét, Λ)` with
classical cohomology sheaves, the base change map `g^* Rf_* K ⟶ Rf'_* g'^* K` is an isomorphism.
In particular, the derived geometric stalks of `Rf_* K` are the pro-étale cohomology of the
geometric fibres.

## Implementation details

This is
`AlgebraicGeometry.ProEtale.isIso_derivedBaseChangeMap_app_of_isProper_of_isClassicalComplexFor`
without the finiteness hypotheses on `Y'` and `g`. Those were only used for the unbounded
comparison of direct images along `f'`. Here that comparison comes from the finite cohomological
dimension of `f'`
(`AlgebraicGeometry.Etale.hasFiniteCohomologicalDimensionMorphism_of_isPullback_of_isProper`),
through
`ProEtale.isIso_unboundedDirectImageComparisonMap_of_hasFiniteCohomologicalDimensionMorphism`.
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

/-- **Proper base change for unbounded classical complexes**: let `k` be a finite or algebraically
closed field, `ℓ` a prime invertible in `k` and `Λ` a finite `ℓ`-primary ring. For a cartesian
square of schemes
```
X' --g'--> X
|f'        |f
Y' --g---> Y
```
with `f` a proper morphism of schemes of finite type over `k` and `g` arbitrary, and every complex
`K ∈ D(X_proét, Λ)` with classical cohomology sheaves, the base change map
`Lg^* Rf_* K ⟶ Rf'_* Lg'^* K` is an isomorphism. -/
theorem isIso_derivedBaseChangeMap_app_of_isProper_of_isClassicalComplexFor'
    (k : Type u) [Field k] (hbase : Finite k ∨ IsAlgClosed k)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (algebraMap ℤ k (ℓ : ℤ)))
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] (hΛ : ∃ r : ℕ, (ℓ : Λ) ^ r = 0)
    {X' X Y' Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    [f.IsOver (Spec (.of k))] [IsProper f]
    (sq : IsPullback g' f' f g)
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ)))
    (hK : IsClassicalComplexFor X Λ K) :
    IsIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sq.toCommSq).app K) := by
  obtain ⟨r, hr⟩ := hΛ
  have hcl := (comparisonUpperStar_isClassicalComplexFor k hbase ℓ hℓ Λ
    ⟨r + 1, by omega, by rw [pow_succ, hr, zero_mul]⟩ X).2 K hK
  let adj := (comparisonAdjunction (ModuleCat.{u + 1} Λ) X).mapDerivedCategoryRightDerivedAdjunction
  let e : (comparisonUpperStar (ModuleCat.{u + 1} Λ) X).mapDerivedCategory.obj
      ((comparisonLowerStar (ModuleCat.{u + 1} Λ) X).rightDerivedFunctor.obj K) ≅ K :=
    asIso (adj.counit.app K)
  rw [← NatTrans.isIso_app_iff_of_iso _ e]
  have : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
  have := Etale.isIso_derivedBaseChangeMap_of_isProper_of_isAddTorsion_ring Λ
    isAddTorsion_of_finite sq
  exact isIso_derivedBaseChangeMap_app_comparisonUpperStar Λ sq _ inferInstance
    (isIso_unboundedDirectImageComparisonMap k hbase ℓ hℓ Λ ⟨r, hr⟩ f _)
    (isIso_unboundedDirectImageComparisonMap_of_hasFiniteCohomologicalDimensionMorphism Λ f'
      (Etale.hasFiniteCohomologicalDimensionMorphism_of_isPullback_of_isProper Λ
        isAddTorsion_of_finite (X ↘ Spec (.of k)) sq) _)

/-- **Geometric stalks of proper direct images of unbounded classical complexes**: let `k` be a
finite or algebraically closed field, `ℓ` a prime invertible in `k`, `Λ` a finite `ℓ`-primary
ring and `f : X ⟶ S` a proper morphism of schemes of finite type over `k`. For a geometric point
`x̄ : Spec Ω ⟶ S` with `Ω` separably closed and every complex `K ∈ D(X_proét, Λ)` with classical
cohomology sheaves, the derived geometric stalk of `Rf_* K` at `x̄` is the pro-étale cohomology
of the geometric fibre `X_x̄ = X ×_S Spec Ω`: `RΓ(Spec Ω, Lx̄^* Rf_* K) ≅ RΓ(X_x̄, Lx̄'^* K)`. -/
noncomputable def derivedGeometricStalkRightDerivedLowerStarIsoOfIsProperOfIsClassicalComplexFor
    (k : Type u) [Field k] (hbase : Finite k ∨ IsAlgClosed k)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (algebraMap ℤ k (ℓ : ℤ)))
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] (hΛ : ∃ r : ℕ, (ℓ : Λ) ^ r = 0)
    {X S : Scheme.{u}} [X.Over (Spec (.of k))] [S.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (f : X ⟶ S) [f.IsOver (Spec (.of k))] [IsProper f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ)))
    (hK : IsClassicalComplexFor X Λ K) :
    (derivedGeometricStalk (ModuleCat.{u + 1} Λ) x).obj
        (R(ProEtale.lowerStar (ModuleCat.{u + 1} Λ) f).obj K) ≅
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (pullback f x)).obj
        (L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) (pullback.fst f x)).obj K) :=
  haveI := isIso_derivedBaseChangeMap_app_of_isProper_of_isClassicalComplexFor' k hbase ℓ hℓ Λ hΛ
    (IsPullback.of_hasPullback f x) K hK
  (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).mapIso
      (asIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
        (IsPullback.of_hasPullback f x).toCommSq).app K)) ≪≫
    (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{u + 1} Λ)
      (pullback.snd f x)).app _

end AlgebraicGeometry.ProEtale
