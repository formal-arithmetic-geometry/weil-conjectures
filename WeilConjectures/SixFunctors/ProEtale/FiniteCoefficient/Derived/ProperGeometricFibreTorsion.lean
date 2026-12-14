/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Classical.ClassicalDerivedEquivalence
public import WeilConjectures.AlgebraicGeometry.ComparisonReflectsTorsion
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.Proper
public import WeilConjectures.SixFunctors.Etale.Derived.DirectImageVanishingTorsion
public import WeilConjectures.SixFunctors.ProEtale.BaseChange.TorsionSmoothBaseChange
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ProperGeometricFibre

/-!
# Pro-étale proper base change and geometric fibres with torsion coefficients

Let `Λ` be a commutative ring and `K ∈ D⁺_class(X_proét, Λ)` a bounded below complex of pro-étale
sheaves of `Λ`-modules whose cohomology sheaves are classical and torsion as abelian sheaves.
Such a `K` is `ν_X^* L` for `L ∈ D⁺(X_ét, Λ)`
(`AlgebraicGeometry.ProEtale.classicalDerivedEquivalence`), the cohomology sheaves of `L` are
torsion since `ν^*` is exact and reflects local torsion
(`AlgebraicGeometry.ProEtale.comparisonUpperStar_reflects_local_torsion`), and étale proper base
change applies to `L`. Hence, for a proper morphism `f`, the pro-étale base change map
`Lg^* Rf_* K ⟶ Rf'_* Lg'^* K` is an isomorphism, and the derived geometric stalk of `Rf_* K` at
a geometric point `ȳ` is the pro-étale cohomology of the geometric fibre.

## Main statements

- `AlgebraicGeometry.ProEtale.plusEtaleOrigin_of_isClassicalComplexFor`: a bounded below complex
  with classical cohomology sheaves is of étale origin.
- `AlgebraicGeometry.ProEtale.isIso_derivedBaseChangeMap_app_of_isProper_of_isTorsion`: pro-étale
  proper base change for `K ∈ D⁺_class(X_proét, Λ)` with torsion cohomology.
- `AlgebraicGeometry.ProEtale.derivedGeometricStalkRightDerivedLowerStarIsoOfIsProperOfIsTorsion`:
  `(Rf_* K)_ȳ ≅ RΓ(X_ȳ, K|_{X_ȳ})`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

variable {Λ} in
/-- A bounded below complex of pro-étale sheaves of `Λ`-modules whose cohomology sheaves are
classical is `ν^* L` for a bounded below étale complex `L`, namely `L = Rν_* K`. -/
theorem plusEtaleOrigin_of_isClassicalComplexFor {X : Scheme.{u}}
    (K : _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ)))
    (n : ℤ) [K.IsGE n] (hK : IsClassicalComplexFor X Λ K) :
    DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} Λ) X K := by
  let : TopologicalSpace Λ := ⊥
  have : DiscreteTopology Λ := ⟨rfl⟩
  let Kp : _root_.DerivedCategory.Plus (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ)) :=
    ⟨K, n, inferInstance⟩
  let b := (comparisonAdjunction (ModuleCat.{u + 1} Λ) X).derivedPlus
  have : IsIso (b.counit.app Kp) := (classicalDerivedEquivalence X Λ).2.1 Kp hK
  exact ⟨_, ((comparisonLowerStar (ModuleCat.{u + 1} Λ) X).rightDerivedFunctorPlus.obj Kp).property,
    ⟨_root_.DerivedCategory.Plus.ι.mapIso (asIso (b.counit.app Kp))⟩⟩

/-- **Pro-étale proper base change** for a commutative ring `Λ`: for a cartesian square with `f`
proper and `K ∈ D⁺_class(X_proét, Λ)` (bounded below, with classical cohomology sheaves) whose
cohomology sheaves are torsion as abelian sheaves, the base change map
`Lg^* Rf_* K ⟶ Rf'_* Lg'^* K` is an isomorphism. -/
theorem isIso_derivedBaseChangeMap_app_of_isProper_of_isTorsion
    {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    [IsProper f] (sq : IsPullback g' f' f g)
    (K : _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ)))
    (n : ℤ) [K.IsGE n] (hK : IsClassicalComplexFor X Λ K)
    (hKt : ∀ q : ℤ, ((sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
        ((_root_.DerivedCategory.homologyFunctor _ q).obj K)).IsTorsion) :
    IsIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ) sq.toCommSq).app K) := by
  obtain ⟨K', hK', ⟨eK⟩⟩ := plusEtaleOrigin_of_isClassicalComplexFor K n hK
  let L : _root_.DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :=
    ⟨K', hK'⟩
  have hL : Etale.DerivedCategory.Plus.moduleTorsionHomology Λ X L := fun q ↦ by
    apply comparisonUpperStar_reflects_local_torsion
    refine Sheaf.IsTorsion.of_iso ((sheafCompose _ (forget₂ _ _)).mapIso
      ((_root_.DerivedCategory.homologyFunctor _ q).mapIso eK.symm ≪≫
        (((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).mapDerivedCategoryHomologyFunctorIso
          q).app K').symm)) (hKt q)
  have := Etale.isIso_baseChange_of_isProper_of_torsionHomology Λ sq L hL
  refine isIso_derivedBaseChangeMap_app_of_isIso_baseChange_app Λ sq L ?_ K eK
  rwa [Etale.baseChange_eq_derivedBaseChangeMapPlus]

/-- **Cohomology of geometric fibres**: let `f : X ⟶ S` be proper, `ȳ : Spec Ω ⟶ S` a geometric
point (`Ω` separably closed) with geometric fibre `X_ȳ = X ×_S Spec Ω`, and let
`K ∈ D⁺_class(X_proét, Λ)` (bounded below, with classical cohomology sheaves) have torsion
cohomology sheaves. Then the derived geometric stalk of `Rf_* K` at `ȳ` is the pro-étale
cohomology of the fibre: `(Rf_* K)_ȳ = RΓ(Spec Ω, Lȳ^* Rf_* K) ≅ RΓ(X_ȳ, K|_{X_ȳ})`. -/
noncomputable def derivedGeometricStalkRightDerivedLowerStarIsoOfIsProperOfIsTorsion
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ S)
    (K : _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} Λ)))
    (n : ℤ) [K.IsGE n] (hK : IsClassicalComplexFor X Λ K)
    (hKt : ∀ q : ℤ, ((sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
        ((_root_.DerivedCategory.homologyFunctor _ q).obj K)).IsTorsion) :
    (derivedGeometricStalk (ModuleCat.{u + 1} Λ) y).obj
        (R(ProEtale.lowerStar (ModuleCat.{u + 1} Λ) f).obj K) ≅
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (pullback f y)).obj
        (L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) (pullback.fst f y)).obj K) :=
  haveI := isIso_derivedBaseChangeMap_app_of_isProper_of_isTorsion Λ
    (IsPullback.of_hasPullback f y) K n hK hKt
  (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).mapIso
      (asIso ((ProEtale.derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
        (IsPullback.of_hasPullback f y).toCommSq).app K)) ≪≫
    (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{u + 1} Λ)
      (pullback.snd f y)).app _

end AlgebraicGeometry.ProEtale
