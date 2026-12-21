/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.IntegralConstantModelRealization
public import WeilConjectures.AlgebraicGeometry.Integral.IntegralCoefficientExtComparison
public import WeilConjectures.AlgebraicGeometry.Integral.IntegralStratifiedPerfectCharacterization
public import WeilConjectures.AlgebraicGeometry.Adic.AdicConstructibilityPredicateComparison
public import WeilConjectures.AlgebraicGeometry.IntegralConstantModelConstructibility
public import WeilConjectures.AlgebraicGeometry.IntegralCompletedConstantModelTransport
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import all WeilConjectures.AlgebraicGeometry.IntegralConstantModelHeartClosure

/-!
# The condensed and the completed models of integral `ℓ`-adic sheaves

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` with ring of integers `𝒪_E`, and let `X` be a
scheme. There are two models of the category of sheaves of `𝒪_E`-modules on `X_proét`:

* the *condensed model*: module objects in abelian sheaves over the pullback
  `condensedRingObj (padicIntegersRingObj ℓ E) X = p_X^* 𝒪̲_E` of the condensed ring of
  continuous maps to `𝒪_E`. Its bounded constructible derived category `Dᵇc(X, 𝒪_E)` carries the
  condensed six operations (`boundedConstructibleLowerShriek`,
  `rightDerivedLowerShriekLocalizing`);
* the *completed model*: sheaves of modules over the completed ring `lim_n 𝒪_E/ϖ^{n+1}`
  (`WeilConjectures.scalarReductionSource`). The tower constructions
  (`sfIntegralConstructibleCategory`, `sfCompactSupportFiniteIntegralFunctor`) live on its
  derived category. The field is `ULift E` there, as the completed model needs a field in the
  universe of `X`.

This file identifies the two models. The condensed ring `𝒪̲_E` is the ring of continuous maps into
the integers of `ULift E` (`padicIntegersRingObjMonIso`). The change of coefficients along this
isomorphism, followed by the section-action functor, is an equivalence of module categories
(`condensedIntegralModuleEquivalence`) and hence of derived categories
(`condensedIntegralDerivedEquivalence`). On a noetherian scheme of finite dimension on which `ℓ` is
invertible, this derived equivalence matches the bounded constructible complexes of the condensed
model with the derived complete complexes with constructible reductions of the completed model
(`boundedConstructible_iff_sfIntegralConstructible`).

## Main definitions

* `AlgebraicGeometry.ProEtale.padicIntegersRingObjMonIso`: the ring objects
  `𝒪̲_E ≅ C(-, 𝒪_{ULift E})` of condensed abelian groups.
* `AlgebraicGeometry.ProEtale.condensedIntegralModuleEquivalence`: the equivalence between
  condensed `𝒪_E`-modules on `X_proét` and modules over the completed coefficient ring.
* `AlgebraicGeometry.ProEtale.condensedIntegralDerivedEquivalence`: the induced equivalence of
  derived categories.

## Main statements

* `AlgebraicGeometry.ProEtale.isConstructibleModuleObject_iff_isIntegralStratifiedFinitelyPresented`
  states that a condensed `𝒪_E`-module is constructible iff its completed model has finite
  constant stratified local models.
* `AlgebraicGeometry.ProEtale.boundedConstructible_iff_sfIntegralConstructible`: the derived
  equivalence identifies `Dᵇc(X, 𝒪_E)` with `sfIntegralConstructible`.

## Implementation details

The isomorphism `padicIntegersRingObjMonIso` is the image under `forget₂ RingCat Ab` of
`integerRingSheafIso`, composed with `IntegralConstantModel.pointComparison`. The equivalence
`condensedIntegralModuleEquivalence` is restriction of scalars along `p_X^*` of
`padicIntegersRingObjMonIso`, then along `p_X^*` of `pointComparison`, followed by the
section-action equivalence `integralSectionFunctor` onto modules over the completed ring
`lim_n 𝒪_E/ϖ^{n+1}`.

## References

* [Bhatt--Scholze, *The pro-étale topology for schemes*, Proposition 6.8.11]
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
  [FiniteDimensional ℚ_[ℓ] (ULift.{u} E.val)]

/-- The isomorphism of ring objects of condensed abelian groups between `𝒪̲_E` and the ring of
continuous maps into the integers of `ULift E`. -/
def padicIntegersRingObjMonIso :
    Mon.mk (Profinite.padicIntegersRingObj.{u} ℓ E.val) ≅
      sfbCondensedIntegers ℓ (ULift.{u} E.val) :=
  have : IsMonHom ((sheafCompose (coherentTopology Profinite.{u})
      (forget₂ RingCat.{u + 1} Ab.{u + 1})).mapIso (integerRingSheafIso.{u} ℓ E)).hom :=
    Sheaf.isMonHom_sheafCompose_map _ (integerRingSheafIso.{u} ℓ E).hom
  Mon.mkIso' ((sheafCompose (coherentTopology Profinite.{u})
    (forget₂ RingCat.{u + 1} Ab.{u + 1})).mapIso (integerRingSheafIso.{u} ℓ E)) ≪≫
    IntegralConstantModel.pointComparison ℓ (ULift.{u} E.val)

instance isIso_padicIntegersRingObjMonIso_inv_hom :
    IsIso (padicIntegersRingObjMonIso.{u} ℓ E).inv.hom :=
  inferInstanceAs (IsIso ((Mon.forget _).map (padicIntegersRingObjMonIso.{u} ℓ E).inv))

variable (X : Scheme.{u})

/-- The equivalence between condensed `𝒪_E`-modules on `X_proét` and modules over the completed
ring `lim_n 𝒪_E/ϖ^{n+1}`. -/
def condensedIntegralModuleEquivalence :
    Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.val) X) ≌
      WeilConjectures.scalarReductionSource.{u, u} ℓ (ULift.{u} E.val) X :=
  (Mod.comapEquivalenceOfIsIso
      (coefficientMap (padicIntegersRingObjMonIso.{u} ℓ E).inv.hom X)).trans
    ((Mod.comapEquivalenceOfIsIso (coefficientMap
        (IntegralConstantModel.pointComparison ℓ (ULift.{u} E.val)).hom.hom X)).trans
      (integralSectionFunctor ℓ (ULift.{u} E.val) X).asEquivalence)

instance condensedIntegralModuleEquivalence_functor_additive :
    (condensedIntegralModuleEquivalence ℓ E X).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

instance condensedIntegralModuleEquivalence_inverse_additive :
    (condensedIntegralModuleEquivalence ℓ E X).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The condensed and the completed models of the derived category `D(X_proét, 𝒪_E)` agree:
the termwise extension of `condensedIntegralModuleEquivalence`. -/
def condensedIntegralDerivedEquivalence :
    DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.val) X)) ≌
      DerivedCategory (WeilConjectures.scalarReductionSource.{u, u} ℓ (ULift.{u} E.val) X) :=
  (condensedIntegralModuleEquivalence ℓ E X).mapDerivedCategory

/-- A condensed `𝒪_E`-module on a noetherian scheme is constructible iff its completed model,
restricted to the detailed presentation `lim_n` of constant quotient rings, has finite constant
stratified local models. -/
theorem isConstructibleModuleObject_iff_isIntegralStratifiedFinitelyPresented [IsNoetherian X]
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.val) X)) :
    IsConstructibleModuleObject
        (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.val) X) M ↔
      Scheme.IsIntegralStratifiedFinitelyPresented X (Scheme.pbcIntegralDatum ℓ (ULift.{u} E.val))
        ((SheafOfModules.restrictScalars.{u + 1}
          (Scheme.integralDetailedCoefficientComparison X ℓ (ULift.{u} E.val)).hom).obj
            ((condensedIntegralModuleEquivalence ℓ E X).functor.obj M)) := by
  rw [(adicConstructibilityPredicateComparison ℓ X _
      (CondensedRing.IsEllAdicCoefficient.integral E.val)).1 M,
    ← constantModel_comap_iff (padicIntegersRingObjMonIso.{u} ℓ E).inv.hom X M,
    IntegralConstantModel.constructible_iff ℓ (ULift.{u} E.val) X]
  exact (Scheme.completedConstantModelTransport X _ _).symm

/-- On a noetherian scheme of finite dimension on which `ℓ` is invertible, the equivalence
`condensedIntegralDerivedEquivalence` between the condensed and the completed models of
`D(X_proét, 𝒪_E)` identifies the bounded constructible complexes `Dᵇc(X, 𝒪_E)` of the condensed
model with the derived complete complexes with constructible reductions in a common interval
(`WeilConjectures.sfIntegralConstructible`) of the completed model. -/
theorem boundedConstructible_iff_sfIntegralConstructible [IsNoetherian X]
    (hdim : ∃ n : ℕ, topologicalKrullDim X ≤ n) (hℓ : IsUnit (ℓ : Γ(X, ⊤)))
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.val) X))) :
    boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E.val) X) K ↔
      WeilConjectures.sfIntegralConstructible ℓ (ULift.{u} E.val) X
        ((condensedIntegralDerivedEquivalence ℓ E X).functor.obj K) := by
  let F := (condensedIntegralModuleEquivalence ℓ E X).functor
  let := (Scheme.integralDetailedCoefficientRestriction_exact X ℓ (ULift.{u} E.val)).1
  let := (Scheme.integralDetailedCoefficientRestriction_exact X ℓ (ULift.{u} E.val)).2
  let R := SheafOfModules.restrictScalars.{u + 1}
    (Scheme.integralDetailedCoefficientComparison X ℓ (ULift.{u} E.val)).hom
  let hH (q : ℤ) : (DerivedCategory.homologyFunctor _ q).obj
      (R.mapDerivedCategory.obj (F.mapDerivedCategory.obj K)) ≅
        R.obj (F.obj ((DerivedCategory.homologyFunctor _ q).obj K)) :=
    ((R.mapDerivedCategoryHomologyFunctorIso q).app _).symm ≪≫
      R.mapIso ((F.mapDerivedCategoryHomologyFunctorIso q).app K).symm
  rw [Scheme.integralStratifiedPerfectDetailed X ℓ _ hdim hℓ,
    (Scheme.integralStratifiedPerfectCharacterization X ℓ _ hdim hℓ _).1,
    (Scheme.integralStratifiedPerfectCharacterization X ℓ _ hdim hℓ _).2]
  constructor
  · rintro ⟨hK, hc⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      R.bounded_mapDerivedCategory_obj (F.bounded_mapDerivedCategory_obj hK)
    refine ⟨⟨min a b, b, min_le_right _ _, ?_, hb⟩, fun q ↦ ?_⟩
    · have : DerivedCategory.TStructure.t.IsGE ((Scheme.integralDetailedTransport X ℓ
          (ULift.{u} E.val)).obj ((condensedIntegralDerivedEquivalence ℓ E X).functor.obj K)) a :=
        ha
      exact DerivedCategory.TStructure.t.isGE_of_ge _ (min a b) a (min_le_left _ _)
    · exact Scheme.isIntegralStratifiedFinitelyPresented_of_iso X _ (hH q).symm
        ((isConstructibleModuleObject_iff_isIntegralStratifiedFinitelyPresented ℓ E X _).1
          (hc q))
  · rintro ⟨⟨a, b, -, ha, hb⟩, hc⟩
    refine ⟨F.bounded_of_bounded_mapDerivedCategory_obj
      (R.bounded_of_bounded_mapDerivedCategory_obj ⟨⟨a, ha⟩, ⟨b, hb⟩⟩), fun q ↦ ?_⟩
    exact (isConstructibleModuleObject_iff_isIntegralStratifiedFinitelyPresented ℓ E X _).2
      (Scheme.isIntegralStratifiedFinitelyPresented_of_iso X _ (hH q) (hc q))

end AlgebraicGeometry.ProEtale
