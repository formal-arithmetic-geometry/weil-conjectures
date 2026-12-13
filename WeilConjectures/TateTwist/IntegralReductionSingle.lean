/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TateTwist.IntegralReduction

/-!
# The reduction of the integral Tate twists, read on the pro-étale site

The reduction `red_Y(𝒪_{E,Y}(d)) ≅ Λ_Y(d)` of the integral Tate twist
(`ProEtale.CondensedRing.etaleReductionIntegralTateTwistIso`) is `Rν_*` of an isomorphism of
pro-étale complexes `Φ(red 𝒪_{E,Y}(d)) ≅ ν^*(Λ_Y(1)^{⊗ d})[0]`
(`ProEtale.CondensedRing.finiteCoefficientDerivedEquivalenceIntegralTateTwistIso`), followed by
`Rν_* ν^* S ≅ S` and `Λ_Y(d) ≅ Λ_Y(1)^{⊗ d}[0]`
(`ProEtale.CondensedRing.etaleReductionIntegralTateTwistIso_hom_eq`).

## Implementation details

The target of `finiteCoefficientDerivedEquivalenceIntegralTateTwistIso` is written over
`ULift (𝒪_E ⧸ ℓⁿ)` with the ring structure `CommRing.toRing`, the spelling produced by the lemmas
about restriction of scalars and `Rν_* ν^*`, which take commutative rings. With one spelling of
`ν^*(Λ_X(1)^{⊗ d})` throughout, the kernel does not have to unfold `ν^*` to compare two spellings
when these lemmas are combined.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [NeZero (ℓ : k)] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The reduction modulo `ℓⁿ` of the integral Tate twist `𝒪_{E,X}(d)`, read as a pro-étale
complex, is `ν^*` of the Tate sheaf `Λ_X(1)^{⊗ d}` placed in degree zero: the first factor of
`etaleReductionIntegralTateTwistIso`. -/
noncomputable def finiteCoefficientDerivedEquivalenceIntegralTateTwistIso (d : ℕ) :
    @Iso (DerivedCategory (Sheaf (Scheme.ProEt.topology X.left)
        (@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) CommRing.toRing))) _
      ((finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.obj
        ((boundedConstructible _).ι.obj ((boundedConstructibleIntegersModPowReduction X.left ℓ E
          n).obj (integralTateTwistBoundedConstructible ℓ E X.hom d))))
      ((DerivedCategory.singleFunctor _ 0).obj
        (ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))
          CommRing.toRing].obj (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))
            X.left d))) :=
  (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.mapIso
      ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
          (integralTateTwistBoundedConstructible ℓ E X.hom d) ≪≫
        Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
          (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat) ≪≫
    ((finiteCoefficientModEquivalence X.left _).functor.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor.{u + 1} _ 0).mapIso
      (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n X.hom d)

variable [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

/-- `etaleReductionIntegralTateTwistIso` is `Rν_*` of
`finiteCoefficientDerivedEquivalenceIntegralTateTwistIso`, followed by `Rν_* ν^* S ≅ S` and
`Λ_X(d) ≅ Λ_X(1)^{⊗ d}[0]`. -/
lemma etaleReductionIntegralTateTwistIso_hom_eq (d : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (etaleReductionIntegralTateTwistIso ℓ E n X d).hom =
      (R(ν_*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))
          CommRing.toRing])).map
          (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X d).hom ≫
        (rightDerivedComparisonLowerStarSingleFunctorIso
          (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) X.left
          (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) X.left d)).hom ≫
        (Etale.tateObjectNatIsoSingleFunctor (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))
          X.left d).inv :=
  rfl

end AlgebraicGeometry.ProEtale.CondensedRing
