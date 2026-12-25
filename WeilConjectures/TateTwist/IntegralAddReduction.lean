/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlatTensorComp
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorShift
public import WeilConjectures.TateTwist.EtaleTateSheafPowAddSingle
public import WeilConjectures.TateTwist.IntegralReductionSingle
public import WeilConjectures.TateTwist.IntegralShiftAdd
public import WeilConjectures.Tactic.ExactModProofs

import WeilConjectures.Tactic.FirstOrderApply
import WeilConjectures.Tactic.HEqCongr

/-!
# The reduction modulo `ℓⁿ` of the additivity of the integral Tate twists

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, Λ)`, `Λ = 𝒪_E ⧸ ℓⁿ`, for the reduction modulo `ℓⁿ` read on
the small étale site, and `red(𝒪_{E,X}(d)) ≅ Λ_X(d)` for its identification on the integral Tate
twists (`ProEtale.CondensedRing.etaleReductionIntegralTateTwistIso`). Through these
identifications and the tensor isomorphism of `red`, the reduction of the additivity
`𝒪_{E,X}(d) ⊗ᴸ 𝒪_{E,X}(e) ≅ 𝒪_{E,X}(d + e)` (`ProEtale.integralTateTwistBoundedConstructibleAddIso`)
is the additivity `Λ_X(d) ⊗ᴸ Λ_X(e) ≅ Λ_X(d + e)` of the étale Tate twists
(`ProEtale.CondensedRing.etaleReduction_map_integralTateTwistBoundedConstructibleAddIso_hom`).

The proof goes one factor of `red_X = Rν_* ∘ Φ ∘ (- ⊗ᴸ Λ)` at a time: the twists are flat, so
the derived tensor products of the twists placed in degree zero are their tensor products placed
in degree zero, and the derived reduction, `Φ` and `ν^*` are monoidal on such objects; the
additivity is then the one of the underlying sheaves
(`ProEtale.finiteCoefficientModEquivalence_map_extendScalars_map_integralTateTwistNatAddIso`,
`Etale.twistObjectAddIso_hom_comp_tateObjectNatIsoSingleFunctor_hom`).

## Implementation details

The instances `ConstantScalarRestriction.fixedAbelian` and its companions provide a second
abelian (and monoidal) structure on categories of sheaves of modules; the comparisons of this file
are stated with the default ones, the others being deactivated, so that the kernel does not have
to unfold the abelian structures to compare them.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] ConstantScalarRestriction.ringAbelian ConstantScalarRestriction.fixedAbelian
  ConstantScalarRestriction.ringGrothendieck ConstantScalarRestriction.fixedGrothendieck
  ConstantScalarRestriction.fixedTensorAdditive ConstantScalarRestriction.fixedMonoidal
  ConstantScalarRestriction.fixedSymmetric ConstantScalarRestriction.fixedClosed
  ConstantScalarRestriction.ringMonoidal ConstantScalarRestriction.ringSymmetric
  ConstantScalarRestriction.ringClosed

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]


omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSeparated X.hom] in
/-- The condensed step: the reduction modulo `ℓⁿ` of `𝒪_{E,X}(d) ⊗ᴸ 𝒪_{E,X}(e) ≅ 𝒪_{E,X}(d + e)`,
through the identifications of the reductions of the twists placed in degree zero with the
extensions of scalars of the twists placed in degree zero, is the lax structure of the extension
of scalars followed by the image of the additivity of the twists, placed in degree zero. -/
lemma boundedConstructibleIntegersModPowReductionTensorIso_inv_comp_map_addIso_hom (d e : ℕ) :
    letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E n)
    (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n
        (integralTateTwistBoundedConstructible ℓ E X.hom d)
        (integralTateTwistBoundedConstructible ℓ E X.hom e)).inv ≫
      (boundedConstructible _).ι.map
        ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).map
        (integralTateTwistBoundedConstructibleAddIso ℓ E X d e).hom) ≫
      ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
        (integralTateTwistBoundedConstructible ℓ E X.hom (d + e))).hom ≫
      (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat
        (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
        (isLocallyFree_integralTateTwistNat ℓ E X.hom (d + e)).flat).hom =
    ((((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
        (integralTateTwistBoundedConstructible ℓ E X.hom d)).hom ≫
      (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat
        (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
        (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat).hom) ⊗ₘ
      (((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
        (integralTateTwistBoundedConstructible ℓ E X.hom e)).hom ≫
      (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat
        (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
        (isLocallyFree_integralTateTwistNat ℓ E X.hom e).flat).hom)) ≫
      (DerivedCategory.singleFunctorObjTensorIsoOfFlat _ _
        (Functor.PreservesFlat.flat_obj
          (isLocallyFree_integralTateTwistNat ℓ E X.hom e).flat)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map
        (Functor.LaxMonoidal.μ (Mod.extendScalars (integersModPowReduction X.left ℓ E n)) _ _ ≫
          (Mod.extendScalars (integersModPowReduction X.left ℓ E n)).map
            (integralTateTwistNatAddIso X.left ℓ E d e).hom) := by
  let := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E n)
  have h3 := Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_naturality
    (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
    (ObjectProperty.prop_tensor (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat
      (isLocallyFree_integralTateTwistNat ℓ E X.hom e).flat)
    (isLocallyFree_integralTateTwistNat ℓ E X.hom (d + e)).flat
    (integralTateTwistNatAddIso X.left ℓ E d e).hom
  have h4 := Functor.leftDerivedTensorComparison_singleFunctor
    (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
    (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat
    (isLocallyFree_integralTateTwistNat ℓ E X.hom e).flat
  have hn : (boundedConstructible _).ι.map ((boundedConstructibleIntegersModPowReduction X.left ℓ E
      n).map (integralTateTwistBoundedConstructibleAddIso ℓ E X d e).hom) ≫
      ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
        (integralTateTwistBoundedConstructible ℓ E X.hom (d + e))).hom =
      ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
        (integralTateTwistBoundedConstructible ℓ E X.hom d ⊗
          integralTateTwistBoundedConstructible ℓ E X.hom e)).hom ≫
      (L(Mod.extendScalars (integersModPowReduction X.left ℓ E n))).map
        ((boundedConstructible _).ι.map
          (integralTateTwistBoundedConstructibleAddIso ℓ E X d e).hom) :=
    (boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).hom.naturality _
  rw [reassoc_of% hn, boundedConstructibleIntegersModPowReductionTensorIso, Iso.trans_inv,
    Iso.trans_inv,
    Iso.symm_inv, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, tensorIso_hom,
    ← tensorHom_comp_tensorHom_assoc]
  refine congrArg (_ ≫ ·) ?_
  have hc : (((asIso (Mod.extendScalars
      (integersModPowReduction X.left ℓ E n)).leftDerivedTensorComparison).app
      (integralTateTwistBoundedConstructible ℓ E X.hom d).obj).app
        (integralTateTwistBoundedConstructible ℓ E X.hom e).obj).hom =
      ((Mod.extendScalars (integersModPowReduction X.left ℓ E n)).leftDerivedTensorComparison.app
        ((DerivedCategory.singleFunctor _ 0).obj (integralTateTwistNat X.left ℓ E d))).app
        ((DerivedCategory.singleFunctor _ 0).obj (integralTateTwistNat X.left ℓ E e)) := rfl
  rw [Iso.inv_comp_eq, hc, integralTateTwistBoundedConstructibleAddIso,
    Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage, Iso.trans_hom,
    Functor.map_comp, Category.assoc, Functor.mapIso_hom, h3, ← reassoc_of% h4,
    Functor.map_comp, ← Functor.map_comp_assoc, Functor.Monoidal.δ_μ,
    CategoryTheory.Functor.map_id, Category.id_comp]


omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSeparated X.hom] in
/-- `finiteCoefficientDerivedEquivalenceIntegralTateTwistIso` as a composite. -/
lemma finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_hom_eq (d : ℕ) :
    (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X d).hom =
      (finiteCoefficientModEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategory.map
          (X := (boundedConstructible _).ι.obj ((boundedConstructibleIntegersModPowReduction X.left
            ℓ E n).obj (integralTateTwistBoundedConstructible ℓ E X.hom d)))
          (((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
            (integralTateTwistBoundedConstructible ℓ E X.hom d)).hom ≫
          (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat
            (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
            (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat).hom) ≫
        ((finiteCoefficientModEquivalence X.left _).functor.mapDerivedCategorySingleFunctor
          0).hom.app _ ≫
        (DerivedCategory.singleFunctor.{u + 1} _ 0).map
          (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n X.hom d).hom :=
  rfl

omit [IsSeparated X.hom] in
/-- The step of the finite-coefficient comparison `Φ`: through the identifications
`Φ(red 𝒪_{E,X}(d)) ≅ ν^*(Λ_X(1)^{⊗ d})[0]`, the image under `Φ` of the reduction of the additivity
of the integral Tate twists is the tensor isomorphism of `Φ` followed by the lax structure of
`ν^*` and the image of the additivity of the tensor powers of the Tate sheaf, placed in degree
zero. -/
lemma finiteCoefficientDerivedEquivalence_map_integralTateTwistBoundedConstructibleAddIso_hom
    (d e : ℕ) :
    letI := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E n)
    letI := finiteCoefficientModEquivalenceFunctorMonoidal X.left (PadicAlgCl.integersModPow ℓ E n)
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategory.map
        ((boundedConstructibleIntegersModPowReductionTensorIso ℓ E n
          (integralTateTwistBoundedConstructible ℓ E X.hom d)
          (integralTateTwistBoundedConstructible ℓ E X.hom e)).inv ≫
        (boundedConstructible _).ι.map
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).map
          (integralTateTwistBoundedConstructibleAddIso ℓ E X d e).hom)) ≫
      (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X (d + e)).hom =
    (((finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategoryTensorIsoOfTensorIso
          (finiteCoefficientModEquivalenceTensorIso X.left (PadicAlgCl.integersModPow ℓ E n))).iso
            _ _).hom ≫
      ((finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X d).hom ⊗ₘ
        (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X e).hom) ≫
      (DerivedCategory.singleFunctorObjTensorIsoOfFlat _ _
        (Functor.PreservesFlat.flat_obj (Etale.flat_tateSheafPow _ X.left e))).hom ≫
      (DerivedCategory.singleFunctor _ 0).map
        (Functor.LaxMonoidal.μ
          (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]) _ _ ≫
          (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
            (Etale.tateSheafPowAddIso (integersModPowCoeff.{u} ℓ E n) X.left d e).hom) := by
  let := Mod.extendScalarsMonoidal (integersModPowReduction X.left ℓ E n)
  let := finiteCoefficientModEquivalenceFunctorMonoidal X.left (PadicAlgCl.integersModPow ℓ E n)
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have := Functor.preservesFlat_of_isEquivalence_of_tensorIso _
    (finiteCoefficientModEquivalenceTensorIso X.left (PadicAlgCl.integersModPow ℓ E n))
  have hσ : (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor.map
        (Functor.LaxMonoidal.μ (Mod.extendScalars (integersModPowReduction X.left ℓ E n)) _ _ ≫
          (Mod.extendScalars (integersModPowReduction X.left ℓ E n)).map
            (integralTateTwistNatAddIso X.left ℓ E d e).hom) ≫
        (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n X.hom
          (d + e)).hom =
      Functor.OplaxMonoidal.δ (finiteCoefficientModEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E n)).functor _ _ ≫
        ((finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n X.hom d).hom ⊗ₘ
          (finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n X.hom e).hom) ≫
        Functor.LaxMonoidal.μ (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]) _ _ ≫
          (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
            (Etale.tateSheafPowAddIso (integersModPowCoeff.{u} ℓ E n) X.left d e).hom := by
    rw [Functor.map_comp, Category.assoc,
      finiteCoefficientModEquivalence_map_extendScalars_map_integralTateTwistNatAddIso,
      ← Functor.map_comp_assoc, ← Functor.Monoidal.μIso_hom, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.μIso_hom]
    rfl
  have hτ := Functor.mapDerivedCategoryTensorIsoOfTensorIso_iso_hom _ _
    (fun A B ↦ (finiteCoefficientModEquivalenceFunctorMonoidal_δ X.left
      (PadicAlgCl.integersModPow ℓ E n) A B).symm)
  rw [finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_hom_eq,
    finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_hom_eq,
    finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_hom_eq]
  -- The objects are given explicitly, so that the statement is read with the spelling of the goal.
  have g2 := Functor.mapDerivedCategory_map_comp_singleFunctor_comp_eq' _ _ hτ
    (M := (boundedConstructible _).ι.obj ((boundedConstructibleIntegersModPowReduction X.left ℓ E
      n).obj (integralTateTwistBoundedConstructible ℓ E X.hom d)))
    (N := (boundedConstructible _).ι.obj ((boundedConstructibleIntegersModPowReduction X.left ℓ E
      n).obj (integralTateTwistBoundedConstructible ℓ E X.hom e)))
    (L := (boundedConstructible _).ι.obj ((boundedConstructibleIntegersModPowReduction X.left ℓ E
      n).obj (integralTateTwistBoundedConstructible ℓ E X.hom (d + e))))
    (Functor.PreservesFlat.flat_obj (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat)
    (Functor.PreservesFlat.flat_obj (isLocallyFree_integralTateTwistNat ℓ E X.hom e).flat)
    (Functor.PreservesFlat.flat_obj (Etale.flat_tateSheafPow _ X.left e))
    (((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
        (integralTateTwistBoundedConstructible ℓ E X.hom d)).hom ≫
      (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat
        (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
        (isLocallyFree_integralTateTwistNat ℓ E X.hom d).flat).hom)
    (((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
        (integralTateTwistBoundedConstructible ℓ E X.hom e)).hom ≫
      (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat
        (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
        (isLocallyFree_integralTateTwistNat ℓ E X.hom e).flat).hom)
    ((boundedConstructibleIntegersModPowReductionTensorIso ℓ E n
          (integralTateTwistBoundedConstructible ℓ E X.hom d)
          (integralTateTwistBoundedConstructible ℓ E X.hom e)).inv ≫
        (boundedConstructible _).ι.map
          ((boundedConstructibleIntegersModPowReduction X.left ℓ E n).map
          (integralTateTwistBoundedConstructibleAddIso ℓ E X d e).hom))
    (((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E n).app
        (integralTateTwistBoundedConstructible ℓ E X.hom (d + e))).hom ≫
      (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat
        (Mod.extendScalars (integersModPowReduction X.left ℓ E n))
        (isLocallyFree_integralTateTwistNat ℓ E X.hom (d + e)).flat).hom) _
    ((Category.assoc _ _ _).trans
      (boundedConstructibleIntegersModPowReductionTensorIso_inv_comp_map_addIso_hom ℓ E n X d e))
    _ _ _ _ hσ
  refine (?_ : _ = _).mp g2
  heq_congr


example (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReduction ℓ E n X).obj K =
      ((finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor ⋙
        R(ν_*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).obj
        ((boundedConstructible _).ι.obj ((boundedConstructibleIntegersModPowReduction X.left ℓ E
          n).obj K)) := rfl

example (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left))) :
    (ambientEtaleReading ℓ E n X).obj K =
      ((finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)).functor ⋙
        R(ν_*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).obj K := rfl

/-- **The reduction modulo `ℓⁿ` of the additivity of the integral Tate twists**: through the
identifications `red(𝒪_{E,X}(d)) ≅ Λ_X(d)` and the tensor isomorphism of `red`, the reduction of
`𝒪_{E,X}(d) ⊗ᴸ 𝒪_{E,X}(e) ≅ 𝒪_{E,X}(d + e)` is the additivity `Λ_X(d) ⊗ᴸ Λ_X(e) ≅ Λ_X(d + e)` of
the étale Tate twists. -/
theorem etaleReduction_map_integralTateTwistBoundedConstructibleAddIso_hom (d e : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (etaleReduction ℓ E n X).map (integralTateTwistBoundedConstructibleAddIso ℓ E X d e).hom ≫
      (etaleReductionIntegralTateTwistIso ℓ E n X (d + e)).hom =
    (etaleReductionTensorIso ℓ E n _ _).hom ≫
      ((etaleReductionIntegralTateTwistIso ℓ E n X d).hom ⊗ₘ
        (etaleReductionIntegralTateTwistIso ℓ E n X e).hom) ≫
      (Etale.HasTateTwist.twistObjectAddIso (Λ := integersModPowCoeff.{u} ℓ E n) X.left d e).hom ≫
      eqToHom (congrArg (Etale.tateObject _ X.left) (Nat.cast_add d e).symm) := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  rw [← Iso.inv_comp_eq]
  have hτ : (etaleReductionTensorIso ℓ E n (integralTateTwistBoundedConstructible ℓ E X.hom d)
      (integralTateTwistBoundedConstructible ℓ E X.hom e)).inv =
      ambientEtaleReadingTensorMap ℓ E n X _ _ ≫ (ambientEtaleReading ℓ E n X).map
        (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n
          (integralTateTwistBoundedConstructible ℓ E X.hom d)
          (integralTateTwistBoundedConstructible ℓ E X.hom e)).inv := rfl
  rw [hτ, etaleReductionIntegralTateTwistIso_hom_eq, etaleReductionIntegralTateTwistIso_hom_eq,
    etaleReductionIntegralTateTwistIso_hom_eq]
  have h1 : (ambientEtaleReading ℓ E n X).map
        (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n
          (integralTateTwistBoundedConstructible ℓ E X.hom d)
          (integralTateTwistBoundedConstructible ℓ E X.hom e)).inv ≫
      (etaleReduction ℓ E n X).map (integralTateTwistBoundedConstructibleAddIso ℓ E X d e).hom ≫
      R(ν_*(X.left)[ModuleCat (ULift.{u + 1, 0} (PadicAlgCl.integersModPow ℓ E n))]).map
        (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X (d + e)).hom =
      R(ν_*(X.left)[ModuleCat (ULift.{u + 1, 0} (PadicAlgCl.integersModPow ℓ E n))]).map
        ((finiteCoefficientModEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategory.map
          ((boundedConstructibleIntegersModPowReductionTensorIso ℓ E n
            (integralTateTwistBoundedConstructible ℓ E X.hom d)
            (integralTateTwistBoundedConstructible ℓ E X.hom e)).inv ≫
          (boundedConstructible _).ι.map ((boundedConstructibleIntegersModPowReduction X.left ℓ E
            n).map (integralTateTwistBoundedConstructibleAddIso ℓ E X d e).hom)) ≫
        (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X (d + e)).hom) := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
    rfl
  rw [Category.assoc, reassoc_of% h1,
    finiteCoefficientDerivedEquivalence_map_integralTateTwistBoundedConstructibleAddIso_hom]
  have hκ (m : ℕ) :
      haveI := isIso_derivedComparisonAdjunction_unit_app
        (@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) CommRing.toRing)
        X.left ((DerivedCategory.singleFunctor _ 0).obj
          (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) X.left m))
        ⟨0, inferInstance⟩
      (rightDerivedComparisonLowerStarSingleFunctorIso
        (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) X.left
          (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) X.left m)).hom =
        R(ν_*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))
          CommRing.toRing]).map
          (((ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))
            CommRing.toRing]).mapDerivedCategorySingleFunctor 0).app
              (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) X.left m)).inv ≫
          inv ((derivedComparisonAdjunction (@ModuleCat.{u + 1}
            (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) CommRing.toRing) X.left).unit.app
              ((DerivedCategory.singleFunctor _ 0).obj
                (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) X.left m))) :=
    rfl
  rw [hκ, hκ, hκ, ambientEtaleReadingTensorMap, ambientEtaleReadingAdjunction,
    ambientEtaleReadingLeftAdjointTensorIso]
  have hu (m : ℕ) := isIso_derivedComparisonAdjunction_unit_app
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) X.left
    ((DerivedCategory.singleFunctor _ 0).obj
      (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E n) X.left m)) ⟨0, inferInstance⟩
  have := hu d
  have := hu e
  have := hu (d + e)
  have hσν := Functor.mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp_map'
    (C := Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)))
    (D := Sheaf (Scheme.ProEt.topology X.left) (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)))
    (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])
    (asIso (ν^*(X.left)[ModuleCat.{u + 1}
      (integersModPowCoeff.{u} ℓ E n)]).mapDerivedCategoryTensorComparison) (fun _ _ ↦ rfl)
    (Etale.flat_tateSheafPow _ X.left d) (Etale.flat_tateSheafPow _ X.left e)
    (Functor.PreservesFlat.flat_obj (Etale.flat_tateSheafPow _ X.left e))
    (Etale.tateSheafPowAddIso (integersModPowCoeff.{u} ℓ E n) X.left d e).hom
  fo_apply Adjunction.tensorTranspose_comp_map_comp_eq_comp using
    (derivedComparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) X.left),
    (asIso (ν^*(X.left)[ModuleCat.{u + 1}
      (integersModPowCoeff.{u} ℓ E n)]).mapDerivedCategoryTensorComparison),
    (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E n)),
    ((finiteCoefficientModEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategoryTensorIsoOfTensorIso
        (finiteCoefficientModEquivalenceTensorIso X.left (PadicAlgCl.integersModPow ℓ E n))),
    (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X d),
    (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E n X e),
    ((Functor.mapDerivedCategorySingleFunctor
      (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])
      0).app _),
    ((Functor.mapDerivedCategorySingleFunctor
      (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])
      0).app _),
    ((Functor.mapDerivedCategorySingleFunctor
      (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])
      0).app (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E n) X.left (d + e))),
    ((DerivedCategory.singleFunctorObjTensorIsoOfFlat _ _
      (Etale.flat_tateSheafPow _ X.left e)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map
        (Etale.tateSheafPowAddIso (integersModPowCoeff.{u} ℓ E n) X.left d e).hom),
    ((DerivedCategory.singleFunctorObjTensorIsoOfFlat _ _
      (Functor.PreservesFlat.flat_obj (Etale.flat_tateSheafPow _ X.left e))).hom ≫
      (DerivedCategory.singleFunctor _ 0).map
        (Functor.LaxMonoidal.μ
          (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]) _ _ ≫
          (ν^*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]).map
            (Etale.tateSheafPowAddIso (integersModPowCoeff.{u} ℓ E n) X.left d e).hom)),
    hσν,
    (Etale.tateObjectNatIsoSingleFunctor (integersModPowCoeff.{u} ℓ E n) X.left d).inv,
    (Etale.tateObjectNatIsoSingleFunctor (integersModPowCoeff.{u} ℓ E n) X.left e).inv,
    (Etale.tateObjectNatIsoSingleFunctor (integersModPowCoeff.{u} ℓ E n) X.left (d + e)).inv,
    ((Etale.HasTateTwist.twistObjectAddIso (Λ := integersModPowCoeff.{u} ℓ E n) X.left d e).hom ≫
      eqToHom (congrArg (Etale.tateObject _ X.left) (Nat.cast_add d e).symm)),
    ((Category.assoc _ _ _).trans
      (Etale.singleFunctorObjTensorIsoOfFlat_hom_comp_map_tateSheafPowAddIso_hom_comp
        (integersModPowCoeff.{u} ℓ E n) X.left d e))

end AlgebraicGeometry.ProEtale.CondensedRing
