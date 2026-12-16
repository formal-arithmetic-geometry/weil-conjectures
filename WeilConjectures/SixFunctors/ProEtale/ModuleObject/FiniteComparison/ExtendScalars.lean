/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRings

/-!
# Derived extension of scalars in the two models of finite coefficients

Let `ρ : T →+* T'` be an arbitrary homomorphism of finite discrete commutative rings and `X` a
scheme. Under the identifications `ProEtale.finiteCoefficientDerivedEquivalence`, the derived
extension of scalars `L(Ext_{T_X ⟶ T'_X})` of module objects corresponds to the derived extension
of scalars `- ⊗ᴸ_T T'` of pro-étale sheaves of modules
(`ProEtale.finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso`): both are left adjoint to
the restrictions of scalars, which correspond to each other
(`ProEtale.finiteCoefficientDerivedEquivalenceComapIso`). Unlike
`ProEtale.finiteCoefficientDerivedEquivalenceExtendScalarsIso`, no assumption on `ρ` is needed,
the derived extension of scalars of pro-étale sheaves being computed on K-flat complexes.

The isomorphism is characterised by its mate along the adjunctions `L(Ext) ⊣ Res`: it is the
comparison of the restrictions of scalars
(`ProEtale.mateEquiv_finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso_hom`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (X : Scheme.{u}) {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T')

/-- **Derived extension of scalars in the two models of finite coefficients**: for any
homomorphism `ρ : T →+* T'` of finite discrete commutative rings, under the identifications
`finiteCoefficientDerivedEquivalence`, the derived extension of scalars `- ⊗ᴸ_T T'` of pro-étale
sheaves of modules corresponds to the derived extension of scalars of module objects along
`T_X ⟶ T'_X`: both are left adjoint to the restrictions of scalars, which correspond to each
other (`finiteCoefficientDerivedEquivalenceComapIso`). -/
noncomputable def finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso :
    letI := ρ.ulift.toAlgebra
    (finiteCoefficientModEquivalence X T).functor.mapDerivedCategory ⋙
        L(sheafExtendScalars (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')) X) ≅
      L(Mod.extendScalars (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) X)) ⋙
        (finiteCoefficientModEquivalence X T').functor.mapDerivedCategory :=
  letI := ρ.ulift.toAlgebra
  (conjugateIsoEquiv
    ((Mod.derivedExtendMapDerivedCategoryAdjunction _).comp
      (finiteCoefficientDerivedEquivalence X T').toAdjunction)
    ((finiteCoefficientDerivedEquivalence X T).toAdjunction.comp
      (leftDerivedSheafExtendScalarsAdjunction (ULift.{u + 1} T) (ULift.{u + 1} T') X))).symm
    (finiteCoefficientDerivedEquivalenceInverseComapIso ρ X)

/-- The isomorphism `finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso` is the mate, along
the adjunctions `L(Ext) ⊣ Res`, of the comparison `finiteCoefficientDerivedEquivalenceComapIso`
of the restrictions of scalars. -/
theorem mateEquiv_finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso_hom :
    letI := ρ.ulift.toAlgebra
    mateEquiv (Mod.derivedExtendMapDerivedCategoryAdjunction (coefficientMap
        (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) X))
      (leftDerivedSheafExtendScalarsAdjunction (ULift.{u + 1} T) (ULift.{u + 1} T') X)
      (finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso X ρ).hom =
    (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom := by
  let := ρ.ulift.toAlgebra
  apply (mateEquiv (finiteCoefficientDerivedEquivalence X T').toAdjunction
    (finiteCoefficientDerivedEquivalence X T).toAdjunction).injective
  refine (iterated_mateEquiv_conjugateEquiv (Mod.derivedExtendMapDerivedCategoryAdjunction _)
    (leftDerivedSheafExtendScalarsAdjunction (ULift.{u + 1} T) (ULift.{u + 1} T') X)
    (finiteCoefficientDerivedEquivalence X T).toAdjunction
    (finiteCoefficientDerivedEquivalence X T').toAdjunction
    (finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso X ρ).hom).trans ?_
  refine (congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply
    (finiteCoefficientDerivedEquivalenceInverseComapIso ρ X))).trans ?_
  ext M
  simp [finiteCoefficientDerivedEquivalenceInverseComapIso, mateEquiv_apply]
  rfl

end AlgebraicGeometry.ProEtale
