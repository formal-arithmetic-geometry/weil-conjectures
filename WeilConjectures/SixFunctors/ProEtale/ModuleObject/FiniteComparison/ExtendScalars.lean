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

/-- The mate of an isomorphism along adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂` whose counit,
respectively unit, are isomorphisms (e.g. the adjunctions of equivalences) is an isomorphism. -/
lemma _root_.CategoryTheory.isIso_mateEquiv_of_isIso_counit_unit {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] {G : A ⥤ C} {H : B ⥤ D}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    [IsIso adj₁.counit] [IsIso adj₂.unit] (α : TwoSquare G L₁ L₂ H) [IsIso α] :
    IsIso (mateEquiv adj₁ adj₂ α) := by
  have (d : B) : IsIso ((mateEquiv adj₁ adj₂ α).app d) := by
    rw [mateEquiv_apply]
    dsimp
    simp only [Category.id_comp, Category.comp_id]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The comparison `Φ'⁻¹ ⋙ Res ≅ Res ⋙ Φ⁻¹` of the restrictions of scalars of the two derived
models of finite coefficients along the inverses of the identifications `Φ`, `Φ'`: the mate of
`finiteCoefficientDerivedEquivalenceComapIso` along the adjunctions of the equivalences. -/
noncomputable def finiteCoefficientDerivedEquivalenceInverseComapIso :
    letI := ρ.ulift.toAlgebra
    (finiteCoefficientDerivedEquivalence X T').inverse ⋙
        (Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) X)).mapDerivedCategory ≅
      D(sheafCompose (ProEt.topology X)
        (ModuleCat.restrictScalars.{u + 1} (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')))) ⋙
        (finiteCoefficientDerivedEquivalence X T).inverse :=
  letI := ρ.ulift.toAlgebra
  have := isIso_mateEquiv_of_isIso_counit_unit
    (finiteCoefficientDerivedEquivalence X T').toAdjunction
    (finiteCoefficientDerivedEquivalence X T).toAdjunction
    (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom
  asIso (mateEquiv (finiteCoefficientDerivedEquivalence X T').toAdjunction
    (finiteCoefficientDerivedEquivalence X T).toAdjunction
    (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom)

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
    (finiteCoefficientDerivedEquivalenceInverseComapIso X ρ)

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
  exact congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _)

end AlgebraicGeometry.ProEtale
