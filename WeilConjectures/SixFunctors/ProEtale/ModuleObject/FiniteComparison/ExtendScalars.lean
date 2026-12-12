/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRings
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EquivalenceCompCoherence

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

/-- The mate of an isomorphism `λ : L ⋙ e_Y ≅ e_X ⋙ M` along the adjunctions of equivalences
`e_X` and `e_Y` is the isomorphism `e_X⁻¹ ⋙ L ≅ M ⋙ e_Y⁻¹` obtained by conjugating `λ` with the
equivalences. -/
lemma _root_.CategoryTheory.mateEquiv_toAdjunction_hom {A_X A_Y B_X B_Y : Type*} [Category* A_X]
    [Category* A_Y] [Category* B_X] [Category* B_Y] (eX : A_X ≌ B_X) (eY : A_Y ≌ B_Y)
    {L : A_X ⥤ A_Y} {M : B_X ⥤ B_Y} (lam : L ⋙ eY.functor ≅ eX.functor ⋙ M) :
    mateEquiv eX.toAdjunction eY.toAdjunction lam.hom =
      (Iso.inverseCompIso (Iso.isoCompInverse lam ≪≫ Functor.associator _ _ _)).hom := by
  ext N
  apply eY.functor.map_injective
  rw [Adjunction.functor_map_inverseCompIso_isoCompInverse_hom_app]
  simp [mateEquiv_apply, Equivalence.fun_inv_map]

section

variable {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T') (Y : Scheme.{u})

/-- Restriction of scalars of module objects along `T_Y ⟶ T'_Y` after the inverse of the derived
comparison is the inverse of the derived comparison after restriction of scalars of sheaves. -/
noncomputable def finiteCoefficientDerivedEquivalenceInverseComapIso :
    (finiteCoefficientDerivedEquivalence Y T').inverse ⋙
        (Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) Y)).mapDerivedCategory ≅
      Sheaf.derivedRestrictScalars (Scheme.ProEt.topology Y) ρ.ulift ⋙
        (finiteCoefficientDerivedEquivalence Y T).inverse :=
  Iso.inverseCompIso
    (Iso.isoCompInverse (finiteCoefficientDerivedEquivalenceComapIso Y ρ) ≪≫
      Functor.associator _ _ _)

end

variable (X : Scheme.{u}) {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T')

/-- **Derived extension of scalars in the two models of finite coefficients**: for any
homomorphism `ρ : T →+* T'` of finite discrete commutative rings, under the identifications
`finiteCoefficientDerivedEquivalence`, the derived extension of scalars `- ⊗ᴸ_T T'` of pro-étale
sheaves of modules corresponds to the derived extension of scalars of module objects along
`T_X ⟶ T'_X`: both are left adjoint to the restrictions of scalars, which correspond to each
other (`finiteCoefficientDerivedEquivalenceComapIso`). It is characterised by its mate
(`mateEquiv_finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso_hom`) and is irreducible:
unfolding it in unifications is expensive. -/
@[irreducible]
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
  unfold finiteCoefficientDerivedEquivalenceSheafExtendScalarsIso
  refine (congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _)).trans ?_
  exact (mateEquiv_toAdjunction_hom _ _ _).symm

end AlgebraicGeometry.ProEtale
