/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistPullback
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientComparison
public import WeilConjectures.TateTwist.FiniteRootsOfUnity

/-!
# Free modules over finite coefficients on the generators

Let `T` be a finite discrete commutative ring and `Λ = ULift T`. For an étale abelian sheaf `F`,
the free module `Λ_X ⊗ ν^* F`, read as a pro-étale sheaf of `Λ`-modules, is `ν^*(Λ ⊗_ℤ F)`
(`ProEtale.comparisonUpperStarFreeIso`). This file computes this identification on the
generators `ν^* F ⟶ Λ_X ⊗ ν^* F`
(`ProEtale.comparisonAdjunction_homEquiv_unit_app_comp_map_comparisonUpperStarFreeIso_hom_app`):
the transpose under `ν^* ⊣ ν_*` of the generator, read in `ν^*(Λ ⊗_ℤ F)`, is the unit
`F ⟶ Λ ⊗_ℤ F` followed by the unit of `ν^* ⊣ ν_*`. Morphisms out of free modules are determined
by the generators (`ProEtale.finiteCoefficientModEquivalence_free_hom_ext`).

For `φ : Λ →+* Λ'` (`Λ' = ULift T'`), the generators of `ν^*(Λ ⊗_ℤ F)` are sent by
`Λ' ⊗_Λ ν^*(Λ ⊗_ℤ F) ≅ ν^*(Λ' ⊗_Λ (Λ ⊗_ℤ F))` (`ProEtale.comparisonUpperStarCompExtendScalarsIso`,
compatible with the units by
`ProEtale.comparisonAdjunction_unit_app_comp_map_comparisonUpperStarCompExtendScalarsIso_hom_app`)
and the transitivity `Λ' ⊗_Λ (Λ ⊗_ℤ F) ≅ Λ' ⊗_ℤ F` to the generators of `ν^*(Λ' ⊗_ℤ F)`
(`ProEtale.unit_app_comp_map_comparisonUpperStarFreeIso_hom_app_comp_extendScalars`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T] (X : Scheme.{u})

/-- The identification `finiteCoefficientModEquivalenceInverseCompForgetIso` of the underlying
abelian sheaves is compatible with the unit of `finiteCoefficientModEquivalence`. -/
@[reassoc]
lemma forget_map_unit_app_comp_finiteCoefficientModEquivalenceInverseCompForgetIso_hom_app
    (Y : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) X)) :
    (Mod.forget _).map ((finiteCoefficientModEquivalence X T).unit.app Y) ≫
      (finiteCoefficientModEquivalenceInverseCompForgetIso T X).hom.app
        ((finiteCoefficientModEquivalence X T).functor.obj Y) = 𝟙 _ := by
  simp only [finiteCoefficientModEquivalenceInverseCompForgetIso, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, eqToIso.hom,
    eqToHom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app]
  change (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
      ((finiteCoefficientModEquivalence X T).functor.map
        ((finiteCoefficientModEquivalence X T).unit.app Y)) ≫ _ = _
  simp only [eqToHom_refl, Iso.symm_hom, Functor.associator_inv_app]
  have h : (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
      ((finiteCoefficientModEquivalence X T).functor.map
        ((finiteCoefficientModEquivalence X T).unit.app Y)) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence X T).counit.app
          ((finiteCoefficientModEquivalence X T).functor.obj Y)) = 𝟙 _ := by
    rw [← Functor.map_comp]
    erw [Equivalence.functor_unit_comp]
    exact CategoryTheory.Functor.map_id _ _
  refine Eq.trans ?_ h
  congr 1

/-- Morphisms out of the free module `Λ_X ⊗ M`, read as a pro-étale sheaf of `Λ`-modules, are
determined by their restrictions along the generator `M ⟶ Λ_X ⊗ M`. -/
lemma finiteCoefficientModEquivalence_free_hom_ext {M : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}}
    {V : Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (ULift.{u + 1} T))}
    {g g' : (finiteCoefficientModEquivalence X T).functor.obj
      ((Mod.freeFunctor (condensedRingObj (Profinite.continuousMapRingObj T) X)).obj M) ⟶ V}
    (h : (Mod.freeForgetAdjunction (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
          M ≫ (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map g =
      (Mod.freeForgetAdjunction (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
          M ≫ (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map g') :
    g = g' := by
  have key : ∀ g : (finiteCoefficientModEquivalence X T).functor.obj
      ((Mod.freeFunctor (condensedRingObj (Profinite.continuousMapRingObj T) X)).obj M) ⟶ V,
      ((Mod.freeForgetAdjunction _).comp
        (finiteCoefficientModEquivalence X T).toAdjunction).homEquiv _ _ g =
      (Mod.freeForgetAdjunction _).unit.app M ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map g ≫
        (finiteCoefficientModEquivalenceInverseCompForgetIso T X).inv.app V := by
    intro g
    have n := (finiteCoefficientModEquivalenceInverseCompForgetIso T X).hom.naturality g
    dsimp only [Functor.comp_map] at n
    have g₁ : (Mod.forget _).map ((finiteCoefficientModEquivalence X T).unit.app
          ((Mod.freeFunctor (condensedRingObj (Profinite.continuousMapRingObj T) X)).obj M)) ≫
        (finiteCoefficientModEquivalenceInverseCompForgetIso T X).hom.app
          ((finiteCoefficientModEquivalence X T).functor.obj
            ((Mod.freeFunctor (condensedRingObj (Profinite.continuousMapRingObj T) X)).obj M)) =
        𝟙 _ :=
      forget_map_unit_app_comp_finiteCoefficientModEquivalenceInverseCompForgetIso_hom_app T X _
    rw [Adjunction.homEquiv_unit, Adjunction.comp_unit_app, Category.assoc]
    simp only [Equivalence.toAdjunction_unit, Functor.comp_map]
    rw [← cancel_mono ((finiteCoefficientModEquivalenceInverseCompForgetIso T X).hom.app V),
      Category.assoc, Category.assoc, n, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    erw [reassoc_of% g₁, Category.comp_id]
  apply ((Mod.freeForgetAdjunction _).comp
    (finiteCoefficientModEquivalence X T).toAdjunction).homEquiv _ _ |>.injective
  rw [key, key, reassoc_of% h]

/-- **The generators of `ν^*(Λ ⊗_ℤ F)`**: the generator `ν^* F ⟶ Λ_X ⊗ ν^* F` of the free module,
read in `ν^*(Λ ⊗_ℤ F)` through `comparisonUpperStarFreeIso`, is the transpose under `ν^* ⊣ ν_*`
of the unit `F ⟶ Λ ⊗_ℤ F` followed by the unit of `ν^* ⊣ ν_*`. -/
lemma comparisonAdjunction_homEquiv_unit_app_comp_map_comparisonUpperStarFreeIso_hom_app
    (M : Sheaf X.smallEtaleTopology Ab.{u + 1}) :
    (comparisonAdjunction Ab.{u + 1} X).homEquiv _ _
        ((Mod.freeForgetAdjunction (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
            (ν^*(X)[Ab.{u + 1}].obj M) ≫
          (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
            ((comparisonUpperStarFreeIso T X).hom.app M)) =
      (Etale.extendScalarsAdjunction (ULift.{u + 1} T) X).unit.app M ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
          ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T)) X).unit.app
            ((Etale.extendScalars (ULift.{u + 1} T) X).obj M)) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (((comparisonAdjunction Ab.{u + 1} X).comp
      (Mod.freeForgetAdjunction (condensedRingObj (Profinite.continuousMapRingObj T) X))).comp
        (finiteCoefficientModEquivalence X T).toAdjunction)
    (((Etale.extendScalarsAdjunction (ULift.{u + 1} T) X).comp
      (comparisonAdjunction _ X)).ofNatIsoRight
      ((NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)) ≪≫
        Functor.isoWhiskerRight (finiteCoefficientModEquivalenceInverseCompForgetIso T X).symm
          ν_*(X)[Ab.{u + 1}])) M
  rw [Etale.ofNatIsoRight_unit_app''] at h
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Iso.trans_hom, NatTrans.comp_app,
    NatIso.ofComponents_hom_app, Iso.refl_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, Category.assoc, Category.id_comp,
    Equivalence.toAdjunction_unit] at h
  have n := (finiteCoefficientModEquivalenceInverseCompForgetIso T X).hom.naturality
    ((comparisonUpperStarFreeIso T X).hom.app M)
  dsimp only [Functor.comp_map] at n
  have key : (Mod.freeForgetAdjunction
      (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
        (ν^*(X)[Ab.{u + 1}].obj M) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((comparisonUpperStarFreeIso T X).hom.app M) =
      ((Mod.freeForgetAdjunction
        (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
          (ν^*(X)[Ab.{u + 1}].obj M) ≫
        (Mod.forget _).map ((finiteCoefficientModEquivalence X T).unit.app
          ((Mod.freeFunctor _).obj (ν^*(X)[Ab.{u + 1}].obj M))) ≫
        (Mod.forget _).map ((finiteCoefficientModEquivalence X T).inverse.map
          ((comparisonUpperStarFreeIso T X).hom.app M))) ≫
        (finiteCoefficientModEquivalenceInverseCompForgetIso T X).hom.app _ := by
    have g : (Mod.forget _).map ((finiteCoefficientModEquivalence X T).unit.app
          ((Mod.freeFunctor _).obj (ν^*(X)[Ab.{u + 1}].obj M))) ≫
        (finiteCoefficientModEquivalenceInverseCompForgetIso T X).hom.app
          ((ν^*(X)[Ab.{u + 1}] ⋙ Mod.freeFunctor _ ⋙
            (finiteCoefficientModEquivalence X T).functor).obj M) = 𝟙 _ :=
      forget_map_unit_app_comp_finiteCoefficientModEquivalenceInverseCompForgetIso_hom_app T X _
    rw [Category.assoc, Category.assoc, n]
    erw [reassoc_of% g]
  have h' : (comparisonAdjunction Ab.{u + 1} X).unit.app M ≫ ν_*(X)[Ab.{u + 1}].map
      ((Mod.freeForgetAdjunction
        (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
          (ν^*(X)[Ab.{u + 1}].obj M) ≫
        (Mod.forget _).map ((finiteCoefficientModEquivalence X T).unit.app
          ((Mod.freeFunctor _).obj (ν^*(X)[Ab.{u + 1}].obj M))) ≫
        (Mod.forget _).map ((finiteCoefficientModEquivalence X T).inverse.map
          ((comparisonUpperStarFreeIso T X).hom.app M))) =
      (Etale.extendScalarsAdjunction (ULift.{u + 1} T) X).unit.app M ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
          ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T)) X).unit.app
            ((Etale.extendScalars (ULift.{u + 1} T) X).obj M)) ≫
        ν_*(X)[Ab.{u + 1}].map
          ((finiteCoefficientModEquivalenceInverseCompForgetIso T X).inv.app _) := by
    simp only [Functor.map_comp]
    exact h
  rw [Adjunction.homEquiv_unit, key, Functor.map_comp, reassoc_of% h', ← Functor.map_comp]
  erw [Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The generators `ν^* F ⟶ ν^*(Λ ⊗_ℤ F)` are natural in the étale abelian sheaf `F`. -/
@[reassoc]
lemma unit_app_comp_map_comparisonUpperStarFreeIso_hom_app_naturality
    {M M' : Sheaf X.smallEtaleTopology Ab.{u + 1}} (g : M ⟶ M') :
    (Mod.freeForgetAdjunction (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
        (ν^*(X)[Ab.{u + 1}].obj M) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((comparisonUpperStarFreeIso T X).hom.app M) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        (ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T)].map
          ((Etale.extendScalars (ULift.{u + 1} T) X).map g)) =
      ν^*(X)[Ab.{u + 1}].map g ≫
        (Mod.freeForgetAdjunction (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
          (ν^*(X)[Ab.{u + 1}].obj M') ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
          ((comparisonUpperStarFreeIso T X).hom.app M') := by
  have n := (comparisonUpperStarFreeIso T X).hom.naturality g
  dsimp only [Functor.comp_map] at n
  have nu : (Mod.freeForgetAdjunction
      (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
        (ν^*(X)[Ab.{u + 1}].obj M) ≫
      ((Mod.freeFunctor _).map (ν^*(X)[Ab.{u + 1}].map g)).hom =
      ν^*(X)[Ab.{u + 1}].map g ≫ (Mod.freeForgetAdjunction
        (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
          (ν^*(X)[Ab.{u + 1}].obj M') :=
    ((Mod.freeForgetAdjunction _).unit.naturality _).symm
  rw [← Functor.map_comp, ← n, Functor.map_comp, ← Category.assoc]
  exact (congrArg (fun h ↦ h ≫
    (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
      ((comparisonUpperStarFreeIso T X).hom.app M')) nu).trans (Category.assoc _ _ _)

section ExtendScalars

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ')

/-- The commutation `Λ' ⊗_Λ ν^* P ≅ ν^*(Λ' ⊗_Λ P)` (`comparisonUpperStarCompExtendScalarsIso`)
is compatible with the units of `ν^* ⊣ ν_*` and of the extensions of scalars. -/
lemma comparisonAdjunction_unit_app_comp_map_comparisonUpperStarCompExtendScalarsIso_hom_app
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (comparisonAdjunction (ModuleCat.{u + 1} Λ) X).unit.app P ≫
        ν_*(X)[ModuleCat.{u + 1} Λ].map
          ((Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X) φ).unit.app
              (ν^*(X)[ModuleCat.{u + 1} Λ].obj P) ≫
            (Sheaf.restrictScalars (Scheme.ProEt.topology X) φ).map
              ((comparisonUpperStarCompExtendScalarsIso φ X).hom.app P)) =
      (Sheaf.extendScalarsAdjunction X.smallEtaleTopology φ).unit.app P ≫
        (Sheaf.restrictScalars X.smallEtaleTopology φ).map
          ((comparisonAdjunction (ModuleCat.{u + 1} Λ') X).unit.app
            ((Sheaf.extendScalars X.smallEtaleTopology φ).obj P)) := by
  have h := unit_conjugateEquiv_symm
    ((etaleSheafExtendScalarsAdjunction φ X).comp (comparisonAdjunction _ X))
    ((comparisonAdjunction _ X).comp (sheafExtendScalarsAdjunction φ X))
    (comparisonLowerStarCompSheafComposeRestrictScalarsIso φ X).symm.inv P
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc] at h
  refine h.symm.trans ?_
  erw [Category.comp_id]
  rfl

end ExtendScalars

variable {T} {T' : Type} [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (φ : ULift.{u + 1} T →+* ULift.{u + 1} T')

/-- **The generators under the change of coefficients**: the generators `ν^* F ⟶ Λ_X ⊗ ν^* F`,
read in `ν^*(Λ ⊗_ℤ F)`, are sent by `Λ' ⊗_Λ ν^*(Λ ⊗_ℤ F) ≅ ν^*(Λ' ⊗_Λ (Λ ⊗_ℤ F))` and the
transitivity `Λ' ⊗_Λ (Λ ⊗_ℤ F) ≅ Λ' ⊗_ℤ F` to the generators of `ν^*(Λ' ⊗_ℤ F)`. -/
lemma unit_app_comp_map_comparisonUpperStarFreeIso_hom_app_comp_extendScalars
    (M : Sheaf X.smallEtaleTopology Ab.{u + 1}) :
    (Mod.freeForgetAdjunction (condensedRingObj (Profinite.continuousMapRingObj T) X)).unit.app
        (ν^*(X)[Ab.{u + 1}].obj M) ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((comparisonUpperStarFreeIso T X).hom.app M ≫
          (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X) φ).unit.app _ ≫
          (Sheaf.restrictScalars (Scheme.ProEt.topology X) φ).map
            ((comparisonUpperStarCompExtendScalarsIso φ X).hom.app
                ((Etale.extendScalars (ULift.{u + 1} T) X).obj M) ≫
              ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T')].map
                ((Etale.extendScalarsCompSheafExtendScalarsIso φ X).hom.app M))) =
      (Mod.freeForgetAdjunction (condensedRingObj (Profinite.continuousMapRingObj T') X)).unit.app
          (ν^*(X)[Ab.{u + 1}].obj M) ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T')) Ab.{u + 1})).map
          ((comparisonUpperStarFreeIso T' X).hom.app M) := by
  apply ((comparisonAdjunction Ab.{u + 1} X).homEquiv _ _).injective
  have e₁ := comparisonAdjunction_homEquiv_unit_app_comp_map_comparisonUpperStarFreeIso_hom_app
    T X M
  have e₂ := comparisonAdjunction_unit_app_comp_map_comparisonUpperStarCompExtendScalarsIso_hom_app
    X φ ((Etale.extendScalars (ULift.{u + 1} T) X).obj M)
  have e₃ := (comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T')) X).unit.naturality
    ((Etale.extendScalarsCompSheafExtendScalarsIso φ X).hom.app M)
  have e₄ := Etale.unit_app_extendScalarsCompSheafExtendScalarsIso_hom_app φ X M
  have e₅ := comparisonAdjunction_homEquiv_unit_app_comp_map_comparisonUpperStarFreeIso_hom_app
    T' X M
  dsimp only [Functor.id_map, Functor.comp_map] at e₃
  have e₃' : (Sheaf.restrictScalars X.smallEtaleTopology φ).map
        ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T')) X).unit.app
          ((Sheaf.extendScalars X.smallEtaleTopology φ).obj
            ((Etale.extendScalars (ULift.{u + 1} T) X).obj M))) ≫
      (Sheaf.restrictScalars X.smallEtaleTopology φ).map
        (ν_*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T')].map
          (ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T')].map
            ((Etale.extendScalarsCompSheafExtendScalarsIso φ X).hom.app M))) =
      (Sheaf.restrictScalars X.smallEtaleTopology φ).map
        ((Etale.extendScalarsCompSheafExtendScalarsIso φ X).hom.app M) ≫
      (Sheaf.restrictScalars X.smallEtaleTopology φ).map
        ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T')) X).unit.app
          ((Etale.extendScalars (ULift.{u + 1} T') X).obj M)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (Sheaf.restrictScalars X.smallEtaleTopology φ).map e₃.symm
  have s₁ := (reassoc_of% e₂) (ν_*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T)].map
    ((Sheaf.restrictScalars (Scheme.ProEt.topology X) φ).map
      (ν^*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T')].map
        ((Etale.extendScalarsCompSheafExtendScalarsIso φ X).hom.app M))))
  have s₂ := congrArg (fun g ↦ (Sheaf.extendScalarsAdjunction X.smallEtaleTopology φ).unit.app
    ((Etale.extendScalars (ULift.{u + 1} T) X).obj M) ≫ g) e₃'
  have e₄' : (Etale.extendScalarsAdjunction (ULift.{u + 1} T) X).unit.app M ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology φ).unit.app
            ((Etale.extendScalars (ULift.{u + 1} T) X).obj M) ≫
          (Sheaf.restrictScalars X.smallEtaleTopology φ).map
            ((Etale.extendScalarsCompSheafExtendScalarsIso φ X).hom.app M)) =
      (Etale.extendScalarsAdjunction (ULift.{u + 1} T') X).unit.app M := e₄
  have s₃ : (Etale.extendScalarsAdjunction (ULift.{u + 1} T) X).unit.app M ≫
      (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology φ).unit.app
            ((Etale.extendScalars (ULift.{u + 1} T) X).obj M) ≫
          (Sheaf.restrictScalars X.smallEtaleTopology φ).map
            ((Etale.extendScalarsCompSheafExtendScalarsIso φ X).hom.app M) ≫
          (Sheaf.restrictScalars X.smallEtaleTopology φ).map
            ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T')) X).unit.app
              ((Etale.extendScalars (ULift.{u + 1} T') X).obj M))) =
      (Etale.extendScalarsAdjunction (ULift.{u + 1} T') X).unit.app M ≫
        (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T')) Ab.{u + 1})).map
          ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T')) X).unit.app
            ((Etale.extendScalars (ULift.{u + 1} T') X).obj M)) := by
    rw [← Category.assoc, Functor.map_comp, reassoc_of% e₄']
    rfl
  have core := (congrArg (fun g ↦ (Etale.extendScalarsAdjunction (ULift.{u + 1} T) X).unit.app M ≫
    (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map g)
      (s₁.trans s₂)).trans s₃
  rw [Adjunction.homEquiv_unit] at e₁ e₅
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, e₅]
  simp only [Functor.map_comp, Category.assoc] at e₁ core ⊢
  rw [reassoc_of% e₁]
  exact core

end AlgebraicGeometry.ProEtale
