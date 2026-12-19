/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleSheafLeftUnitorSections
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTensorUnitLevelScalar
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPullbackRealization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The realization of the pro-étale unit at level `n`

The realization of the monoidal unit of pro-étale sheaves of `O_E/ℓ^{n+1}`-modules is the level
`n` evaluation of the coefficient module of strict systems (`realizationTensorUnitIso`), by an
isomorphism sending the realization of the unit section `1` to `1`. We also give the analogous
identification `realizationTensorUnitChainIso` of the realization of the unit complex with the
level `n` evaluation of the coefficient complex.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme SpTowerShriek SpTowerClasses SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

/-- The coefficient module of the constant ring at level `n` is the level `n` evaluation of the
coefficient module of strict systems. -/
def constantModuleIsoEvCoefficient (T : Scheme.{u}) (n : ℕ) :
    proEtaleConstantModule T (R l E n) ≅ (ev l E T n).obj (coefficient T (Arings l E T)) :=
  have : IsIso (SheafOfModules.unitToPushforwardObjUnit
      (eqToHom (WeilConjectures.SemilinearSections.evaluation_ring
        (Scheme.ProEt.topology T) (B l E T) (tau l E T) n).symm)) := by
    rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf _)]
    rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _)]
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat)]
    change IsIso ((forget RingCat).map
      ((eqToHom (WeilConjectures.SemilinearSections.evaluation_ring
        (Scheme.ProEt.topology T) (B l E T) (tau l E T) n).symm).hom.app U))
    infer_instance
  asIso (SheafOfModules.unitToPushforwardObjUnit
    (eqToHom (WeilConjectures.SemilinearSections.evaluation_ring
      (Scheme.ProEt.topology T) (B l E T) (tau l E T) n).symm))


/-- The realization of the pro-étale monoidal unit is the level `n` evaluation of the coefficient
module of strict systems. -/
def realizationTensorUnitIso (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)] :
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.obj (𝟙_ _) ≅
      (ev l E T n).obj (coefficient T (Arings l E T)) :=
  (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapIso
      (tensorUnitIsoFixedConstantModule T (R l E n)) ≪≫
    proEtaleConstantModuleUnit T (R l E n) ≪≫ constantModuleIsoEvCoefficient l E T n

/-- `realizationTensorUnitIso` sends the realization of the unit section `1` to `1`. -/
theorem realizationTensorUnitIso_hom_unit (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)]
    (U : T.ProEtᵒᵖ) :
    (realizationTensorUnitIso l E T n).hom.val.app U
        (sfIntrinsicRealizationUnit T (R l E n) (𝟙_ _) U
          ((Functor.LaxMonoidal.ε (sheafToPresheaf (Scheme.ProEt.topology T)
            (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))))).app U
              (1 : ULift.{u + 1, u} (R l E n)))) =
      (1 : (systemRing l E T).obj.obj (op (n, U.unop))) := by
  simp only [realizationTensorUnitIso, Iso.trans_hom, Functor.mapIso_hom,
    tensorUnitIsoFixedConstantModule, Iso.refl_hom, CategoryTheory.Functor.map_id,
    Category.id_comp, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ConcreteCategory.comp_apply, CategoryTheory.Sheaf.ε_sheafToPresheaf]
  erw [(proEtaleConstantModuleUnit_existsUnique T (R l E n)).exists.choose_spec U 1]
  simp only [constantModuleIsoEvCoefficient, asIso_hom, map_one]
  erw [SheafOfModules.unitToPushforwardObjUnit_val_app_apply, map_one]


/-- The realization of the monoidal unit of complexes of pro-étale sheaves is the level `n`
evaluation of the coefficient complex. -/
def realizationTensorUnitChainIso (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)] :
    ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapHomologicalComplex (.up ℤ)).obj
        (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
          (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ)) ≅
      levelUnitComplex l E T n :=
  (HomologicalComplex.singleMapHomologicalComplex
      (sfIntrinsicModuleEquivalence T (R l E n)).functor (.up ℤ) 0).app (𝟙_ _) ≪≫
    (HomologicalComplex.single _ (.up ℤ) 0).mapIso (realizationTensorUnitIso l E T n) ≪≫
    ((HomologicalComplex.singleMapHomologicalComplex (ev l E T n) (.up ℤ) 0).app
      (coefficient T (Arings l E T))).symm

/-- `realizationTensorUnitChainIso` sends the realization of the unit section `1` in degree `0`
to `1`. -/
theorem realizationTensorUnitChainIso_hom_f_unit (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)]
    (U : T.ProEtᵒᵖ) :
    ((realizationTensorUnitChainIso l E T n).hom.f 0).val.app U
        (sfIntrinsicRealizationUnit T (R l E n)
          ((𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
            (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ)).X 0) U
          ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (𝟙_ (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))))).inv.hom.app U
            ((Functor.LaxMonoidal.ε (sheafToPresheaf (Scheme.ProEt.topology T)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))))).app U
                (1 : ULift.{u + 1, u} (R l E n))))) =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (coefficient T (Arings l E T))).inv.val.app (op (n, U.unop))
          (1 : (systemRing l E T).obj.obj (op (n, U.unop))) := by
  rw [realizationTensorUnitChainIso, Iso.trans_hom, Iso.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Functor.mapIso_hom,
    HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  have h₁ := Scheme.sfIntrinsicRealizationUnit_naturality (R l E n) T
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0
      (𝟙_ (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))))).hom U
    ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
      (𝟙_ (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))))).inv.hom.app U
        ((Functor.LaxMonoidal.ε (sheafToPresheaf (Scheme.ProEt.topology T)
          (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))))).app U
            (1 : ULift.{u + 1, u} (R l E n))))
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.inv_hom_id,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, ConcreteCategory.id_apply] at h₁
  refine (congrArg (fun t ↦ ((ev l E T n).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0
    (coefficient T (Arings l E T))).inv).val.app U
      ((realizationTensorUnitIso l E T n).hom.val.app U t)) h₁).trans ?_
  dsimp only
  rw [realizationTensorUnitIso_hom_unit]
  rfl

end AlgebraicGeometry.ProEtale.SpTowerProjection
