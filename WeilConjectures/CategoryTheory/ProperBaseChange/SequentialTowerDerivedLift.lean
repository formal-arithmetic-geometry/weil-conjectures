/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.ProperBaseChange.SequentialTowerEvaluationFull
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.Algebra.Homology.Functor
import all WeilConjectures.CategoryTheory.ProperBaseChange.SequentialTowerEvaluationFull
import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
import WeilConjectures.Algebra.Homology.TowerEvaluationKInjective

/-!
# Lifting compatible level maps of derived sequential towers

For an abelian category `A` whose category of towers `ℕᵒᵖ ⥤ A` is Grothendieck abelian,
a family of maps between the derived evaluations of two objects of `D(ℕᵒᵖ ⥤ A)` which
commutes with the derived transitions lifts to a single map in `D(ℕᵒᵖ ⥤ A)`. Moreover,
evaluations jointly reflect isomorphisms.

## Main statements

- `CategoryTheory.derivedTowerTransition`: the derived transition between two evaluations.
- `CategoryTheory.exists_derivedTower_hom_of_compatible`: compatible level maps lift.
- `CategoryTheory.derivedTower_isIso_of_evaluation`: evaluations jointly reflect isomorphisms.

## Implementation details

The target is replaced by its functorial K-injective resolution, whose terms are injective
towers. Evaluations are then K-injective and the transitions are degreewise split
epimorphisms, so chain representatives of the level maps can be corrected recursively into a
strict map of towers.

## References

* Stacks Project, Tags 070I and 079P
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The derived evaluation of towers at a level. -/
noncomputable abbrev derivedTowerEvaluation [HasDerivedCategory A]
    [HasDerivedCategory (ℕᵒᵖ ⥤ A)] (n : ℕ) :
    DerivedCategory (ℕᵒᵖ ⥤ A) ⥤ DerivedCategory A :=
  ((evaluation ℕᵒᵖ A).obj (op n)).mapDerivedCategory

/-- The natural derived transition between two evaluations of towers. -/
noncomputable def derivedTowerTransition [HasDerivedCategory A]
    [HasDerivedCategory (ℕᵒᵖ ⥤ A)] (b a : ℕ) (hab : a ≤ b) :
    derivedTowerEvaluation (A := A) b ⟶ derivedTowerEvaluation a :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ℕᵒᵖ ⥤ A) (.up ℤ)) _ _
    (derivedTowerEvaluation b) (derivedTowerEvaluation a)
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex
      ((evaluation ℕᵒᵖ A).map (homOfLE hab).op) (.up ℤ)) DerivedCategory.Q)

/-- The derived transition on a complex of towers is the localized strict transition. -/
@[reassoc]
theorem derivedTowerTransition_app_Q [HasDerivedCategory A]
    [HasDerivedCategory (ℕᵒᵖ ⥤ A)] (b a : ℕ) (hab : a ≤ b)
    (K : CochainComplex (ℕᵒᵖ ⥤ A) ℤ) :
    (derivedTowerTransition b a hab).app (DerivedCategory.Q.obj K) ≫
        ((evaluation ℕᵒᵖ A).obj (op a)).mapDerivedCategoryFactors.hom.app K =
      ((evaluation ℕᵒᵖ A).obj (op b)).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map (K.asFunctor.map (homOfLE hab).op) := by
  dsimp only [derivedTowerTransition]
  erw [Localization.liftNatTrans_app]
  simp only [Localization.Lifting.iso, Functor.whiskerRight_app, Category.assoc]
  simp only [Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- Compatible maps between derived evaluations of towers lift to `D(ℕᵒᵖ ⥤ A)`. -/
theorem exists_derivedTower_hom_of_compatible [HasDerivedCategory A]
    [HasDerivedCategory (ℕᵒᵖ ⥤ A)] [IsGrothendieckAbelian.{w} (ℕᵒᵖ ⥤ A)]
    (X Y : DerivedCategory (ℕᵒᵖ ⥤ A))
    (f : ∀ n : ℕ, (derivedTowerEvaluation n).obj X ⟶ (derivedTowerEvaluation n).obj Y)
    (hf : ∀ n : ℕ, f (n + 1) ≫ (derivedTowerTransition (n + 1) n (Nat.le_succ n)).app Y =
      (derivedTowerTransition (n + 1) n (Nat.le_succ n)).app X ≫ f n) :
    ∃ F : X ⟶ Y, ∀ n : ℕ, (derivedTowerEvaluation n).map F = f n := by
  classical
  let C := ℕᵒᵖ ⥤ A
  let P := DerivedCategory.Q.objPreimage X
  let eX : DerivedCategory.Q.obj P ≅ X := DerivedCategory.Q.objObjPreimageIso X
  let K := DerivedCategory.Q.objPreimage Y
  let J := (CochainComplex.kInjectiveResolutionFunctor.{w} C).obj K
  let s := (CochainComplex.toKInjectiveResolution.{w} C).app K
  have : QuasiIso s := (CochainComplex.monoQuasiIso_toKInjectiveResolution_app.{w} C K).2
  let eY : DerivedCategory.Q.obj J ≅ Y :=
    (asIso (DerivedCategory.Q.map s)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso Y
  let Fac (n : ℕ) := ((evaluation ℕᵒᵖ A).obj (op n)).mapDerivedCategoryFactors
  let f' (n : ℕ) : DerivedCategory.Q.obj (P.asFunctor.obj (op n)) ⟶
      DerivedCategory.Q.obj (J.asFunctor.obj (op n)) :=
    (Fac n).inv.app P ≫ (derivedTowerEvaluation n).map eX.hom ≫ f n ≫
      (derivedTowerEvaluation n).map eY.inv ≫ (Fac n).hom.app J
  have hK (n : ℕ) : CochainComplex.IsKInjective (J.asFunctor.obj (op n)) :=
    tower_evaluation_isKInjective A J (op n)
  have hS (n : ℕ) (i : ℤ) : IsSplitEpi ((J.X i).map (homOfLE (Nat.le_succ n)).op) :=
    injective_tower_transition_split (J.X i) n
  have hf' (n : ℕ) : f' (n + 1) ≫ DerivedCategory.Q.map
        (J.asFunctor.map (homOfLE (Nat.le_succ n)).op) =
      DerivedCategory.Q.map (P.asFunctor.map (homOfLE (Nat.le_succ n)).op) ≫ f' n := by
    have hJ := derivedTowerTransition_app_Q (n + 1) n (Nat.le_succ n) J
    have hP := derivedTowerTransition_app_Q (n + 1) n (Nat.le_succ n) P
    rw [← cancel_epi ((Fac (n + 1)).hom.app P)]
    dsimp only [f']
    rw [← reassoc_of% hP]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← hJ, NatTrans.naturality_assoc, reassoc_of% (hf n), NatTrans.naturality_assoc]
    simp only [Iso.hom_inv_id_app_assoc, Fac]
  obtain ⟨b, hb⟩ := tower_strictify P J hK hS f' hf'
  refine ⟨eX.inv ≫ DerivedCategory.Q.map b ≫ eY.hom, fun n ↦ ?_⟩
  have hn := ((evaluation ℕᵒᵖ A).obj (op n)).mapDerivedCategoryFactors_hom_naturality b
  rw [hb n] at hn
  have hn' : (derivedTowerEvaluation n).map (DerivedCategory.Q.map b) =
      (Fac n).hom.app P ≫ f' n ≫ (Fac n).inv.app J := by
    rw [← reassoc_of% hn]
    simp [Fac]
  rw [Functor.map_comp, Functor.map_comp, hn']
  simp only [f', Fac, Category.assoc, Category.comp_id,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, Functor.map_id, Category.id_comp]

/-- A map of derived towers is invertible when all its derived evaluations are. -/
theorem derivedTower_isIso_of_evaluation [HasDerivedCategory A]
    [HasDerivedCategory (ℕᵒᵖ ⥤ A)] {X Y : DerivedCategory (ℕᵒᵖ ⥤ A)} (F : X ⟶ Y)
    (hF : ∀ n : ℕ, IsIso ((derivedTowerEvaluation n).map F)) : IsIso F := by
  rw [DerivedCategory.isIso_iff]
  intro q
  have (n : ℕᵒᵖ) : IsIso (((DerivedCategory.homologyFunctor _ q).map F).app n) := by
    have := hF n.unop
    exact (NatIso.isIso_map_iff
      (((evaluation ℕᵒᵖ A).obj n).mapDerivedCategoryHomologyFunctorIso q) F).2
        (by rw [Functor.comp_map]; infer_instance)
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory
