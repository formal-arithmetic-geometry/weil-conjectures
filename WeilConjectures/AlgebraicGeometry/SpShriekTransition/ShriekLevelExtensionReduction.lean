/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearReductionNaturality
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerCompactSupportProjectionFormulaCore
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerShriekInterfaces
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension

/-!
# Reduction maps of extensions from one level

For towers on schemes, the reduction of `j_!(L_U P)` is invertible for an open immersion `j`,
since `j_! ∘ L_U` is a left adjoint of `j^* ∘ Ev_n`, hence agrees with `L_T ∘ j_!`.
We also transport left adjoints of level evaluation of coefficient towers to the strict
system coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
set_option synthInstance.maxSize 4096

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpShriekTransition

open AlgebraicGeometry.Scheme SpTowerShriek WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- **Reduction of an open extension of a level extension.** For an open immersion
`j : U ⟶ T`, a left adjoint `L_U` of level `n` evaluation on `U` and a left adjoint `L_T` of
level `n` evaluation on `T` with invertible unit, the reduction map of `j_!(L_U P)` is
invertible: `j_! ∘ L_U` and `L_T ∘ j_!` are both left adjoint to `j^* ∘ Ev_n`. -/
theorem isIso_reduction_openD_obj (b : Base l E) (o : Operations l E b) {U T : Scheme.{u}}
    (j : U ⟶ T) [IsOpenImmersion j] {m n : ℕ} (h : m ≤ n)
    {LU : proEtaleDerivedCategory U (R l E n) ⥤ D l E U} (adjU : LU ⊣ Ev l E U n)
    {LT : proEtaleDerivedCategory T (R l E n) ⥤ D l E T} (adjT : LT ⊣ Ev l E T n)
    [IsIso adjT.unit] (P : proEtaleDerivedCategory U (R l E n)) :
    IsIso (SemilinearSections.reduction (ProEt.topology T) (B l E T) (tau l E T) h
      ((b.calculus T).scalar h) ((openD l E b (o.openOp j)).obj (LU.obj P))) := by
  let a₁ := (adjU.comp (o.openOp j).derivedAdjunction).ofNatIsoRight
    ((o.geometry j).pullEvaluation n)
  let a₂ := (SpTowerProjection.levelOpenAdjunction l E b j n).comp adjT
  exact (SemilinearSections.isIso_reduction_iff_of_iso.{u + 1, u, u + 1} _ _ _ h _
    ((a₁.leftAdjointUniq a₂).app P)).2
    (SemilinearSections.isIso_reduction_obj_of_isIso_unit.{u + 1, u, u + 1} _ _ _ h _ adjT _)

end AlgebraicGeometry.ProEtale.SpShriekTransition

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- A left adjoint of level `n` evaluation of coefficient towers, followed by the realization
equivalence, is a left adjoint of level `n` evaluation of strict systems. -/
def realizationLevelAdjunction (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    (T : Scheme.{u}) {n : ℕ}
    {L : Scheme.proEtaleDerivedCategory T (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E T (q.abelian T)}
    (a : L ⊣ spDerivedCoefficientEvaluation l E T (q.abelian T) n) :
    L ⋙ (realization l E b T (q.abelian T)).functor ⊣ SpTowerShriek.Ev l E T n :=
  (a.comp (realization l E b T (q.abelian T)).toAdjunction).ofNatIsoRight
    (Functor.isoWhiskerLeft _ (levelComparison l E b q T n).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (realization l E b T (q.abelian T)).counitIso _ ≪≫
      Functor.leftUnitor _)

/-- The unit of `realizationLevelAdjunction` is invertible. -/
theorem isIso_realizationLevelAdjunction_unit (b : SpTowerShriek.Base l E)
    (q : Coordinates l E b) (T : Scheme.{u}) {n : ℕ}
    {L : Scheme.proEtaleDerivedCategory T (SpTowerShriek.R l E n) ⥤
      spDerivedCoefficientTowers l E T (q.abelian T)}
    (a : L ⊣ spDerivedCoefficientEvaluation l E T (q.abelian T) n) :
    IsIso (realizationLevelAdjunction l E b q T a).unit := by
  have := spDerivedCoefficientEvaluation_isIso_unit l E T (q.abelian T) a
  exact (realizationLevelAdjunction l E b q T a).isIso_unit_of_iso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L (levelComparison l E b q T n) ≪≫
      (asIso a.unit).symm)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
