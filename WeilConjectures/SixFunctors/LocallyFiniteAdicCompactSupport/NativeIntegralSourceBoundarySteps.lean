/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralSourceBoundaryFormula
import Mathlib.Util.CountHeartbeats

/-! # Steps of the source boundary transition

## References

* [Bhatt--Scholze, Proposition 6.8.14 and Remark 6.8.15]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
set_option synthInstance.maxSize 2048
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false
attribute [local irreducible] HasDerivedCategory.standard Padic
  CategoryTheory.ScalarLocalization.category
  Padic.coefficientExtensionIntegers Padic.coefficientExtensionUniformizer
attribute [local instance 2000] Shrink.instField
set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.PurCompactSupport.image
  CategoryTheory.Functor.mapDerivedCategory WeilConjectures.LocallyFiniteAdicRealization.sections
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open scoped Obj
namespace WeilConjectures.LocallyFiniteAdicCompactSupport
open LocallyFiniteAdicRealization
open AlgebraicallyClosedCoefficients (Index Coefficient coefficientInclusion)
open ConstructibleExceptionalCoefficients
variable (l : ℕ) [Fact l.Prime]
variable (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
  {X Y : Scheme.{u}}
  [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
  [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
  {f : X ⟶ Y} [f.IsOver (Spec (.of D.k))]
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (P : CoefficientConstruction l (ULift.{u} (PadicAlgCl l)) D hl (f := f))
  (c : Compactification f)

/-- A morphism of stage systems sends the canonical isomorphism to a later stage to the canonical
isomorphism of the image followed by the stage component of its transition comparison. -/
theorem StageSystem.Morphism.map_isoToStage
    {I : Type*} [Preorder I] [IsDirectedOrder I]
    {A : I → Type*} [∀ i, Category (A i)]
    {B : I → Type*} [∀ i, Category (B i)]
    {S : StageSystem A} {T : StageSystem B} (F : S.Morphism T)
    {i j : I} (h : i ≤ j) (K : A i) :
    F.functor.map (S.isoToStage ⟨i, K⟩ h).hom =
      (T.isoToStage ⟨i, (F.Φ i).obj K⟩ h).hom ≫
        (T.ι j).map ((F.β h).hom.app K) := by
  dsimp only [StageSystem.isoToStage]
  erw [StageSystem.ι_map_eq (le_rfl : j ≤ j), F.functor_map_mkHom,
    StageSystem.PairCategory.mkHom_comp_mkHom]
  congr 1
  dsimp only [StageSystem.Morphism.mapAt]
  have hc := F.coh h (le_rfl : j ≤ j) K
  have hc' := congrArg (fun t ↦
    ((T.assoc h (le_rfl : j ≤ j)).inv.app ((F.Φ i).obj K)) ≫ t ≫
      (F.Φ j).map ((S.assoc h (le_rfl : j ≤ j)).inv.app K) ≫
        (F.β (le_rfl : j ≤ j)).inv.app ((S.T h).obj K)) hc
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app] at hc'
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app,
    Category.comp_id, Iso.inv_hom_id_app_assoc] at hc'
  exact hc'.symm

#count_heartbeats in
/-- The stage action has the prescribed finite-stage operation at each coefficient field. -/
theorem StageAction.Φ_eq (stage : StageAction l D hl P c) (E : Index l (PadicAlgCl l)) :
    stage.system.Φ E = (P.ring.operation c (.rational (finiteField l E))).F := by
  have hh := stage.finite E
  dsimp only [GeneralAlgebraicallyClosedCoefficients.Stage,
    GeneralAlgebraicallyClosedCoefficients.stageCategory] at hh
  exact eq_of_heq hh

end WeilConjectures.LocallyFiniteAdicCompactSupport
