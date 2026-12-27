/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorSection
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPullbackRealization
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelUpperStarPure
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensorComparison

/-!
# The ordinary pullback tensor comparison through the realization

A unit pure tensor comparison of the constant-ring pullback (`UnitTensorPure`) is, through the
realization equivalences, the tensor comparison `δ` of the pullback of pro-étale sheaves.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Opposite MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The ordinary pullback tensor comparison through the realization.** A unit pure tensor
comparison `μ` of the constant-ring pullback is, through the realization square
`pullbackRealizationIso`, the tensor comparison `δ` of the pullback of pro-étale sheaves. -/
theorem unitTensorPure_realization
    (μ : ∀ M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A),
      (proEtaleConstantRingPullback A f).obj (ordinaryTensor.{u + 1, u, u + 1} _ _ M N) ≅
        ordinaryTensor.{u + 1, u, u + 1} _ _
          ((proEtaleConstantRingPullback A f).obj M)
          ((proEtaleConstantRingPullback A f).obj N))
    (hμ : UnitTensorPure A f μ)
    (M N : Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) :
    (μ ((sfIntrinsicModuleEquivalence Y A).functor.obj M)
        ((sfIntrinsicModuleEquivalence Y A).functor.obj N)).hom ≫
      ordinaryTensorHom.{u + 1, u, u + 1} _ _ ((pullbackRealizationIso A f).hom.app M)
        ((pullbackRealizationIso A f).hom.app N) =
    (proEtaleConstantRingPullback A f).map ((realizationTensorIso Y A).inv.app (M, N)) ≫
      (pullbackRealizationIso A f).hom.app (M ⊗ N) ≫
      (sfIntrinsicModuleEquivalence X A).functor.map
        (Functor.OplaxMonoidal.δ (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)
          M N) ≫
      (realizationTensorIso X A).hom.app
        ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).obj M,
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).obj N) := by
  let adjp := proEtaleConstantRingAdjunction A f
  let a := pullbackRealizationIso A f
  let uu := ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f
  let adju := ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f
  apply (adjp.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply ordinaryTensor_hom_ext
  intro U x' y'
  obtain ⟨x, rfl⟩ := sfIntrinsicRealizationUnit_surjective A Y M U x'
  obtain ⟨y, rfl⟩ := sfIntrinsicRealizationUnit_surjective A Y N U y'
  obtain ⟨V⟩ := U
  let V' := op ((proEtaleBaseChange f).obj V)
  have hL : ((adjp.unit.app _) ≫ (proEtaleConstantRingPushforward A f).map
      ((μ _ _).hom ≫ ordinaryTensorHom.{u + 1, u, u + 1} _ _ (a.hom.app M) (a.hom.app N))).val.app
        (op V) (tensorSection.{u + 1, u, u + 1} _ _ _ _ (op V)
          (sfIntrinsicRealizationUnit Y A M (op V) x) (sfIntrinsicRealizationUnit Y A N (op V) y)) =
      tensorSection.{u + 1, u, u + 1} _ _ _ _ V'
        (sfIntrinsicRealizationUnit X A (uu.obj M) V' ((adju.unit.app M).hom.app (op V) x))
        (sfIntrinsicRealizationUnit X A (uu.obj N) V' ((adju.unit.app N).hom.app (op V) y)) :=
    (congrArg (fun s ↦ (ordinaryTensorHom.{u + 1, u, u + 1} _ _ (a.hom.app M) (a.hom.app N)).val.app
      V' s) (hμ _ _ V _ _)).trans ((ordinaryTensorHom_tensorSection _ _ _ _ _ _ _).trans
        (congrArg₂ (tensorSection.{u + 1, u, u + 1} _ _ _ _ V')
          (pullbackRealizationIso_hom_unit A f M V x)
          (pullbackRealizationIso_hom_unit A f N V y)))
  let tY := realizationTensorIso Y A
  let tX := realizationTensorIso X A
  let FX := (sfIntrinsicModuleEquivalence X A).functor
  let w := (Functor.LaxMonoidal.μ (sheafToPresheaf (ProEt.topology Y) _) M N).app (op V) (x ⊗ₜ y)
  have s1 := congrArg (fun k ↦ k.val.app (op V)
      (tensorSection.{u + 1, u, u + 1} _ _ _ _ (op V)
        (sfIntrinsicRealizationUnit Y A M (op V) x) (sfIntrinsicRealizationUnit Y A N (op V) y)))
    (adjp.unit.naturality (tY.inv.app (M, N)))
  have s2 : (tY.inv.app (M, N)).val.app (op V)
      (tensorSection.{u + 1, u, u + 1} _ _ _ _ (op V)
        (sfIntrinsicRealizationUnit Y A M (op V) x) (sfIntrinsicRealizationUnit Y A N (op V) y)) =
      sfIntrinsicRealizationUnit Y A (M ⊗ N) (op V) w :=
    (congrArg (fun k ↦ (tY.inv.app (M, N)).val.app (op V) k)
      (realizationTensorIso_pure Y A M N (op V) x y).symm).trans
      (congrArg (fun k ↦ k.val.app (op V) (sfIntrinsicRealizationUnit Y A (M ⊗ N) (op V) w))
        (tY.hom_inv_id_app (M, N)))
  have s5 := upperStar_δ_unit_tmul f A M N V x y
  have s6 := realizationTensorIso_pure X A (uu.obj M) (uu.obj N) V'
    ((adju.unit.app M).hom.app (op V) x) ((adju.unit.app N).hom.app (op V) y)
  let δ := Functor.OplaxMonoidal.δ uu M N
  refine hL.trans (Eq.symm ?_)
  refine (congrArg (fun s ↦ (tX.hom.app (uu.obj M, uu.obj N)).val.app V'
    ((FX.map δ).val.app V' ((a.hom.app (M ⊗ N)).val.app V' s))) s1.symm).trans ?_
  refine (congrArg (fun s ↦ (tX.hom.app (uu.obj M, uu.obj N)).val.app V'
    ((FX.map δ).val.app V' ((a.hom.app (M ⊗ N)).val.app V'
      ((adjp.unit.app _).val.app (op V) s)))) s2).trans ?_
  refine (congrArg (fun s ↦ (tX.hom.app (uu.obj M, uu.obj N)).val.app V'
    ((FX.map δ).val.app V' s)) (pullbackRealizationIso_hom_unit A f (M ⊗ N) V w)).trans ?_
  refine (congrArg (fun s ↦ (tX.hom.app (uu.obj M, uu.obj N)).val.app V' s)
    (sfIntrinsicRealizationUnit_naturality A X δ V' _)).trans ?_
  refine (congrArg (fun s ↦ (tX.hom.app (uu.obj M, uu.obj N)).val.app V'
    (sfIntrinsicRealizationUnit X A (uu.obj M ⊗ uu.obj N) V' s)) s5).trans ?_
  exact s6

end AlgebraicGeometry.ProEtale.SpTowerProjection
