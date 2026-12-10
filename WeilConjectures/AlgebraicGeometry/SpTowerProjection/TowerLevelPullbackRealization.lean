/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantOpenSquareExchange

/-!
# The realization square of the pullback on unit sections

For a morphism `f : X ⟶ Y` and a finite coefficient ring `A`, the constant-ring pullback `p` and
the pullback `u` of pro-étale sheaves of `A`-modules are related through the realization
equivalences `F_Y`, `F_X` by `pullbackRealizationIso A f : F_Y ⋙ p ≅ u ⋙ F_X`. It sends the image
under the unit of `p` of the realization of a section `x` to the realization of the image of `x`
under the unit of `u`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable (A : Type u) [CommRing A] [Finite A]

/-- The realization unit is natural. -/
theorem sfIntrinsicRealizationUnit_naturality (T : Scheme.{u})
    {P Q : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))} (g : P ⟶ Q)
    (U : T.ProEtᵒᵖ) (z : P.obj.obj U) :
    ((sfIntrinsicModuleEquivalence T A).functor.map g).val.app U
        (sfIntrinsicRealizationUnit T A P U z) =
      sfIntrinsicRealizationUnit T A Q U (g.hom.app U z) :=
  (congrArg (fun k ↦ k.app U z)
    ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
    (ProEtale.finiteCoefficientIntrinsicScalarMap T A)).unit.naturality
      ((ProEtale.finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)).map g.hom))).symm

/-- Every section of the realization of a pro-étale sheaf is the realization of a section: the
realization unit is surjective. -/
theorem sfIntrinsicRealizationUnit_surjective (T : Scheme.{u})
    (M : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) (U : T.ProEtᵒᵖ) :
    Function.Surjective (sfIntrinsicRealizationUnit T A M U) := by
  have h : IsIso ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
      (ProEtale.finiteCoefficientIntrinsicScalarMap T A)).unit.app
        ((ProEtale.finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)).obj M.obj)) := by
    rw [← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf _)]
    simp only [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    apply isIso_toSheafify
    exact ((sheafCompose (ProEt.topology T)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) AddCommGrpCat.{u + 1})).obj M).property
  have := Functor.map_isIso (PresheafOfModules.evaluation _ U)
    ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
      (ProEtale.finiteCoefficientIntrinsicScalarMap T A)).unit.app
        ((ProEtale.finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)).obj M.obj))
  exact (ConcreteCategory.bijective_of_isIso ((PresheafOfModules.evaluation _ U).map
    ((PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
      (ProEtale.finiteCoefficientIntrinsicScalarMap T A)).unit.app
        ((ProEtale.finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)).obj M.obj)))).2

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The unit of the intrinsic constant-module adjunction on realization units: it is the
realization of the unit of the pullback of pro-étale sheaves, after the unit of the realization
equivalence. -/
theorem sfIntrinsicConstantModuleAdjunction_unit_realizationUnit
    (M : Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) (V : Y.ProEt)
    (x : M.obj.obj (op V)) :
    (((sfIntrinsicConstantModuleAdjunction f A).unit.app
        ((sfIntrinsicModuleEquivalence Y A).functor.obj M)).val.app (op V))
        (sfIntrinsicRealizationUnit Y A M (op V) x) =
      sfIntrinsicRealizationUnit X A
        ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).obj
          ((sfIntrinsicModuleEquivalence Y A).inverse.obj
            ((sfIntrinsicModuleEquivalence Y A).functor.obj M)))
        (op ((proEtaleBaseChange f).obj V))
        (((ProEtale.upperStarLowerStarAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).unit.app
          ((sfIntrinsicModuleEquivalence Y A).inverse.obj
            ((sfIntrinsicModuleEquivalence Y A).functor.obj M))).hom.app (op V)
          (((sfIntrinsicModuleEquivalence Y A).unit.app M).hom.app (op V) x)) := by
  let EY := sfIntrinsicModuleEquivalence Y A
  let EX := sfIntrinsicModuleEquivalence X A
  let uu := ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f
  let adj := ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f
  let M' := EY.functor.obj M
  let G := uu.obj (EY.inverse.obj M')
  have hunit : (sfIntrinsicConstantModuleAdjunction f A).unit.app M' =
      EY.counitInv.app M' ≫ EY.functor.map (adj.unit.app (EY.inverse.obj M')) ≫
        EY.functor.map ((ProEtale.lowerStar _ f).map (EX.unit.app G)) ≫
        (sfIntrinsicDirectImageComparison f A).inv.app (EX.inverse.obj (EX.functor.obj G)) ≫
        (proEtaleConstantModuleDirectImage f A).map (EX.counit.app (EX.functor.obj G)) := by
    simp [sfIntrinsicConstantModuleAdjunction, EY, EX, M', G, uu, adj]
    rfl
  let DI := proEtaleConstantModuleDirectImage f A
  let dic := sfIntrinsicDirectImageComparison f A
  let V' := op ((proEtaleBaseChange f).obj V)
  -- the direct image comparison on realization units, in inverse form
  have hdic (H : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
      (m : H.obj.obj V') :
      (dic.inv.app H).val.app (op V)
          (sfIntrinsicRealizationUnit Y A ((ProEtale.lowerStar _ f).obj H) (op V) m) =
        sfIntrinsicRealizationUnit X A H V' m := by
    have h := (sfIntrinsicDirectImageComparison_existsUnique f A).exists.choose_spec H (op V) m
    rw [← h]
    exact congrArg (fun k ↦ k.val.app (op V) (sfIntrinsicRealizationUnit X A H V' m))
      (dic.hom_inv_id_app H)
  -- the counit of the realization on realization units of unit images
  have hcounit (w : G.obj.obj V') :
      (EX.counit.app (EX.functor.obj G)).val.app V'
          (sfIntrinsicRealizationUnit X A (EX.inverse.obj (EX.functor.obj G)) V'
            ((EX.unit.app G).hom.app V' w)) =
        sfIntrinsicRealizationUnit X A G V' w :=
    (congrArg (fun k ↦ (EX.counit.app (EX.functor.obj G)).val.app V' k)
      (sfIntrinsicRealizationUnit_naturality A X (EX.unit.app G) V' w).symm).trans
      (congrArg (fun k ↦ k.val.app V' (sfIntrinsicRealizationUnit X A G V' w))
        (EX.functor_unit_comp G))
  have h1 : (EY.counitInv.app M').val.app (op V) (sfIntrinsicRealizationUnit Y A M (op V) x) =
      sfIntrinsicRealizationUnit Y A (EY.inverse.obj M') (op V)
        ((EY.unit.app M).hom.app (op V) x) :=
    (congrArg (fun k ↦ k.val.app (op V) (sfIntrinsicRealizationUnit Y A M (op V) x))
      (EY.counitInv_app_functor M)).trans
      (sfIntrinsicRealizationUnit_naturality A Y (EY.unit.app M) (op V) x)
  refine (congrArg (fun k ↦ k.val.app (op V) (sfIntrinsicRealizationUnit Y A M (op V) x))
    hunit).trans (Eq.trans ?_ ((congrArg
      (fun s ↦ (DI.map (EX.counit.app (EX.functor.obj G))).val.app (op V) s)
      (hdic _ _)).trans (hcounit _)))
  calc _ = (DI.map (EX.counit.app (EX.functor.obj G))).val.app (op V)
        ((dic.inv.app (EX.inverse.obj (EX.functor.obj G))).val.app (op V)
          ((EY.functor.map ((ProEtale.lowerStar _ f).map (EX.unit.app G))).val.app (op V)
            ((EY.functor.map (adj.unit.app (EY.inverse.obj M'))).val.app (op V)
              ((EY.counitInv.app M').val.app (op V)
                (sfIntrinsicRealizationUnit Y A M (op V) x))))) := rfl
    _ = (DI.map (EX.counit.app (EX.functor.obj G))).val.app (op V)
        ((dic.inv.app (EX.inverse.obj (EX.functor.obj G))).val.app (op V)
          ((EY.functor.map ((ProEtale.lowerStar _ f).map (EX.unit.app G))).val.app (op V)
            ((EY.functor.map (adj.unit.app (EY.inverse.obj M'))).val.app (op V)
              (sfIntrinsicRealizationUnit Y A (EY.inverse.obj M') (op V)
                ((EY.unit.app M).hom.app (op V) x))))) := by rw [h1]
    _ = (DI.map (EX.counit.app (EX.functor.obj G))).val.app (op V)
        ((dic.inv.app (EX.inverse.obj (EX.functor.obj G))).val.app (op V)
          ((EY.functor.map ((ProEtale.lowerStar _ f).map (EX.unit.app G))).val.app (op V)
            (sfIntrinsicRealizationUnit Y A ((ProEtale.lowerStar _ f).obj G) (op V)
              ((adj.unit.app (EY.inverse.obj M')).hom.app (op V)
                ((EY.unit.app M).hom.app (op V) x))))) :=
      congrArg (fun s ↦ (DI.map (EX.counit.app (EX.functor.obj G))).val.app (op V)
        ((dic.inv.app (EX.inverse.obj (EX.functor.obj G))).val.app (op V)
          ((EY.functor.map ((ProEtale.lowerStar _ f).map (EX.unit.app G))).val.app (op V) s)))
        (sfIntrinsicRealizationUnit_naturality A Y _ _ _)
    _ = (DI.map (EX.counit.app (EX.functor.obj G))).val.app (op V)
        ((dic.inv.app (EX.inverse.obj (EX.functor.obj G))).val.app (op V)
          (sfIntrinsicRealizationUnit Y A
            ((ProEtale.lowerStar _ f).obj (EX.inverse.obj (EX.functor.obj G))) (op V)
            ((EX.unit.app G).hom.app V'
              ((adj.unit.app (EY.inverse.obj M')).hom.app (op V)
                ((EY.unit.app M).hom.app (op V) x))))) :=
      congrArg (fun s ↦ (DI.map (EX.counit.app (EX.functor.obj G))).val.app (op V)
        ((dic.inv.app (EX.inverse.obj (EX.functor.obj G))).val.app (op V) s))
        (sfIntrinsicRealizationUnit_naturality A Y _ _ _)

/-- The realization square of the pullback: `F_Y ⋙ p ≅ u ⋙ F_X`, the open-square identification
`p ≅ sfIntrinsicPullback` followed by the unit of the realization equivalence of `Y`. -/
def pullbackRealizationIso :
    (sfIntrinsicModuleEquivalence Y A).functor ⋙ proEtaleConstantRingPullback A f ≅
      ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f ⋙
        (sfIntrinsicModuleEquivalence X A).functor :=
  Functor.isoWhiskerLeft _ (openSquarePullbackModel_existsUnique A f).exists.choose ≪≫
    (sfIntrinsicModuleEquivalence Y A).funInvIdAssoc
      (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f ⋙
        (sfIntrinsicModuleEquivalence X A).functor)

/-- **The realization square of the pullback on unit sections.** `pullbackRealizationIso` sends
the image under the unit of the constant-ring pullback of the realization of a section `x` to the
realization of the image of `x` under the unit of the pullback of pro-étale sheaves. -/
theorem pullbackRealizationIso_hom_unit
    (M : Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) (V : Y.ProEt)
    (x : M.obj.obj (op V)) :
    ((pullbackRealizationIso A f).hom.app M).val.app (op ((proEtaleBaseChange f).obj V))
        (((proEtaleConstantRingAdjunction A f).unit.app
          ((sfIntrinsicModuleEquivalence Y A).functor.obj M)).val.app (op V)
          (sfIntrinsicRealizationUnit Y A M (op V) x)) =
      sfIntrinsicRealizationUnit X A
        ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).obj M)
        (op ((proEtaleBaseChange f).obj V))
        (((ProEtale.upperStarLowerStarAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).unit.app
          M).hom.app (op V) x) := by
  let EY := sfIntrinsicModuleEquivalence Y A
  let uu := ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f
  let adj := ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f
  let V' := op ((proEtaleBaseChange f).obj V)
  have he := (openSquarePullbackModel_existsUnique A f).exists.choose_spec (EY.functor.obj M) V
    (sfIntrinsicRealizationUnit Y A M (op V) x)
  rw [sfIntrinsicConstantModuleAdjunction_unit_realizationUnit] at he
  have hhom : (pullbackRealizationIso A f).hom.app M =
      (openSquarePullbackModel_existsUnique A f).exists.choose.hom.app (EY.functor.obj M) ≫
        (sfIntrinsicModuleEquivalence X A).functor.map (uu.map (EY.unitInv.app M)) := rfl
  have hη : (uu.map (EY.unitInv.app M)).hom.app V'
      ((adj.unit.app (EY.inverse.obj (EY.functor.obj M))).hom.app (op V)
        ((EY.unit.app M).hom.app (op V) x)) = (adj.unit.app M).hom.app (op V) x := by
    have h := congrArg (fun k ↦ k.hom.app (op V) ((EY.unit.app M).hom.app (op V) x))
      (adj.unit.naturality (EY.unitInv.app M))
    refine h.symm.trans ?_
    exact congrArg (fun k ↦ (adj.unit.app M).hom.app (op V) (k.hom.app (op V) x))
      (EY.unitIso.hom_inv_id_app M)
  refine (congrArg (fun k ↦ k.val.app V'
    (((proEtaleConstantRingAdjunction A f).unit.app (EY.functor.obj M)).val.app (op V)
      (sfIntrinsicRealizationUnit Y A M (op V) x))) hhom).trans ?_
  refine (congrArg (fun s ↦ ((sfIntrinsicModuleEquivalence X A).functor.map
    (uu.map (EY.unitInv.app M))).val.app V' s) he).trans ?_
  refine (sfIntrinsicRealizationUnit_naturality A X _ _ _).trans ?_
  exact congrArg (sfIntrinsicRealizationUnit X A (uu.obj M) V') hη

end AlgebraicGeometry.Scheme
