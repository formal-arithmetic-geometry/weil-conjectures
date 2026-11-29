/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Rational.RationalScalarMixedOrdinary
import all WeilConjectures.AlgebraicGeometry.Pbc.PbcActualScalarPullbackSupplement

/-! # The mixed square of ordinary comparisons

The square formed by the integral scalar/pullback comparison, the two balanced module
comparisons, the coefficient associators and the mixed rational comparison commutes. On modules
this is checked on unit generators; on derived categories it is checked on flat K-flat
representatives, where every comparison is computed termwise.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Scheme

attribute [local irreducible] Functor.sheafPullbackConstruction.sheafPullback
  proEtaleRingInverseImageComp LocallyRingedSpace.comp PresheafedSpace.comp

section ActualScalar

variable {X Y : Scheme.{u}} (g : X ⟶ Y) {A B : Type (u + 1)} [CommRing A] [CommRing B]
    (dA : AdicCoefficientDatum A) (dB : AdicCoefficientDatum B)
    (φY : pbcAdicCompletion Y dA ⟶ pbcAdicCompletion Y dB)
    (φX : pbcAdicCompletion X dA ⟶ pbcAdicCompletion X dB)

/-- The actual ordinary scalar/pullback comparison sends the pulled-back unit tensor to the unit
tensor of the pulled-back generator. -/
theorem pbcActualScalarOrdinaryPullIso_unit
    (hφ : pbcActualCoefficientRingMap Y φY ≫ pbcActualStructureMap g dB =
      pbcActualStructureMap g dA ≫
        (proEtaleSheafDirectImage g RingCat.{u + 1}).map (pbcActualCoefficientRingMap X φX))
    (M : pbcModules Y (pbcAdicCompletion Y dA)) (V : Y.ProEt) (m : M.val.obj (op V)) :
    ((pbcActualScalarOrdinaryPullIso g dA dB φY φX hφ).hom.app M).val.app
        (op ((proEtaleBaseChange g).obj V))
      (pbcActualModuleUnitSection g dB ((pbcExtend φY).obj M) V
        (pbcTensorSection φY M (op V) 1 m)) =
    pbcTensorSection φX ((pbcActualModulePull g dA).obj M) (op ((proEtaleBaseChange g).obj V)) 1
      (pbcActualModuleUnitSection g dA M V m) := by
  have h := unit_conjugateEquiv_symm
    ((pbcActualModuleAdjunction g dA).comp (pbcScalarAdjunction φX))
    ((pbcScalarAdjunction φY).comp (pbcActualModuleAdjunction g dB))
    (pbcActualScalarRightIso g dA dB φY φX hφ).inv M
  have h' := congrArg (fun f ↦ f.val.app (op V) m) h
  change ((pbcActualScalarRightIso g dA dB φY φX hφ).inv.app _).val.app (op V)
      (((pbcScalarAdjunction φX).unit.app _).val.app
        (op ((proEtaleBaseChange g).obj V))
        (((pbcActualModuleAdjunction g dA).unit.app M).val.app (op V) m)) =
    ((pbcActualScalarOrdinaryPullIso g dA dB φY φX hφ).hom.app M).val.app
      (op ((proEtaleBaseChange g).obj V))
      (((pbcActualModuleAdjunction g dB).unit.app _).val.app (op V)
        (((pbcScalarAdjunction φY).unit.app M).val.app (op V) m)) at h'
  have hδ (N : pbcModules X (pbcAdicCompletion X dB))
      (x : ((SheafOfModules.restrictScalars.{u + 1} (pbcActualCoefficientRingMap X φX) ⋙
        pbcActualModulePush g dA).obj N).val.obj (op V)) :
      ((pbcActualScalarRightIso g dA dB φY φX hφ).inv.app N).val.app (op V) x = x := by
    have h1 := (pbcActualScalarRightIso_exists g dA dB φY φX hφ).exists.choose_spec N (op V)
      (((pbcActualScalarRightIso g dA dB φY φX hφ).inv.app N).val.app (op V) x)
    have h2 := congrArg (fun f ↦ f.val.app (op V) x)
      ((pbcActualScalarRightIso g dA dB φY φX hφ).inv_hom_id_app N)
    exact h1.symm.trans h2
  have hA := (pbcActualModuleAdjunction_exists g dA).exists.choose_spec M V m
  have hB := (pbcActualModuleAdjunction_exists g dB).exists.choose_spec ((pbcExtend φY).obj M) V
    (pbcTensorSection φY M (op V) 1 m)
  rw [hδ, WeilConjectures.FdIntegralScalarForward.pbcScalarAdjunction_unit,
    WeilConjectures.FdIntegralScalarForward.pbcScalarAdjunction_unit] at h'
  erw [hA, hB] at h'
  exact h'.symm

end ActualScalar

/-- A natural isomorphism of module-valued functors whose forward map sends one section to
another sends it back under the inverse. -/
theorem pbcModules_inv_app_apply {C : Type*} [Category C] {T : Scheme.{u}}
    {R : Sheaf (ProEt.topology T) CommRingCat.{u + 1}} {G H : C ⥤ pbcModules T R}
    (e : G ≅ H) (c : C) (U : T.ProEtᵒᵖ) (x : (G.obj c).val.obj U) (y : (H.obj c).val.obj U)
    (h : (e.hom.app c).val.app U x = y) : (e.inv.app c).val.app U y = x := by
  rw [← h]
  exact congrArg (fun f ↦ f.val.app U x) (e.hom_inv_id_app c)

section Module

variable (l : ℕ) [Fact l.Prime]
variable (E F : Type u) [Field E] [Field F]
  [Algebra ℚ_[l] E] [Algebra ℚ_[l] F]
  [FiniteDimensional ℚ_[l] E] [FiniteDimensional ℚ_[l] F]
variable (i : E →ₐ[ℚ_[l]] F)
variable {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
  [Fact (∃ n : ℕ, topologicalKrullDim X ≤ n)]
  [Fact (∃ n : ℕ, topologicalKrullDim Y ≤ n)]
  [Fact (∀ x : X, IsUnit (l : X.presheaf.stalk x))]
  [Fact (∀ y : Y, IsUnit (l : Y.presheaf.stalk y))]
variable (g : X ⟶ Y)
  (sXE : RationalModuleRealization l E X) (sYE : RationalModuleRealization l E Y)
  (sXF : RationalModuleRealization l F X) (sYF : RationalModuleRealization l F Y)
  (aE : RationalRealizationPullbackComparison l E g sXE sYE)
  (aF : RationalRealizationPullbackComparison l F g sXF sYF)

omit [IsNoetherian Y] [Fact (∃ n : ℕ, topologicalKrullDim Y ≤ n)]
  [Fact (∀ y : Y, IsUnit (l : Y.presheaf.stalk y))] in
/-- Maps out of the rationalized scalar extension of an ordinary integral pullback are detected
on iterated unit generators. -/
theorem rationalMixedPull_hom_ext (M : pbcModules Y (pbcAdicCompletion Y (pbcIntegralDatum l E)))
    {N : pbcModules X (rationalCoefficientSheaf l X F)}
    (a b : (pbcExtend (rationalPullScalar l F sXF)).obj
      ((pbcExtend (pbcScalarCoefficientMap l E F i X)).obj
        ((pbcActualModulePull g (pbcIntegralDatum l E)).obj M)) ⟶ N)
    (H : ∀ (V : Y.ProEt) (m : M.val.obj (op V)),
      a.val.app (op ((proEtaleBaseChange g).obj V))
          (pbcTensorSection (rationalPullScalar l F sXF) _ (op ((proEtaleBaseChange g).obj V)) 1
            (pbcTensorSection (pbcScalarCoefficientMap l E F i X) _
              (op ((proEtaleBaseChange g).obj V)) 1
              (pbcActualModuleUnitSection g (pbcIntegralDatum l E) M V m))) =
        b.val.app (op ((proEtaleBaseChange g).obj V))
          (pbcTensorSection (rationalPullScalar l F sXF) _ (op ((proEtaleBaseChange g).obj V)) 1
            (pbcTensorSection (pbcScalarCoefficientMap l E F i X) _
              (op ((proEtaleBaseChange g).obj V)) 1
              (pbcActualModuleUnitSection g (pbcIntegralDatum l E) M V m)))) :
    a = b := by
  apply ((pbcScalarAdjunction (rationalPullScalar l F sXF)).homEquiv _ _).injective
  apply ((pbcScalarAdjunction (pbcScalarCoefficientMap l E F i X)).homEquiv _ _).injective
  apply ((pbcActualModuleAdjunction g (pbcIntegralDatum l E)).homEquiv _ _).injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  ext m
  simp only [Adjunction.homEquiv_unit]
  change a.val.app _ (((pbcScalarAdjunction (rationalPullScalar l F sXF)).unit.app _).val.app _
      (((pbcScalarAdjunction (pbcScalarCoefficientMap l E F i X)).unit.app _).val.app _
        (((pbcActualModuleAdjunction g (pbcIntegralDatum l E)).unit.app M).val.app V m))) =
    b.val.app _ (((pbcScalarAdjunction (rationalPullScalar l F sXF)).unit.app _).val.app _
      (((pbcScalarAdjunction (pbcScalarCoefficientMap l E F i X)).unit.app _).val.app _
        (((pbcActualModuleAdjunction g (pbcIntegralDatum l E)).unit.app M).val.app V m)))
  rw [WeilConjectures.FdIntegralScalarForward.pbcScalarAdjunction_unit,
    WeilConjectures.FdIntegralScalarForward.pbcScalarAdjunction_unit]
  erw [(pbcActualModuleAdjunction_exists g (pbcIntegralDatum l E)).exists.choose_spec M V.unop m]
  exact H V.unop m

/-- The square of ordinary module comparisons. -/
theorem rationalMixedOrdinary_module
    (M : pbcModules Y (pbcAdicCompletion Y (pbcIntegralDatum l E))) :
    (WeilConjectures.FdIntegralScalarForward.pbcExtendComp (pbcScalarCoefficientMap l E F i X)
        (rationalPullScalar l F sXF)
        (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X)
        (rationalBalancedCoefficient_square l E F i X sXE sXF)).hom.app
          ((pbcActualModulePull g (pbcIntegralDatum l E)).obj M) ≫
      (WeilConjectures.FdIntegralScalarForward.pbcExtendComp (rationalPullScalar l E sXE)
        (rationalBalancedCoefficient l E F i X)
        (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X) rfl).inv.app
          ((pbcActualModulePull g (pbcIntegralDatum l E)).obj M) ≫
      (pbcExtend (rationalBalancedCoefficient l E F i X)).map (aE.moduleComparison.hom.app M) ≫
      (rationalMixedOrdinary l E F i g aE.rationalCoefficient aF.rationalCoefficient
        (rationalMixedCoefficient_square l E F i g aE.rationalCoefficient aF.rationalCoefficient
          aE.rational_normalization aF.rational_normalization)).inv.app
        ((pbcExtend (rationalPullScalar l E sYE)).obj M) =
    (pbcExtend (rationalPullScalar l F sXF)).map
        ((pbcActualScalarOrdinaryPullIso g (pbcIntegralDatum l E) (pbcIntegralDatum l F)
          (pbcScalarCoefficientMap l E F i Y) (pbcScalarCoefficientMap l E F i X)
          (pbcScalarCoefficientStructureSquare l E F i g)).inv.app M) ≫
      aF.moduleComparison.hom.app ((pbcExtend (pbcScalarCoefficientMap l E F i Y)).obj M) ≫
      (rationalPullModule l F g aF.rationalCoefficient).map
        ((WeilConjectures.FdIntegralScalarForward.pbcExtendComp
          (pbcScalarCoefficientMap l E F i Y) (rationalPullScalar l F sYF)
          (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y)
          (rationalBalancedCoefficient_square l E F i Y sYE sYF)).hom.app M ≫
        (WeilConjectures.FdIntegralScalarForward.pbcExtendComp (rationalPullScalar l E sYE)
          (rationalBalancedCoefficient l E F i Y)
          (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y) rfl).inv.app
            M) := by
  apply rationalMixedPull_hom_ext l E F i g sXF M
  intro V m
  have hrcu (G : Type u) [Field G] [Algebra ℚ_[l] G] [FiniteDimensional ℚ_[l] G]
      (c : (proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
        (rationalCoefficientSheaf l Y G) ⟶ rationalCoefficientSheaf l X G)
      (N : pbcModules Y (rationalCoefficientSheaf l Y G)) (n : N.val.obj (op V)) :
      pbcTensorSection c
        ((proEtaleRingModulePullback g (rationalCoefficientSheaf l Y G)
          ((proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
            (rationalCoefficientSheaf l Y G)) (Iso.refl _)).obj N)
        (op ((proEtaleBaseChange g).obj V)) 1
        (proEtaleRingModuleUnitSection g (rationalCoefficientSheaf l Y G)
          ((proEtaleSheafInverseImage g CommRingCat.{u + 1}).obj
            (rationalCoefficientSheaf l Y G)) (Iso.refl _) N V n) =
      rationalCoherenceUnit l G g c N V n := by
    unfold rationalCoherenceUnit
    rfl
  have hmE := aE.module_unit M V m
  have hmF := aF.module_unit ((pbcExtend (pbcScalarCoefficientMap l E F i Y)).obj M) V
    (pbcTensorSection (pbcScalarCoefficientMap l E F i Y) M (op V) 1 m)
  rw [hrcu] at hmE hmF
  have hord := pbcModules_inv_app_apply _ _ _ _ _
    (rationalMixedOrdinary_unit l E F i g aE.rationalCoefficient aF.rationalCoefficient
      (rationalMixedCoefficient_square l E F i g aE.rationalCoefficient aF.rationalCoefficient
        aE.rational_normalization aF.rational_normalization)
      ((pbcExtend (rationalPullScalar l E sYE)).obj M) V
      (pbcTensorSection (rationalPullScalar l E sYE) M (op V) 1 m))
  have hcI := pbcModules_inv_app_apply _ _ _ _ _
    (pbcActualScalarOrdinaryPullIso_unit g (pbcIntegralDatum l E) (pbcIntegralDatum l F)
      (pbcScalarCoefficientMap l E F i Y) (pbcScalarCoefficientMap l E F i X)
      (pbcScalarCoefficientStructureSquare l E F i g) M V m)
  have hTX := pbcModules_inv_app_apply _ _ _ _ _
    (WeilConjectures.FdIntegralScalarForward.pbcExtendComp_tensor (rationalPullScalar l E sXE)
      (rationalBalancedCoefficient l E F i X)
      (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X) rfl
      ((pbcActualModulePull g (pbcIntegralDatum l E)).obj M) (op ((proEtaleBaseChange g).obj V))
      (pbcActualModuleUnitSection g (pbcIntegralDatum l E) M V m))
  have hTY := pbcModules_inv_app_apply _ _ _ _ _
    (WeilConjectures.FdIntegralScalarForward.pbcExtendComp_tensor (rationalPullScalar l E sYE)
      (rationalBalancedCoefficient l E F i Y)
      (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y) rfl M (op V) m)
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  erw [WeilConjectures.FdIntegralScalarForward.pbcExtendComp_tensor
    (pbcScalarCoefficientMap l E F i X)
    (rationalPullScalar l F sXF)
    (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X)
    (rationalBalancedCoefficient_square l E F i X sXE sXF)
    ((pbcActualModulePull g (pbcIntegralDatum l E)).obj M) (op ((proEtaleBaseChange g).obj V))
    (pbcActualModuleUnitSection g (pbcIntegralDatum l E) M V m)]
  erw [hTX,
    WeilConjectures.FdIntegralScalarForward.pbcTensor_map (rationalBalancedCoefficient l E F i X)
      (aE.moduleComparison.hom.app M) (op ((proEtaleBaseChange g).obj V)) 1,
    hmE, hord,
    WeilConjectures.FdIntegralScalarForward.pbcTensor_map (rationalPullScalar l F sXF)
      ((pbcActualScalarOrdinaryPullIso g (pbcIntegralDatum l E) (pbcIntegralDatum l F)
        (pbcScalarCoefficientMap l E F i Y) (pbcScalarCoefficientMap l E F i X)
        (pbcScalarCoefficientStructureSquare l E F i g)).inv.app M)
      (op ((proEtaleBaseChange g).obj V)) 1,
    hcI, hmF]
  erw [rationalPullModule_map_unit]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  erw [WeilConjectures.FdIntegralScalarForward.pbcExtendComp_tensor
    (pbcScalarCoefficientMap l E F i Y) (rationalPullScalar l F sYF)
    (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y)
    (rationalBalancedCoefficient_square l E F i Y sYE sYF) M (op V) m, hTY]
  rfl

/-- The mixed derived comparison of the given dependency records. -/
abbrev rationalMixedRecordZeta :=
  rationalMixedZeta l E F i g aE.rationalCoefficient aF.rationalCoefficient
    aE.rational_normalization aF.rational_normalization
    (rationalMixedCoefficient_square l E F i g aE.rationalCoefficient aF.rationalCoefficient
      aE.rational_normalization aF.rational_normalization)

/-- The left side of the mixed square, composed with the computation counits, on a
representative. -/
theorem rationalMixedOrdinaryCompatibility_kflat_left
    (P : CochainComplex (pbcModules Y (pbcAdicCompletion Y (pbcIntegralDatum l E))) ℤ) :
    ((rationalBalancedS l E F i X sXE sXF ((pbcActualDerivedPull g
        (pbcIntegralDatum l E)).obj (DerivedCategory.Q.obj P))).hom ≫
      (rationalBalancedT l E F i X sXE
        ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj (DerivedCategory.Q.obj P))).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (aE.ordinaryComparison.hom.app (DerivedCategory.Q.obj P)) ≫
      (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.app
        ((pbcDerivedExtend (rationalPullScalar l E sYE)).obj (DerivedCategory.Q.obj P))) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        ((pbcDerivedExtend (rationalBalancedCoefficient l E F i Y)).map
          (pbcComplexCounit (rationalPullScalar l E sYE) P)) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        (pbcComplexCounit (rationalBalancedCoefficient l E F i Y)
          (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) ≫
      rationalPullComplexCounit l F g aF.rationalCoefficient
        (((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex (.up ℤ)).obj
          (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) =
      (pbcDerivedExtend (rationalPullScalar l F sXF)).map
          ((pbcEmbeddingAmbientTensor l E F i X).map
            (pbcActualPullComplexCounit g (pbcIntegralDatum l E) P)) ≫
        (pbcDerivedExtend (rationalPullScalar l F sXF)).map
          (pbcComplexCounit (pbcScalarCoefficientMap l E F i X)
            (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
              (.up ℤ)).obj P)) ≫
        pbcComplexCounit (rationalPullScalar l F sXF)
          (((pbcExtend (pbcScalarCoefficientMap l E F i X)).mapHomologicalComplex (.up ℤ)).obj
            (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
              (.up ℤ)).obj P)) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (WeilConjectures.FdIntegralScalarForward.pbcExtendComp
            (pbcScalarCoefficientMap l E F i X) (rationalPullScalar l F sXF)
            (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X)
            (rationalBalancedCoefficient_square l E F i X sXE sXF)) (.up ℤ)).hom.app
              (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
                (.up ℤ)).obj P) ≫
          (NatIso.mapHomologicalComplex
            (WeilConjectures.FdIntegralScalarForward.pbcExtendComp (rationalPullScalar l E sXE)
              (rationalBalancedCoefficient l E F i X)
              (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X) rfl)
            (.up ℤ)).inv.app
              (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
                (.up ℤ)).obj P) ≫
          ((pbcExtend (rationalBalancedCoefficient l E F i X)).mapHomologicalComplex (.up ℤ)).map
            ((NatIso.mapHomologicalComplex aE.moduleComparison (.up ℤ)).hom.app P) ≫
          (NatIso.mapHomologicalComplex
            (rationalMixedOrdinary l E F i g aE.rationalCoefficient aF.rationalCoefficient
              (rationalMixedCoefficient_square l E F i g aE.rationalCoefficient
                aF.rationalCoefficient aE.rational_normalization aF.rational_normalization))
            (.up ℤ)).inv.app
              (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj
                P)) := by
  have hN1X := pbcReductionNormalization_counit (pbcScalarCoefficientMap l E F i X)
    (rationalPullScalar l F sXF)
    (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X)
    (rationalBalancedCoefficient_square l E F i X sXE sXF)
    (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex (.up ℤ)).obj P)
  have hN2X := pbcReductionNormalization_counit (rationalPullScalar l E sXE)
    (rationalBalancedCoefficient l E F i X)
    (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X) rfl
    (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex (.up ℤ)).obj P)
  have hN3E := aE.derived_normalization P
  have hN4 := rationalMixedZeta_normalization l E F i g aE.rationalCoefficient
    aF.rationalCoefficient aE.rational_normalization aF.rational_normalization
    (rationalMixedCoefficient_square l E F i g aE.rationalCoefficient aF.rationalCoefficient
      aE.rational_normalization aF.rational_normalization)
    (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)
  have hζ := (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.naturality
    (pbcComplexCounit (rationalPullScalar l E sYE) P)
  simp only [Functor.comp_map] at hζ
  have hN4' : (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.app
        (DerivedCategory.Q.obj
          (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        (pbcComplexCounit (rationalBalancedCoefficient l E F i Y)
          (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) ≫
      rationalPullComplexCounit l F g aF.rationalCoefficient
        (((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex (.up ℤ)).obj
          (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) =
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (rationalPullComplexCounit l E g aE.rationalCoefficient
          (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) ≫
      pbcComplexCounit (rationalBalancedCoefficient l E F i X)
        (((rationalPullModule l E g aE.rationalCoefficient).mapHomologicalComplex (.up ℤ)).obj
          (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) ≫
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
        (rationalMixedOrdinary l E F i g aE.rationalCoefficient aF.rationalCoefficient
          (rationalMixedCoefficient_square l E F i g aE.rationalCoefficient aF.rationalCoefficient
            aE.rational_normalization aF.rational_normalization)) (.up ℤ)).inv.app
          (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) := by
    rw [← cancel_epi ((rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).inv.app _),
      Iso.inv_hom_id_app_assoc, reassoc_of% hN4, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hN3E' := congrArg (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map hN3E
  simp only [Functor.map_comp] at hN3E'
  have hcb := pbcComplexCounit_naturality (rationalBalancedCoefficient l E F i X)
    (P := ((rationalPullModule l E g aE.rationalCoefficient).mapHomologicalComplex (.up ℤ)).obj
      (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P))
    (P' := ((pbcExtend (rationalPullScalar l E sXE)).mapHomologicalComplex (.up ℤ)).obj
      (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex (.up ℤ)).obj P))
    ((NatIso.mapHomologicalComplex aE.moduleComparison (.up ℤ)).hom.app P)
  have hTnat := rationalBalancedDerivedNaturality (rationalPullScalar l E sXE)
    (rationalBalancedCoefficient l E F i X)
    (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X) rfl
    (pbcActualPullComplexCounit g (pbcIntegralDatum l E) P)
  have hT'' : (rationalBalancedT l E F i X sXE ((pbcActualDerivedPull g
        (pbcIntegralDatum l E)).obj (DerivedCategory.Q.obj P))).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        ((pbcDerivedExtend (rationalPullScalar l E sXE)).map
          (pbcActualPullComplexCounit g (pbcIntegralDatum l E) P)) =
      (pbcDerivedExtend (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X)).map
          (pbcActualPullComplexCounit g (pbcIntegralDatum l E) P) ≫
        (rationalBalancedT l E F i X sXE (DerivedCategory.Q.obj
          (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
            (.up ℤ)).obj P))).inv := by
    rw [Iso.inv_comp_eq]
    dsimp only [rationalBalancedT]
    rw [← reassoc_of% hTnat, Iso.hom_inv_id, Category.comp_id]
  have hN2X' : (rationalBalancedT l E F i X sXE (DerivedCategory.Q.obj
        (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
          (.up ℤ)).obj P))).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (pbcComplexCounit (rationalPullScalar l E sXE)
          (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
            (.up ℤ)).obj P)) ≫
      pbcComplexCounit (rationalBalancedCoefficient l E F i X)
        (((pbcExtend (rationalPullScalar l E sXE)).mapHomologicalComplex (.up ℤ)).obj
          (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
            (.up ℤ)).obj P)) =
      pbcComplexCounit (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X)
          (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
            (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (WeilConjectures.FdIntegralScalarForward.pbcExtendComp (rationalPullScalar l E sXE)
            (rationalBalancedCoefficient l E F i X)
            (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X) rfl)
          (.up ℤ)).inv.app
            (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
              (.up ℤ)).obj P)) := by
    rw [Iso.inv_comp_eq]
    dsimp only [rationalBalancedT]
    rw [reassoc_of% hN2X, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hSnat := rationalBalancedDerivedNaturality (pbcScalarCoefficientMap l E F i X)
    (rationalPullScalar l F sXF)
    (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X)
    (rationalBalancedCoefficient_square l E F i X sXE sXF)
    (pbcActualPullComplexCounit g (pbcIntegralDatum l E) P)
  simp only [Category.assoc]
  rw [← reassoc_of% hζ]
  rw [hN4']
  rw [reassoc_of% hN3E', reassoc_of% hcb,
    reassoc_of% hT'', reassoc_of% hN2X']
  dsimp only [rationalBalancedS]
  rw [← reassoc_of% hSnat, reassoc_of% hN1X]
  simp only [Functor.map_comp]

/-- The mixed square of ordinary derived comparisons on a flat K-flat representative. -/
theorem rationalMixedOrdinaryCompatibility_kflat
    (P : CochainComplex (pbcModules Y (pbcAdicCompletion Y (pbcIntegralDatum l E))) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (R := pbcAdicCompletion Y (pbcIntegralDatum l E)) P)
    (hf : ∀ n : ℤ, SheafOfModules.IsFlatOnSite.{u + 1, u, u + 1, u + 1}
      (R := pbcAdicCompletion Y (pbcIntegralDatum l E)) (P.X n)) :
    (rationalBalancedS l E F i X sXE sXF ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj
        (DerivedCategory.Q.obj P))).hom ≫
      (rationalBalancedT l E F i X sXE
        ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj (DerivedCategory.Q.obj P))).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (aE.ordinaryComparison.hom.app (DerivedCategory.Q.obj P)) ≫
      (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.app
        ((pbcDerivedExtend (rationalPullScalar l E sYE)).obj (DerivedCategory.Q.obj P)) =
    (pbcDerivedExtend (rationalPullScalar l F sXF)).map
        ((pbcScalarOrdinaryPullIso l E F i g).inv.app (DerivedCategory.Q.obj P)) ≫
      aF.ordinaryComparison.hom.app
        ((pbcEmbeddingAmbientTensor l E F i Y).obj (DerivedCategory.Q.obj P)) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        ((rationalBalancedS l E F i Y sYE sYF (DerivedCategory.Q.obj P)).hom ≫
          (rationalBalancedT l E F i Y sYE (DerivedCategory.Q.obj P)).inv) := by
  have hN1Y := pbcReductionNormalization_counit (pbcScalarCoefficientMap l E F i Y)
    (rationalPullScalar l F sYF)
    (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y)
    (rationalBalancedCoefficient_square l E F i Y sYE sYF) P
  have hN2Y := pbcReductionNormalization_counit (rationalPullScalar l E sYE)
    (rationalBalancedCoefficient l E F i Y)
    (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y) rfl P
  have hN3F := aF.derived_normalization
    (((pbcExtend (pbcScalarCoefficientMap l E F i Y)).mapHomologicalComplex (.up ℤ)).obj P)
  have hN5 : (pbcScalarOrdinaryPullIso l E F i g).hom.app (DerivedCategory.Q.obj P) ≫
      (pbcEmbeddingAmbientTensor l E F i X).map
        (pbcActualPullComplexCounit g (pbcIntegralDatum l E) P) ≫
      pbcComplexCounit (pbcScalarCoefficientMap l E F i X)
        (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex (.up ℤ)).obj P) =
      (pbcActualDerivedPull g (pbcIntegralDatum l F)).map
        (pbcComplexCounit (pbcScalarCoefficientMap l E F i Y) P) ≫
      pbcActualPullComplexCounit g (pbcIntegralDatum l F)
        (((pbcExtend (pbcScalarCoefficientMap l E F i Y)).mapHomologicalComplex
          (.up ℤ)).obj P) ≫
      DerivedCategory.Q.map ((pbcActualScalarOrdinaryPullComplexIso g (pbcIntegralDatum l E)
        (pbcIntegralDatum l F) (pbcScalarCoefficientMap l E F i Y)
        (pbcScalarCoefficientMap l E F i X)
        (pbcScalarCoefficientStructureSquare l E F i g)).hom.app P) := by
    unfold pbcScalarOrdinaryPullIso
    exact (pbcActualScalarDerivedPullIso_exists g _ _ _ _ _).exists.choose_spec P hP hf
  have hN2Y' : (rationalBalancedT l E F i Y sYE (DerivedCategory.Q.obj P)).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i Y)).map
        (pbcComplexCounit (rationalPullScalar l E sYE) P) ≫
      pbcComplexCounit (rationalBalancedCoefficient l E F i Y)
        (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P) =
      pbcComplexCounit (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y) P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (WeilConjectures.FdIntegralScalarForward.pbcExtendComp (rationalPullScalar l E sYE)
            (rationalBalancedCoefficient l E F i Y)
            (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y) rfl)
          (.up ℤ)).inv.app P) := by
    rw [Iso.inv_comp_eq]
    dsimp only [rationalBalancedT]
    rw [reassoc_of% hN2Y, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hY : (rationalBalancedS l E F i Y sYE sYF (DerivedCategory.Q.obj P)).hom ≫
      (rationalBalancedT l E F i Y sYE (DerivedCategory.Q.obj P)).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i Y)).map
        (pbcComplexCounit (rationalPullScalar l E sYE) P) ≫
      pbcComplexCounit (rationalBalancedCoefficient l E F i Y)
        (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P) =
      (pbcDerivedExtend (rationalPullScalar l F sYF)).map
          (pbcComplexCounit (pbcScalarCoefficientMap l E F i Y) P) ≫
        pbcComplexCounit (rationalPullScalar l F sYF)
          (((pbcExtend (pbcScalarCoefficientMap l E F i Y)).mapHomologicalComplex
            (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (WeilConjectures.FdIntegralScalarForward.pbcExtendComp
            (pbcScalarCoefficientMap l E F i Y) (rationalPullScalar l F sYF)
            (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y)
            (rationalBalancedCoefficient_square l E F i Y sYE sYF)) (.up ℤ)).hom.app P) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
          (WeilConjectures.FdIntegralScalarForward.pbcExtendComp (rationalPullScalar l E sYE)
            (rationalBalancedCoefficient l E F i Y)
            (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y) rfl)
          (.up ℤ)).inv.app P) := by
    rw [hN2Y']
    dsimp only [rationalBalancedS]
    rw [reassoc_of% hN1Y]
  have hY' := congrArg (rationalPullDerived l F g aF.rationalCoefficient).map hY
  simp only [Functor.map_comp] at hY'
  have hrT := rationalPullComplexCounit_naturality l F g aF.rationalCoefficient
    (P := ((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex (.up ℤ)).obj
      (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P))
    (P' := ((pbcExtend (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y)
      ).mapHomologicalComplex (.up ℤ)).obj P)
    ((NatIso.mapHomologicalComplex
      (WeilConjectures.FdIntegralScalarForward.pbcExtendComp (rationalPullScalar l E sYE)
        (rationalBalancedCoefficient l E F i Y)
        (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y) rfl)
      (.up ℤ)).inv.app P)
  have hrS := rationalPullComplexCounit_naturality l F g aF.rationalCoefficient
    (P := ((pbcExtend (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y)
      ).mapHomologicalComplex (.up ℤ)).obj P)
    (P' := ((pbcExtend (rationalPullScalar l F sYF)).mapHomologicalComplex (.up ℤ)).obj
      (((pbcExtend (pbcScalarCoefficientMap l E F i Y)).mapHomologicalComplex (.up ℤ)).obj P))
    ((NatIso.mapHomologicalComplex
      (WeilConjectures.FdIntegralScalarForward.pbcExtendComp
        (pbcScalarCoefficientMap l E F i Y) (rationalPullScalar l F sYF)
        (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y)
        (rationalBalancedCoefficient_square l E F i Y sYE sYF)) (.up ℤ)).hom.app P)
  have hOC := aF.ordinaryComparison.hom.naturality
    (pbcComplexCounit (pbcScalarCoefficientMap l E F i Y) P)
  simp only [Functor.comp_map] at hOC
  have hN5' : (pbcScalarOrdinaryPullIso l E F i g).inv.app (DerivedCategory.Q.obj P) ≫
      (pbcActualDerivedPull g (pbcIntegralDatum l F)).map
        (pbcComplexCounit (pbcScalarCoefficientMap l E F i Y) P) ≫
      pbcActualPullComplexCounit g (pbcIntegralDatum l F)
        (((pbcExtend (pbcScalarCoefficientMap l E F i Y)).mapHomologicalComplex (.up ℤ)).obj P) =
      (pbcEmbeddingAmbientTensor l E F i X).map
          (pbcActualPullComplexCounit g (pbcIntegralDatum l E) P) ≫
        pbcComplexCounit (pbcScalarCoefficientMap l E F i X)
          (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex
            (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((pbcActualScalarOrdinaryPullComplexIso g (pbcIntegralDatum l E)
          (pbcIntegralDatum l F) (pbcScalarCoefficientMap l E F i Y)
          (pbcScalarCoefficientMap l E F i X)
          (pbcScalarCoefficientStructureSquare l E F i g)).inv.app P) := by
    rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, reassoc_of% hN5, ← Functor.map_comp,
      Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hN5'' := congrArg (pbcDerivedExtend (rationalPullScalar l F sXF)).map hN5'
  simp only [Functor.map_comp] at hN5''
  have hcσ := pbcComplexCounit_naturality (rationalPullScalar l F sXF)
    (P := ((pbcActualModulePull g (pbcIntegralDatum l F)).mapHomologicalComplex (.up ℤ)).obj
      (((pbcExtend (pbcScalarCoefficientMap l E F i Y)).mapHomologicalComplex (.up ℤ)).obj P))
    (P' := ((pbcExtend (pbcScalarCoefficientMap l E F i X)).mapHomologicalComplex (.up ℤ)).obj
      (((pbcActualModulePull g (pbcIntegralDatum l E)).mapHomologicalComplex (.up ℤ)).obj P))
    ((pbcActualScalarOrdinaryPullComplexIso g (pbcIntegralDatum l E)
      (pbcIntegralDatum l F) (pbcScalarCoefficientMap l E F i Y)
      (pbcScalarCoefficientMap l E F i X)
      (pbcScalarCoefficientStructureSquare l E F i g)).inv.app P)
  have := pbcComplexCounit_isIso (rationalPullScalar l E sYE) P hP
  have := pbcComplexCounit_isIso (rationalBalancedCoefficient l E F i Y)
    (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)
    (scalar_good Y (rationalPullScalar l E sYE) P hP hf)
  have := rationalPullComplexCounit_isIso l F g aF.rationalCoefficient aF.rational_normalization
    (((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex (.up ℤ)).obj
      (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P))
  rw [← cancel_mono ((rationalPullDerived l F g aF.rationalCoefficient).map
      ((pbcDerivedExtend (rationalBalancedCoefficient l E F i Y)).map
        (pbcComplexCounit (rationalPullScalar l E sYE) P)) ≫
    (rationalPullDerived l F g aF.rationalCoefficient).map
      (pbcComplexCounit (rationalBalancedCoefficient l E F i Y)
        (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P)) ≫
    rationalPullComplexCounit l F g aF.rationalCoefficient
      (((pbcExtend (rationalBalancedCoefficient l E F i Y)).mapHomologicalComplex (.up ℤ)).obj
        (((pbcExtend (rationalPullScalar l E sYE)).mapHomologicalComplex (.up ℤ)).obj P))),
    rationalMixedOrdinaryCompatibility_kflat_left l E F i g sXE sYE sXF sYF aE aF P]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hY', hrT, reassoc_of% hrS, ← reassoc_of% hOC, reassoc_of% hN3F,
    reassoc_of% hN5'',
    reassoc_of% hcσ]
  congr 1
  congr 1
  congr 1
  simp only [← Functor.map_comp]
  congr 1
  ext k : 1
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatIso.mapHomologicalComplex_hom_app_f, NatIso.mapHomologicalComplex_inv_app_f,
    pbcActualScalarOrdinaryPullComplexIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.mapHomologicalComplexCompIso_hom_app_f, Functor.mapHomologicalComplexCompIso_inv_app_f]
  simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
  exact rationalMixedOrdinary_module l E F i g sXE sYE sXF sYF aE aF (P.X k)

omit [Fact l.Prime] in
/-- Two natural families agreeing at one object agree at every isomorphic object. -/
theorem rationalMixed_eq_of_iso {C D : Type*} [Category C] [Category D] (Φ Ψ : C ⥤ D)
    (f f' : ∀ A, Φ.obj A ⟶ Ψ.obj A)
    (hf : ∀ {A B : C} (h : A ⟶ B), Φ.map h ≫ f B = f A ≫ Ψ.map h)
    (hf' : ∀ {A B : C} (h : A ⟶ B), Φ.map h ≫ f' B = f' A ≫ Ψ.map h)
    {A B : C} (e : A ≅ B) (h : f A = f' A) : f B = f' B := by
  rw [← cancel_epi (Φ.map e.hom), hf, hf', h]

/-- The left side of the mixed square is natural. -/
theorem rationalMixedOrdinaryLeft_naturality {A B : PbcCompletedDerived Y (pbcIntegralDatum l E)}
    (h : A ⟶ B) :
    (pbcDerivedExtend (rationalPullScalar l F sXF)).map ((pbcEmbeddingAmbientTensor l E F i X).map
        ((pbcActualDerivedPull g (pbcIntegralDatum l E)).map h)) ≫
      (rationalBalancedS l E F i X sXE sXF ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj
        B)).hom ≫
      (rationalBalancedT l E F i X sXE ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj
        B)).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (aE.ordinaryComparison.hom.app B) ≫
      (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.app
        ((pbcDerivedExtend (rationalPullScalar l E sYE)).obj B) =
    ((rationalBalancedS l E F i X sXE sXF ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj
        A)).hom ≫
      (rationalBalancedT l E F i X sXE ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj
        A)).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (aE.ordinaryComparison.hom.app A) ≫
      (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.app
        ((pbcDerivedExtend (rationalPullScalar l E sYE)).obj A)) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        ((pbcDerivedExtend (rationalBalancedCoefficient l E F i Y)).map
          ((pbcDerivedExtend (rationalPullScalar l E sYE)).map h)) := by
  have hS := rationalBalancedDerivedNaturality (pbcScalarCoefficientMap l E F i X)
    (rationalPullScalar l F sXF)
    (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X)
    (rationalBalancedCoefficient_square l E F i X sXE sXF)
    ((pbcActualDerivedPull g (pbcIntegralDatum l E)).map h)
  have hT := rationalBalancedDerivedNaturality (rationalPullScalar l E sXE)
    (rationalBalancedCoefficient l E F i X)
    (rationalPullScalar l E sXE ≫ rationalBalancedCoefficient l E F i X) rfl
    ((pbcActualDerivedPull g (pbcIntegralDatum l E)).map h)
  have hT' : (pbcDerivedExtend (rationalPullScalar l E sXE ≫
        rationalBalancedCoefficient l E F i X)).map
        ((pbcActualDerivedPull g (pbcIntegralDatum l E)).map h) ≫
      (rationalBalancedT l E F i X sXE ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj
        B)).inv =
      (rationalBalancedT l E F i X sXE ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj
        A)).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        ((pbcDerivedExtend (rationalPullScalar l E sXE)).map
          ((pbcActualDerivedPull g (pbcIntegralDatum l E)).map h)) := by
    rw [Iso.eq_inv_comp]
    dsimp only [rationalBalancedT]
    rw [← reassoc_of% hT, Iso.hom_inv_id, Category.comp_id]
  have hO := aE.ordinaryComparison.hom.naturality h
  simp only [Functor.comp_map] at hO
  have hO' := congrArg (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map hO
  simp only [Functor.map_comp] at hO'
  have hζ := (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.naturality
    ((pbcDerivedExtend (rationalPullScalar l E sYE)).map h)
  simp only [Functor.comp_map] at hζ
  dsimp only [rationalBalancedS] at hS ⊢
  rw [reassoc_of% hS, reassoc_of% hT', reassoc_of% hO', hζ]
  simp only [Category.assoc]

/-- The right side of the mixed square is natural. -/
theorem rationalMixedOrdinaryRight_naturality
    {A B : PbcCompletedDerived Y (pbcIntegralDatum l E)} (h : A ⟶ B) :
    (pbcDerivedExtend (rationalPullScalar l F sXF)).map ((pbcEmbeddingAmbientTensor l E F i X).map
        ((pbcActualDerivedPull g (pbcIntegralDatum l E)).map h)) ≫
      (pbcDerivedExtend (rationalPullScalar l F sXF)).map
        ((pbcScalarOrdinaryPullIso l E F i g).inv.app B) ≫
      aF.ordinaryComparison.hom.app ((pbcEmbeddingAmbientTensor l E F i Y).obj B) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        ((rationalBalancedS l E F i Y sYE sYF B).hom ≫ (rationalBalancedT l E F i Y sYE B).inv) =
    ((pbcDerivedExtend (rationalPullScalar l F sXF)).map
        ((pbcScalarOrdinaryPullIso l E F i g).inv.app A) ≫
      aF.ordinaryComparison.hom.app ((pbcEmbeddingAmbientTensor l E F i Y).obj A) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        ((rationalBalancedS l E F i Y sYE sYF A).hom ≫
          (rationalBalancedT l E F i Y sYE A).inv)) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        ((pbcDerivedExtend (rationalBalancedCoefficient l E F i Y)).map
          ((pbcDerivedExtend (rationalPullScalar l E sYE)).map h)) := by
  have hγ := (pbcScalarOrdinaryPullIso l E F i g).inv.naturality h
  simp only [Functor.comp_map] at hγ
  have hγ' := congrArg (pbcDerivedExtend (rationalPullScalar l F sXF)).map hγ
  simp only [Functor.map_comp] at hγ'
  have hO := aF.ordinaryComparison.hom.naturality ((pbcEmbeddingAmbientTensor l E F i Y).map h)
  simp only [Functor.comp_map] at hO
  have hS := rationalBalancedDerivedNaturality (pbcScalarCoefficientMap l E F i Y)
    (rationalPullScalar l F sYF)
    (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y)
    (rationalBalancedCoefficient_square l E F i Y sYE sYF) h
  have hT := rationalBalancedDerivedNaturality (rationalPullScalar l E sYE)
    (rationalBalancedCoefficient l E F i Y)
    (rationalPullScalar l E sYE ≫ rationalBalancedCoefficient l E F i Y) rfl h
  have hST : (pbcDerivedExtend (rationalPullScalar l F sYF)).map
        ((pbcEmbeddingAmbientTensor l E F i Y).map h) ≫
      (rationalBalancedS l E F i Y sYE sYF B).hom ≫ (rationalBalancedT l E F i Y sYE B).inv =
      ((rationalBalancedS l E F i Y sYE sYF A).hom ≫ (rationalBalancedT l E F i Y sYE A).inv) ≫
        (pbcDerivedExtend (rationalBalancedCoefficient l E F i Y)).map
          ((pbcDerivedExtend (rationalPullScalar l E sYE)).map h) := by
    dsimp only [rationalBalancedS, rationalBalancedT]
    rw [reassoc_of% hS]
    simp only [Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, ← reassoc_of% hT, Iso.hom_inv_id, Category.comp_id]
  have hST' := congrArg (rationalPullDerived l F g aF.rationalCoefficient).map hST
  simp only [Functor.map_comp] at hST'
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hγ', reassoc_of% hO, hST']
  simp only [Category.assoc]

/-- The mixed square of ordinary derived comparisons, on all ambient complexes. -/
theorem rationalMixedOrdinaryCompatibility
    (A : PbcCompletedDerived Y (pbcIntegralDatum l E)) :
    (rationalBalancedS l E F i X sXE sXF
        ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj A)).hom ≫
      (rationalBalancedT l E F i X sXE
        ((pbcActualDerivedPull g (pbcIntegralDatum l E)).obj A)).inv ≫
      (pbcDerivedExtend (rationalBalancedCoefficient l E F i X)).map
        (aE.ordinaryComparison.hom.app A) ≫
      (rationalMixedRecordZeta l E F i g sXE sYE sXF sYF aE aF).hom.app
        ((pbcDerivedExtend (rationalPullScalar l E sYE)).obj A) =
    (pbcDerivedExtend (rationalPullScalar l F sXF)).map
        ((pbcScalarOrdinaryPullIso l E F i g).inv.app A) ≫
      aF.ordinaryComparison.hom.app ((pbcEmbeddingAmbientTensor l E F i Y).obj A) ≫
      (rationalPullDerived l F g aF.rationalCoefficient).map
        ((rationalBalancedS l E F i Y sYE sYF A).hom ≫
          (rationalBalancedT l E F i Y sYE A).inv) := by
  let : HasSheafify (ProEt.topology Y) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} Y
  let : (ProEt.topology Y).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} Y
  let : EssentiallySmall.{u + 1} Y.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  obtain ⟨P, s, hP, hf, hs, -⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients
      (DerivedCategory.Q.objPreimage A)
  have : IsIso (DerivedCategory.Q.map s) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := pbcModules Y
      (pbcAdicCompletion Y (pbcIntegralDatum l E))) s).2 hs
  refine rationalMixed_eq_of_iso
    (pbcActualDerivedPull g (pbcIntegralDatum l E) ⋙ pbcEmbeddingAmbientTensor l E F i X ⋙
      pbcDerivedExtend (rationalPullScalar l F sXF))
    (pbcDerivedExtend (rationalPullScalar l E sYE) ⋙
      pbcDerivedExtend (rationalBalancedCoefficient l E F i Y) ⋙
      rationalPullDerived l F g aF.rationalCoefficient) _ _
    (rationalMixedOrdinaryLeft_naturality l E F i g sXE sYE sXF sYF aE aF)
    (rationalMixedOrdinaryRight_naturality l E F i g sYE sXF sYF aF)
    (asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso A)
    (rationalMixedOrdinaryCompatibility_kflat l E F i g sXE sYE sXF sYF aE aF P hP
      (fun n ↦ (exactFunctor _ _).prop_of_iso
        (SheafOfModules.siteSheafTensorRightIso (pbcAdicCompletion Y (pbcIntegralDatum l E))
          (P.X n)).symm (hf n)))

end Module

end AlgebraicGeometry.Scheme
