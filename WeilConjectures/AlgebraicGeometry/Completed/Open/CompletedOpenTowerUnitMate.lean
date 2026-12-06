/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cbc.CbcOpenSquareUnit
public import WeilConjectures.AlgebraicGeometry.Strict.Tower.StrictTowerRealizationComparisons
public import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedReductionPullbackSquare
public import WeilConjectures.CategoryTheory.UnboundedExactTower.UnboundedExactAdjunctionSquare
import all WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedDirectImageLimits
import all WeilConjectures.AlgebraicGeometry.CompletedOpenFiniteTranspose.CompletedOpenFiniteTransposeCoherence
import WeilConjectures.AlgebraicGeometry.StrictTowerRingedSquare.ProEtaleRingedSquareLocalization
import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedPullbackReflection

/-!
# The completed open exchange as a derived limit of the tower unit-mate

For an open-immersion square `v ≫ j = j' ≫ g`, the strict tower pullback square for completed
coefficients has a unit-mate `cbcTowerOpenExchangeInv` for the open extensions of strict towers.
Its derived inverse limit, preceded by the constant-diagram limit comparison of `j'_!` and
followed by the inverse quotient/open comparison, is a left inverse of the completed open exchange
(`cbcDatumCompletedExchange_comp_cbcCompletedOpenExchangeInv`).

## Implementation details

By the reflection property of the ordinary-to-completed comparison, it suffices to check the
identity after precomposing with that comparison. Transposing along the constant-tower
adjunction, this reduces to the statement that on constant towers the tower unit-mate is the
constant tower of the ordinary unit-mate (`cbcTowerOpenExchangeInv_constant`), an instance of the
cube of unit-mates `mateEquiv_symm_cube` for the constant-tower functors, and to the compatibility
of the quotient/open comparison with the strict quotient augmentations
(`cbcRealizationReductionInv_augmentation`).

The module and tower pullback squares are restated with the pullback functors of `d`
(`cbcModulePullSquare`, `cbcTowerPullSquare`), so that the derived cubes of exact functors apply
without presentation changes.

## References

* Stacks Project, Tags 03DI, 091N, 099N
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
attribute [-instance] WeilConjectures.SemilinearSections.moduleAbelian
  WeilConjectures.SemilinearSections.hasDerived CategoryTheory.flatConstantModulesAbelian
universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
variable {U' U T' T : Scheme.{u}} {v : U' ⟶ U} {j' : U' ⟶ T'}
  {j : U ⟶ T} {g : T' ⟶ T} [IsOpenImmersion j] [IsOpenImmersion j']

/-- The constant-tower comparison of open extension, as the unit-mate of the
constant-tower/pullback comparison. -/
abbrev cbcConstantOpenMate (j : U ⟶ T) [IsOpenImmersion j] :=
  (mateEquiv (cbcDerivedOpenAdjunction d j) (cbcRealizationTowerAdj d j)).symm
    (d.derivedConstantPullbackIso j).inv

/-- The unit-mate of the constant-tower/pullback comparison is inverse to the constant-tower
comparison of open extension. -/
theorem cbcConstantOpenMate_eq (j : U ⟶ T) [IsOpenImmersion j] :
    cbcConstantOpenMate d j = (cbcRealizationConst (cbcOpenShriek d j inferInstance)).inv := by
  have he : (mateEquiv (cbcRealizationOpenAdj d j)
      ((cbcRealizationOpenAdj d j).whiskerRight ℕᵒᵖ)).symm
        (TwoSquare.mk _ _ _ _ (d.constantPullbackIso j).symm.hom) =
      (Functor.compConstIso ℕᵒᵖ (cbcOpenShriek d j inferInstance)).inv := by
    ext M n
    simp [mateEquiv, Adjunction.whiskerRight, AdicCoefficientDatum.constantPullbackIso]
  have h := CompletedOpenFiniteTranspose.localizedMate (cbcRealizationOpenAdj d j)
    ((cbcRealizationOpenAdj d j).whiskerRight ℕᵒᵖ)
    (Functor.compConstIso ℕᵒᵖ (cbcOpenShriek d j inferInstance))
    (d.constantPullbackIso j).symm he
  rw [exactDerivedSquare_symm] at h
  exact h

/-- The inverse quotient/open comparison is compatible with the strict quotient augmentations. -/
theorem cbcRealizationReductionInv_augmentation (j : U ⟶ T) [IsOpenImmersion j]
    (K : d.derived U) :
    (cbcRealizationJ d j).map ((completedReductionAugmentation d U).app K) ≫
        cbcRealizationReductionInv d j K =
      (cbcConstantOpenMate d j).app K ≫
        (completedReductionAugmentation d T).app
          ((cbcDerivedOpenShriek d j inferInstance).obj K) := by
  apply ((cbcRealizationTowerAdj d j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    cbcRealizationReductionInv, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  have hu := unit_mateEquiv_symm (cbcDerivedOpenAdjunction d j) (cbcRealizationTowerAdj d j)
    (d.derivedConstantPullbackIso j).inv K
  have hr := reduction_augmentation d j ((cbcDerivedOpenShriek d j inferInstance).obj K)
  have hn := (completedReductionAugmentation d U).naturality
    ((cbcDerivedOpenAdjunction d j).unit.app K)
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map] at hu hr hn ⊢
  rw [← Category.assoc, ← hu, Category.assoc,
    ← cancel_mono ((d.reductionTowerPullbackIso j).hom.app _)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [hr, Iso.inv_hom_id_app_assoc, hn]
  erw [Category.comp_id]

/-- The ordinary module pullback square of an open-immersion square. -/
def cbcModulePullSquare (sq : OpenImmersionSquare v j' j g) :
    proEtaleRingModulePullback g (d.completedRing T) (d.completedRing T') (d.integralRingIso g) ⋙
        proEtaleRingModulePullback j' (d.completedRing T') (d.completedRing U')
          (d.integralRingIso j') ≅
      proEtaleRingModulePullback j (d.completedRing T) (d.completedRing U) (d.integralRingIso j) ⋙
        proEtaleRingModulePullback v (d.completedRing U) (d.completedRing U')
          (d.integralRingIso v) :=
  (d.integralTowerRingedSquare sq.toChosenCartesianSquare).exchangeModuleSquare

/-- The strict tower pullback square of an open-immersion square. -/
def cbcTowerPullSquare (sq : OpenImmersionSquare v j' j g) :
    d.towerPull g ⋙ d.towerPull j' ≅ d.towerPull j ⋙ d.towerPull v :=
  Functor.mapDerivedCategorySquareIso (F₁ := d.towerModulePull g) (F₂ := d.towerModulePull j')
    (G₁ := d.towerModulePull j) (G₂ := d.towerModulePull v)
    (UnboundedExactTower.towerSquare _ _ _ _ (cbcModulePullSquare d sq))

/-- The unit-mate of the strict tower pullback square, for completed coefficients. -/
def cbcTowerOpenExchangeInv (sq : OpenImmersionSquare v j' j g) :
    d.towerPull v ⋙ cbcRealizationJ d j' ⟶ cbcRealizationJ d j ⋙ d.towerPull g :=
  (mateEquiv (cbcRealizationTowerAdj d j) (cbcRealizationTowerAdj d j')).symm
    (cbcTowerPullSquare d sq).inv

/-- The derived limit of the tower unit-mate, after the open/limit comparison. -/
def cbcCompletedOpenExchangeInv (sq : OpenImmersionSquare v j' j g) (K : d.derived U) :
    (cbcDerivedOpenShriek d j' inferInstance).obj ((d.completedPull v).obj K) ⟶
      (d.completedPull g).obj ((cbcDerivedOpenShriek d j inferInstance).obj K) :=
  (cbcRealizationLimitMap (cbcOpenShriek d j' inferInstance)).app
      ((d.towerPull v).obj ((completedReductionTower U d).obj K)) ≫
    (completedRlim T' (d.completedRing T')).map
      ((cbcTowerOpenExchangeInv d sq).app ((completedReductionTower U d).obj K) ≫
        (d.towerPull g).map (cbcRealizationReductionInv d j K))

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- The transported ordinary pullback square is the exact descent of the module square. -/
theorem cbcDatumPullSquareIso_eq (sq : OpenImmersionSquare v j' j g) :
    cbcDatumPullSquareIso d sq = (Functor.mapDerivedCategorySquareIso
      (F₁ := proEtaleRingModulePullback g (d.completedRing T) (d.completedRing T')
        (d.integralRingIso g))
      (F₂ := proEtaleRingModulePullback j' (d.completedRing T') (d.completedRing U')
        (d.integralRingIso j'))
      (G₁ := proEtaleRingModulePullback j (d.completedRing T) (d.completedRing U)
        (d.integralRingIso j))
      (G₂ := proEtaleRingModulePullback v (d.completedRing U) (d.completedRing U')
        (d.integralRingIso v)) (cbcModulePullSquare d sq)).symm := by
  have h : (cbcDatumPullSquareIso d sq).symm = Functor.mapDerivedCategorySquareIso
      (d.integralTowerRingedSquare sq.toChosenCartesianSquare).exchangeModuleSquare := by
    rw [← cbcSquarePull_eq_cbcDatumPullSquareIso_symm,
      ← StrictTowerRingedSquare.ambientSquare_localization]
    exact Iso.ext (cbcSquarePull_hom_eq_ambient d sq.toChosenCartesianSquare)
  rw [← Iso.symm_symm_eq (cbcDatumPullSquareIso d sq), h]
  rfl

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- The constant-tower/pullback comparison is the identity-component comparison
`Functor.compConstIso`. -/
theorem AdicCoefficientDatum.constantPullbackIso_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    d.constantPullbackIso f = (Functor.compConstIso ℕᵒᵖ (proEtaleRingModulePullback f
      (d.completedRing Y) (d.completedRing X) (d.integralRingIso f))).symm := by
  ext
  rfl

private theorem cube_inv_aux {C : Type*} [Category C] {X Y Z W Y' Z' : C} (σ : X ≅ Y)
    (R : Y ≅ Z) (P : Z ≅ W) (S : X ≅ Y') (Q : Y' ≅ Z') (M : Z' ≅ W)
    (h : σ.hom ≫ R.hom ≫ P.hom = S.hom ≫ Q.hom ≫ M.hom) :
    P.hom ≫ M.inv ≫ Q.inv = R.inv ≫ σ.inv ≫ S.hom := by
  rw [Iso.eq_inv_comp, Iso.eq_inv_comp, reassoc_of% h]
  simp

private theorem termwise_const_cube {C₀ C₁ C₂ C₃ : Type*} [Category C₀] [Category C₁]
    [Category C₂] [Category C₃] (J : C₀ ⥤ C₁) (H : C₁ ⥤ C₃) (G : C₀ ⥤ C₂) (I : C₂ ⥤ C₃)
    (e : J ⋙ H ≅ G ⋙ I) :
    Functor.whiskerLeft (Functor.const ℕᵒᵖ) (UnboundedExactTower.towerSquare _ _ _ _ e).hom ≫
        Functor.whiskerRight (Functor.compConstIso ℕᵒᵖ G).symm.hom
          ((Functor.whiskeringRight ℕᵒᵖ _ _).obj I) ≫
        Functor.whiskerLeft G (Functor.compConstIso ℕᵒᵖ I).symm.hom =
      Functor.whiskerRight (Functor.compConstIso ℕᵒᵖ J).symm.hom
          ((Functor.whiskeringRight ℕᵒᵖ _ _).obj H) ≫
        Functor.whiskerLeft J (Functor.compConstIso ℕᵒᵖ H).symm.hom ≫
        Functor.whiskerRight e.hom (Functor.const ℕᵒᵖ) := by
  ext M n
  simp [UnboundedExactTower.towerSquare]

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- Constant towers commute with the ordinary and the strict tower pullback squares. -/
theorem cbcConstant_pullSquare (sq : OpenImmersionSquare v j' j g) (M : d.derived T) :
    (d.derivedConstantPullbackIso v).hom.app ((d.pull j).obj M) ≫
        (d.derivedConstantTower U').map ((cbcDatumPullSquareIso d sq).hom.app M) ≫
        (d.derivedConstantPullbackIso j').inv.app ((d.pull g).obj M) =
      (d.towerPull v).map ((d.derivedConstantPullbackIso j).inv.app M) ≫
        (cbcTowerPullSquare d sq).inv.app ((d.derivedConstantTower T).obj M) ≫
        (d.towerPull j').map ((d.derivedConstantPullbackIso g).hom.app M) := by
  have hd := derivedCube_nat
    (R₀ := d.constantTower T) (R₁ := d.constantTower T') (R₂ := d.constantTower U)
    (R₃ := d.constantTower U')
    (J := d.towerModulePull g) (H := d.towerModulePull j') (G := d.towerModulePull j)
    (I := d.towerModulePull v)
    (d.constantPullbackIso g) (d.constantPullbackIso j') (d.constantPullbackIso j)
    (d.constantPullbackIso v) (UnboundedExactTower.towerSquare _ _ _ _ (cbcModulePullSquare d sq))
    (cbcModulePullSquare d sq)
    (by
      simp only [AdicCoefficientDatum.constantPullbackIso_eq]
      exact termwise_const_cube _ _ _ _ (cbcModulePullSquare d sq))
  have hM := NatTrans.congr_app hd M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hM
  rw [cbcDatumPullSquareIso_eq, Iso.symm_hom]
  refine cube_inv_aux ((cbcTowerPullSquare d sq).app ((d.derivedConstantTower T).obj M))
    ((d.towerPull v).mapIso ((d.derivedConstantPullbackIso j).app M))
    ((d.derivedConstantPullbackIso v).app ((d.pull j).obj M))
    ((d.towerPull j').mapIso ((d.derivedConstantPullbackIso g).app M))
    ((d.derivedConstantPullbackIso j').app ((d.pull g).obj M))
    ((d.derivedConstantTower U').mapIso ((Functor.mapDerivedCategorySquareIso
      (F₁ := proEtaleRingModulePullback g (d.completedRing T) (d.completedRing T')
        (d.integralRingIso g))
      (F₂ := proEtaleRingModulePullback j' (d.completedRing T') (d.completedRing U')
        (d.integralRingIso j'))
      (G₁ := proEtaleRingModulePullback j (d.completedRing T) (d.completedRing U)
        (d.integralRingIso j))
      (G₂ := proEtaleRingModulePullback v (d.completedRing U) (d.completedRing U')
        (d.integralRingIso v)) (cbcModulePullSquare d sq)).app M)) ?_
  simp only [Iso.app_hom, Functor.mapIso_hom]
  exact hM

/-- On constant towers, the tower unit-mate is the constant tower of the ordinary unit-mate. -/
theorem cbcTowerOpenExchangeInv_constant (sq : OpenImmersionSquare v j' j g) (K : d.derived U) :
    (cbcRealizationConst (cbcOpenShriek d j' inferInstance)).hom.app ((d.pull v).obj K) ≫
        (cbcRealizationJ d j').map ((d.derivedConstantPullbackIso v).inv.app K) ≫
        (cbcTowerOpenExchangeInv d sq).app ((d.derivedConstantTower U).obj K) ≫
        (d.towerPull g).map ((cbcConstantOpenMate d j).app K) =
      (d.derivedConstantTower T').map
          (((mateEquiv (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')).symm
            (cbcDatumPullSquareIso d sq).hom).app K) ≫
        (d.derivedConstantPullbackIso g).inv.app
          ((cbcDerivedOpenShriek d j inferInstance).obj K) := by
  have h := mateEquiv_symm_cube (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')
    (cbcRealizationTowerAdj d j) (cbcRealizationTowerAdj d j')
    (d.derivedConstantPullbackIso g) (d.derivedConstantPullbackIso v)
    (d.derivedConstantPullbackIso j) (d.derivedConstantPullbackIso j')
    (cbcDatumPullSquareIso d sq).hom (cbcTowerPullSquare d sq).inv
    (cbcConstant_pullSquare d sq) K
  have hj' : (mateEquiv (cbcDerivedOpenAdjunction d j') (cbcRealizationTowerAdj d j')).symm
      (d.derivedConstantPullbackIso j').inv =
        (cbcRealizationConst (cbcOpenShriek d j' inferInstance)).inv :=
    cbcConstantOpenMate_eq d j'
  rw [hj'] at h
  change _ = (cbcTowerOpenExchangeInv d sq).app _ ≫ (d.towerPull g).map
    ((cbcConstantOpenMate d j).app K) ≫ _ at h
  have h1 : (cbcTowerOpenExchangeInv d sq).app ((d.derivedConstantTower U).obj K) ≫
      (d.towerPull g).map ((cbcConstantOpenMate d j).app K) =
        (cbcRealizationJ d j').map ((d.derivedConstantPullbackIso v).hom.app K) ≫
        (cbcRealizationConst (cbcOpenShriek d j' inferInstance)).inv.app ((d.pull v).obj K) ≫
        (d.derivedConstantTower T').map
          (((mateEquiv (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')).symm
            (cbcDatumPullSquareIso d sq).hom).app K) ≫
        (d.derivedConstantPullbackIso g).inv.app
          ((cbcDerivedOpenShriek d j inferInstance).obj K) := by
    rw [← cancel_mono ((d.derivedConstantPullbackIso g).hom.app _)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact h.symm
  rw [h1, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [Iso.hom_inv_id_app_assoc]

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- The constant-diagram mate of an exact functor on the constant-tower units. -/
theorem cbcRealizationLimitMap_unit {T S : Scheme.{u}}
    {R : Sheaf (ProEt.topology T) CommRingCat.{u + 1}}
    {R' : Sheaf (ProEt.topology S) CommRingCat.{u + 1}}
    (F : reductionModules T R ⥤ reductionModules S R') [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : DerivedCategory (reductionModules T R)) :
    F.mapDerivedCategory.map ((cbcRealizationLimitAdj T R).unit.app X) ≫
        (cbcRealizationLimitMap F).app ((Functor.const ℕᵒᵖ).mapDerivedCategory.obj X) =
      (cbcRealizationLimitAdj S R').unit.app (F.mapDerivedCategory.obj X) ≫
        (completedRlim S R').map ((cbcRealizationConst F).hom.app X) :=
  unit_mateEquiv _ _ _ X

/-- On the open extension of the ordinary-to-completed comparison, the derived limit of the tower
unit-mate is the ordinary unit-mate followed by the ordinary-to-completed comparison. -/
theorem cbcCompletedOpenExchangeInv_ordinaryToCompleted (sq : OpenImmersionSquare v j' j g)
    (K : d.derived U) :
    (cbcDerivedOpenShriek d j' inferInstance).map (d.ordinaryToCompleted v K) ≫
        cbcCompletedOpenExchangeInv d sq K =
      ((mateEquiv (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')).symm
          (cbcDatumPullSquareIso d sq).hom).app K ≫
        d.ordinaryToCompleted g ((cbcDerivedOpenShriek d j inferInstance).obj K) := by
  have hn := (cbcRealizationLimitMap (cbcOpenShriek d j' inferInstance)).naturality
    ((d.derivedConstantPullbackIso v).inv.app K ≫
      (d.towerPull v).map ((completedReductionAugmentation d U).app K))
  have hu := cbcRealizationLimitMap_unit (cbcOpenShriek d j' inferInstance) ((d.pull v).obj K)
  have hc := (d.constantRlimAdjunction T').unit.naturality
    (((mateEquiv (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')).symm
          (cbcDatumPullSquareIso d sq).hom).app K)
  have hΨ := (cbcTowerOpenExchangeInv d sq).naturality ((completedReductionAugmentation d U).app K)
  have hρ := cbcRealizationReductionInv_augmentation d j K
  have hk := cbcTowerOpenExchangeInv_constant d sq K
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at hn hc hΨ
  have ht : (cbcRealizationConst (cbcOpenShriek d j' inferInstance)).hom.app ((d.pull v).obj K) ≫
      (cbcRealizationJ d j').map ((d.derivedConstantPullbackIso v).inv.app K) ≫
      (cbcRealizationJ d j').map
        ((d.towerPull v).map ((completedReductionAugmentation d U).app K)) ≫
      (cbcTowerOpenExchangeInv d sq).app ((completedReductionTower U d).obj K) ≫
      (d.towerPull g).map (cbcRealizationReductionInv d j K) =
        (d.derivedConstantTower T').map
          (((mateEquiv (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')).symm
            (cbcDatumPullSquareIso d sq).hom).app K) ≫
        (d.derivedConstantPullbackIso g).inv.app ((cbcDerivedOpenShriek d j inferInstance).obj K) ≫
        (d.towerPull g).map ((completedReductionAugmentation d T).app
          ((cbcDerivedOpenShriek d j inferInstance).obj K)) := by
    rw [reassoc_of% hΨ, ← Functor.map_comp, hρ, Functor.map_comp, ← reassoc_of% hk]
  simp only [cbcCompletedOpenExchangeInv, AdicCoefficientDatum.ordinaryToCompleted,
    Functor.map_comp, Category.assoc]
  have h1 : (cbcDerivedOpenShriek d j' inferInstance).map
        ((completedRlim U' (d.completedRing U')).map ((d.derivedConstantPullbackIso v).inv.app K)) ≫
      (cbcDerivedOpenShriek d j' inferInstance).map ((completedRlim U' (d.completedRing U')).map
        ((d.towerPull v).map ((completedReductionAugmentation d U).app K))) ≫
      (cbcRealizationLimitMap (cbcOpenShriek d j' inferInstance)).app
        ((d.towerPull v).obj ((completedReductionTower U d).obj K)) =
        (cbcRealizationLimitMap (cbcOpenShriek d j' inferInstance)).app
          ((d.derivedConstantTower U').obj ((d.pull v).obj K)) ≫
        (completedRlim T' (d.completedRing T')).map
          ((cbcRealizationJ d j').map ((d.derivedConstantPullbackIso v).inv.app K)) ≫
        (completedRlim T' (d.completedRing T')).map ((cbcRealizationJ d j').map
          ((d.towerPull v).map ((completedReductionAugmentation d U).app K))) := by
    simp only [Functor.map_comp, Category.assoc] at hn
    with_unfolding_all exact hn
  have hu' : (cbcDerivedOpenShriek d j' inferInstance).map
        ((d.constantRlimAdjunction U').unit.app ((d.pull v).obj K)) ≫
      (cbcRealizationLimitMap (cbcOpenShriek d j' inferInstance)).app
        ((d.derivedConstantTower U').obj ((d.pull v).obj K)) =
        (d.constantRlimAdjunction T').unit.app
          ((cbcDerivedOpenShriek d j' inferInstance).obj ((d.pull v).obj K)) ≫
        (completedRlim T' (d.completedRing T')).map
          ((cbcRealizationConst (cbcOpenShriek d j' inferInstance)).hom.app ((d.pull v).obj K)) :=
    hu
  rw [reassoc_of% hc, reassoc_of% h1, reassoc_of% hu']
  simp only [← Functor.map_comp]
  rw [ht]

/-- The completed open exchange is a section of the derived limit of the tower unit-mate. -/
theorem cbcDatumCompletedExchange_comp_cbcCompletedOpenExchangeInv
    (sq : OpenImmersionSquare v j' j g) [QuasiCompact j]
    (r : ℕ) (a : Fin r → A) (ha : Ideal.span (Set.range a) = d.ideal)
    (K : d.derived U) (hK : cbcCompleteProperty d U r a ha K) :
    (cbcDatumCompletedExchange d sq r a ha).app ⟨K, hK⟩ ≫ cbcCompletedOpenExchangeInv d sq K =
      𝟙 _ := by
  have hiso : IsIso (cbcDatumOrdinaryExchange d sq) := by
    unfold cbcDatumOrdinaryExchange cbcOrdinaryExchange
    infer_instance
  have hinv : (cbcDatumOrdinaryExchange d sq).app K ≫
      ((mateEquiv (cbcDerivedOpenAdjunction d j) (cbcDerivedOpenAdjunction d j')).symm
        (cbcDatumPullSquareIso d sq).hom).app K = 𝟙 _ := by
    have h := IsIso.inv_eq_of_inv_hom_id (cbcDatumOrdinaryExchange_mate_comp d sq)
    rw [← h, ← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app]
  have h1 := cbcDatumCompletedExchange_ordinaryToCompleted d sq r a ha K hK
  have h2 := cbcCompletedOpenExchangeInv_ordinaryToCompleted d sq K
  apply ((d.completedPull_reflection g).2 _ _ ((d.completedPull_reflection g).1 _)).1
  dsimp only [ObjectProperty.ι_obj]
  erw [reassoc_of% h1, Category.comp_id, h2]
  rw [reassoc_of% hinv]

end AlgebraicGeometry.Scheme
