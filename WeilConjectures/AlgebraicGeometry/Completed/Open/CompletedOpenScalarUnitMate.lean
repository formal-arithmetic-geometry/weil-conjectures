/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenTowerUnitMate
public import WeilConjectures.AlgebraicGeometry.StrictTower.StrictTowerProperOpenArrows
import all WeilConjectures.AlgebraicGeometry.CompletedOpenFiniteTranspose.CompletedOpenFiniteTransposeCoherence
import WeilConjectures.AlgebraicGeometry.Strict.Tower.StrictTowerConstantSquareG

/-!
# Scalar restriction of the tower unit-mate

After scalar restriction to constant coefficients, the unit-mate of the strict tower pullback
square for completed coefficients (`cbcTowerOpenExchangeInv`) becomes the constant-coefficient
open-unit transpose `ProEtale.StrictTower.betaInv`, in the scalar/pullback comparisons
`exchangeResPull` and the scalar/open comparisons `cbcRealizationTowerScalarOpen`
(`cbcTowerOpenExchangeInv_exchangeTowerRes`).

## Implementation details

This is the cube of unit-mates for the scalar restriction functors: the scalar/open comparison is
the unit-mate of the scalar/pullback comparison (`cbcResPullConst_mateEquiv`), and scalar
restriction carries the completed tower pullback square to the constant-coefficient square
compositor `ProEtale.StrictTower.squareG` (`cbcTowerPullSquare_exchangeTowerRes`). The cube is
unfolded by hand, giving the naturality squares explicit objects, so that every natural
transformation is applied at the same presentation of its objects.

## References

* Stacks Project, Tags 03DI, 099N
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

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
private theorem cbcResPull_square (sq : OpenImmersionSquare v j' j g) :
    Functor.whiskerRight (exchangeResPull d g).inv (exchangeConstantPull (A := A) j') ≫
      Functor.whiskerLeft (d.towerPull g) (exchangeResPull d j').inv ≫
      Functor.whiskerRight (cbcTowerPullSquare d sq).hom (exchangeTowerRes d U') =
    Functor.whiskerLeft (exchangeTowerRes d T)
        (exchangeConstantSquare (A := A) sq.toChosenCartesianSquare).exchangeTowerSquare.hom ≫
      Functor.whiskerRight (exchangeResPull d j).inv (exchangeConstantPull (A := A) v) ≫
      Functor.whiskerLeft (d.towerPull j) (exchangeResPull d v).inv := by
  let r := exchangeConstantSquare (A := A) sq.toChosenCartesianSquare
  let s := d.integralTowerRingedSquare sq.toChosenCartesianSquare
  have ho := restrictionTowerCube_nat r s
    (exchangeScalar d T) (exchangeScalar d U)
    (exchangeScalar d T') (exchangeScalar d U')
    (exchangeScalar_comm d j) (exchangeScalar_comm d g)
    (exchangeScalar_comm d v) (exchangeScalar_comm d j')
  have hd := derivedCube_nat
    (C₀ := exchangeTowers T (exchangeConstantRing T A))
    (C₁ := exchangeTowers T' (exchangeConstantRing T' A))
    (C₂ := exchangeTowers U (exchangeConstantRing U A))
    (C₃ := exchangeTowers U' (exchangeConstantRing U' A))
    (D₀ := d.towers T) (D₁ := d.towers T') (D₂ := d.towers U) (D₃ := d.towers U')
    (R₀ := exchangeTowerModuleRes d T) (R₁ := exchangeTowerModuleRes d T')
    (R₂ := exchangeTowerModuleRes d U) (R₃ := exchangeTowerModuleRes d U')
    (J := exchangeTowerModulePull g (exchangeConstantRing T A)
      (exchangeConstantRing T' A) (exchangeConstantIso g A))
    (H := exchangeTowerModulePull j' (exchangeConstantRing T' A)
      (exchangeConstantRing U' A) (exchangeConstantIso j' A))
    (G := exchangeTowerModulePull j (exchangeConstantRing T A)
      (exchangeConstantRing U A) (exchangeConstantIso j A))
    (I := exchangeTowerModulePull v (exchangeConstantRing U A)
      (exchangeConstantRing U' A) (exchangeConstantIso v A))
    (J' := d.towerModulePull g) (H' := d.towerModulePull j')
    (G' := d.towerModulePull j) (I' := d.towerModulePull v)
    (exchangeModuleResPull d g).symm (exchangeModuleResPull d j').symm
    (exchangeModuleResPull d j).symm (exchangeModuleResPull d v).symm
    (termwiseSquareIso r.exchangeModuleSquare)
    (UnboundedExactTower.towerSquare _ _ _ _ (cbcModulePullSquare d sq)) (by exact ho)
  erw [towerSquare_localization r] at hd
  simp only [exactDerivedSquare_symm, r] at hd
  with_unfolding_all exact hd.symm

private theorem iso_cube_aux {C : Type*} [Category C] {X Y Z W Y' Z' : C} (a : X ≅ Y) (b : Y ≅ Z)
    (c : Z ≅ W) (d : X ≅ Y') (e : Y' ≅ Z') (f : Z' ≅ W)
    (h : a.hom ≫ b.hom ≫ c.hom = d.hom ≫ e.hom ≫ f.hom) :
    f.hom ≫ c.inv ≫ b.inv = e.inv ≫ d.inv ≫ a.hom := by
  rw [Iso.eq_inv_comp, Iso.eq_inv_comp, ← reassoc_of% h]
  simp

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- The inverse scalar/pullback comparison, with the constant pullback of the strict calculus. -/
def cbcResPullConst {X Y : Scheme.{u}} (f : X ⟶ Y) :
    exchangeTowerRes d Y ⋙ ProEtale.StrictTower.G A f ≅ d.towerPull f ⋙ exchangeTowerRes d X :=
  (exchangeResPull d f).symm

/-- The scalar/open comparison is the unit-mate of the scalar/pullback comparison. -/
theorem cbcResPullConst_mateEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (mateEquiv (cbcRealizationTowerAdj d f) (ProEtale.StrictTower.jAdj A f)).symm
      (cbcResPullConst d f).inv = (cbcRealizationTowerScalarOpen d f).inv :=
  CompletedOpenFiniteTranspose.scalarMate d f

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- Scalar restriction commutes with the completed and the constant tower pullback squares. -/
theorem cbcTowerPullSquare_exchangeTowerRes (sq : OpenImmersionSquare v j' j g)
    (M : DerivedCategory (exchangeTowers T (d.completedRing T))) :
    (cbcResPullConst d v).hom.app ((d.towerPull j).obj M) ≫
        (exchangeTowerRes d U').map ((cbcTowerPullSquare d sq).inv.app M) ≫
        (cbcResPullConst d j').inv.app ((d.towerPull g).obj M) =
      (ProEtale.StrictTower.G A v).map ((cbcResPullConst d j).inv.app M) ≫
        (ProEtale.StrictTower.squareG A v j' j g sq.w).inv.app ((exchangeTowerRes d T).obj M) ≫
        (ProEtale.StrictTower.G A j').map ((cbcResPullConst d g).hom.app M) := by
  have h := NatTrans.congr_app (cbcResPull_square d sq) M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  have hτ : (exchangeConstantSquare (A := A) sq.toChosenCartesianSquare).exchangeTowerSquare.inv =
      (ProEtale.StrictTower.squareG A v j' j g sq.w).inv :=
    congrArg Iso.inv (exchangeConstantSquare_exchangeTowerSquare A sq.toChosenCartesianSquare)
  rw [← hτ]
  exact iso_cube_aux
    ((ProEtale.StrictTower.G A j').mapIso ((exchangeResPull d g).app M).symm)
    ((exchangeResPull d j').app ((d.towerPull g).obj M)).symm
    ((exchangeTowerRes d U').mapIso ((cbcTowerPullSquare d sq).app M))
    ((exchangeConstantSquare (A := A) sq.toChosenCartesianSquare).exchangeTowerSquare.app
      ((exchangeTowerRes d T).obj M))
    ((ProEtale.StrictTower.G A v).mapIso ((exchangeResPull d j).app M).symm)
    ((exchangeResPull d v).app ((d.towerPull j).obj M)).symm h

/-- After scalar restriction, the tower unit-mate is the constant-coefficient open-unit
transpose, in the scalar/pullback and scalar/open comparisons (inverse form). -/
theorem cbcTowerOpenExchangeInv_exchangeTowerRes_inv (sq : OpenImmersionSquare v j' j g)
    (N : DerivedCategory (d.towers U)) :
    (ProEtale.StrictTower.J A j').map ((cbcResPullConst d v).hom.app N) ≫
        (cbcRealizationTowerScalarOpen d j').inv.app ((d.towerPull v).obj N) ≫
        (exchangeTowerRes d T').map ((cbcTowerOpenExchangeInv d sq).app N) =
      (ProEtale.StrictTower.betaInv A v j' j g sq.w).app ((exchangeTowerRes d U).obj N) ≫
        (ProEtale.StrictTower.G A g).map ((cbcRealizationTowerScalarOpen d j).inv.app N) ≫
        (cbcResPullConst d g).hom.app ((cbcRealizationJ d j).obj N) := by
  apply ((ProEtale.StrictTower.jAdj A j').homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  have h1 := (ProEtale.StrictTower.jAdj A j').unit.naturality ((cbcResPullConst d v).hom.app N)
  have h2 := unit_mateEquiv_symm (cbcRealizationTowerAdj d j') (ProEtale.StrictTower.jAdj A j')
    (cbcResPullConst d j').inv ((d.towerPull v).obj N)
  rw [cbcResPullConst_mateEquiv] at h2
  have h3 := (cbcResPullConst d j').inv.naturality ((cbcTowerOpenExchangeInv d sq).app N)
  have h4 := unit_mateEquiv_symm (cbcRealizationTowerAdj d j) (cbcRealizationTowerAdj d j')
    (cbcTowerPullSquare d sq).inv N
  have h5 := (cbcResPullConst d v).hom.naturality ((cbcRealizationTowerAdj d j).unit.app N)
  have h6 := unit_mateEquiv_symm (ProEtale.StrictTower.jAdj A j) (ProEtale.StrictTower.jAdj A j')
    (ProEtale.StrictTower.squareG A v j' j g sq.w).inv ((exchangeTowerRes d U).obj N)
  rw [← ProEtale.StrictTower.betaInv_eq_mateEquiv_symm A sq] at h6
  have h7 := (ProEtale.StrictTower.squareG A v j' j g sq.w).inv.naturality
    (X := (ProEtale.StrictTower.J A j).obj ((exchangeTowerRes d U).obj N))
    (Y := (exchangeTowerRes d T).obj ((cbcRealizationJ d j).obj N))
    ((cbcRealizationTowerScalarOpen d j).inv.app N)
  have h8 := unit_mateEquiv_symm (cbcRealizationTowerAdj d j) (ProEtale.StrictTower.jAdj A j)
    (cbcResPullConst d j).inv N
  rw [cbcResPullConst_mateEquiv] at h8
  have hC := cbcTowerPullSquare_exchangeTowerRes d sq ((cbcRealizationJ d j).obj N)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h3 h5 h7
  dsimp only [Functor.id_obj] at h2 h4 h6 h8
  dsimp only [Functor.comp_obj]
  unfold cbcTowerOpenExchangeInv at h3 ⊢
  rw [← reassoc_of% h1, ← reassoc_of% h2, ← h3, ← Functor.map_comp_assoc, ← h4, Functor.map_comp,
    Category.assoc, ← reassoc_of% h5, hC, ← reassoc_of% h6, ← reassoc_of% h7,
    ← Functor.map_comp_assoc, h8, Functor.map_comp]
  simp only [Category.assoc]

private theorem iso_inv_aux {C : Type*} [Category C] {P₀ P₁ P₂ P₃ Q₁ Q₂ : C}
    (a : P₁ ≅ P₀) (b : P₂ ≅ P₁) (ψ : P₂ ⟶ P₃) (β : P₀ ⟶ Q₁) (c : Q₂ ≅ Q₁) (e : P₃ ≅ Q₂)
    (h : a.inv ≫ b.inv ≫ ψ = β ≫ c.inv ≫ e.inv) :
    ψ ≫ e.hom ≫ c.hom = b.hom ≫ a.hom ≫ β := by
  rw [← Iso.inv_comp_eq, ← Iso.inv_comp_eq, reassoc_of% h]
  simp

/-- After scalar restriction, the tower unit-mate is the constant-coefficient open-unit
transpose, in the scalar/pullback and scalar/open comparisons. -/
theorem cbcTowerOpenExchangeInv_exchangeTowerRes (sq : OpenImmersionSquare v j' j g)
    (N : DerivedCategory (d.towers U)) :
    (exchangeTowerRes d T').map ((cbcTowerOpenExchangeInv d sq).app N) ≫
        (exchangeResPull d g).hom.app ((cbcRealizationJ d j).obj N) ≫
        (ProEtale.StrictTower.G A g).map ((cbcRealizationTowerScalarOpen d j).hom.app N) =
      (cbcRealizationTowerScalarOpen d j').hom.app ((d.towerPull v).obj N) ≫
        (ProEtale.StrictTower.J A j').map ((exchangeResPull d v).hom.app N) ≫
        (ProEtale.StrictTower.betaInv A v j' j g sq.w).app ((exchangeTowerRes d U).obj N) :=
  iso_inv_aux ((ProEtale.StrictTower.J A j').mapIso ((exchangeResPull d v).app N))
    ((cbcRealizationTowerScalarOpen d j').app ((d.towerPull v).obj N))
    ((exchangeTowerRes d T').map ((cbcTowerOpenExchangeInv d sq).app N))
    ((ProEtale.StrictTower.betaInv A v j' j g sq.w).app ((exchangeTowerRes d U).obj N))
    ((ProEtale.StrictTower.G A g).mapIso ((cbcRealizationTowerScalarOpen d j).app N))
    ((exchangeResPull d g).app ((cbcRealizationJ d j).obj N))
    (cbcTowerOpenExchangeInv_exchangeTowerRes_inv d sq N)

end AlgebraicGeometry.Scheme
