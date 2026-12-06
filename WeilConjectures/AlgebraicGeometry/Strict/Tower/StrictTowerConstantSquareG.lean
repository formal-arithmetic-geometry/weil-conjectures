/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Strict.Tower.StrictTowerExchangeMateNormalization
public import WeilConjectures.AlgebraicGeometry.StrictTower.StrictTowerProperOpenArrows
public import WeilConjectures.AlgebraicGeometry.StrictTower.FiniteOpenBaseChangeNormalized
import all WeilConjectures.AlgebraicGeometry.StrictTower.StrictTowerProperOpenArrows
public import WeilConjectures.CategoryTheory.Adjunction.MateUnitInverse

/-! # The constant-coefficient strict pullback square

The canonical strict-tower pullback square `exchangeTowerSquare` of the constant-coefficient
ringed square `exchangeConstantSquare` agrees with the square compositor
`ProEtale.StrictTower.squareG` built from the unit-normalized pullback compositors.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

/-- A single transport between two isomorphisms equals any chain of three transports. -/
private theorem CategoryTheory.Iso.inv_comp_eqToHom_comp_hom_eq {C : Type*} [Category C]
    {F G L₁ L₂ M₁ M₂ : C} (a : L₁ ≅ F) (b : L₂ ≅ G) (p : L₁ = L₂) (q₁ : L₁ = M₁)
    (q₂ : M₁ = M₂) (q₃ : M₂ = L₂) :
    a.inv ≫ eqToHom p ≫ b.hom = a.inv ≫ eqToHom q₁ ≫ eqToHom q₂ ≫ eqToHom q₃ ≫ b.hom := by
  simp

namespace AlgebraicGeometry.Scheme

/-- A left-adjoint compositor whose conjugate is the sectionwise fibre-product pasting map is
the canonical composition comparison, transported along any identification `c` of the
composite coefficients. -/
theorem leftAdjointCompIso_symm_eq_exchangeModuleComposition {V W Z : Scheme.{u}}
    (h : Z ⟶ W) (k : W ⟶ V)
    (RV : Sheaf (ProEt.topology V) CommRingCat.{u + 1})
    (RW : Sheaf (ProEt.topology W) CommRingCat.{u + 1})
    (RZ : Sheaf (ProEt.topology Z) CommRingCat.{u + 1})
    (ck : (proEtaleSheafInverseImage k CommRingCat.{u + 1}).obj RV ≅ RW)
    (ch : (proEtaleSheafInverseImage h CommRingCat.{u + 1}).obj RW ≅ RZ)
    (c : (proEtaleSheafInverseImage (h ≫ k) CommRingCat.{u + 1}).obj RV ≅ RZ)
    (hc : c = proEtaleRingCompositeCoefficients h k RV RW RZ ck ch)
    (d : proEtaleRingModuleDirectImage h RW RZ ch ⋙ proEtaleRingModuleDirectImage k RV RW ck ≅
      proEtaleRingModuleDirectImage (h ≫ k) RV RZ c)
    (hd : ∀ (N : proEtaleRingModules Z RZ) (U : V.ProEt)
      (m : ((proEtaleRingModuleDirectImage h RW RZ ch ⋙
        proEtaleRingModuleDirectImage k RV RW ck).obj N).val.obj (op U)),
      (d.hom.app N).val.app (op U) m =
        N.val.map ((MorphismProperty.Over.pullbackComp h k).hom.app U).op m) :
    (Adjunction.leftAdjointCompIso (proEtaleRingModuleAdjunction k RV RW ck)
      (proEtaleRingModuleAdjunction h RW RZ ch)
      (proEtaleRingModuleAdjunction (h ≫ k) RV RZ c) d).symm =
      eqToIso (congrArg (proEtaleRingModulePullback (h ≫ k) RV RZ) hc) ≪≫
        exchangeModuleComposition h k RV RW RZ ck ch := by
  subst hc
  have hn := (exchangeModuleComposition_existsUnique h k RV RW RZ ck ch).choose_spec.1
  have hdc : d = conjugateIsoEquiv
      ((proEtaleRingModuleAdjunction k RV RW ck).comp (proEtaleRingModuleAdjunction h RW RZ ch))
      (proEtaleRingModuleAdjunction (h ≫ k) RV RZ
        (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch))
      (exchangeModuleComposition h k RV RW RZ ck ch) := by
    apply Iso.ext
    apply NatTrans.ext
    funext N
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    ext m
    exact (hd N U.unop m).trans (hn N U.unop m).symm
  subst hdc
  rw [eqToIso_refl, Iso.refl_trans]
  apply Iso.ext
  apply (conjugateEquiv _ _).injective
  exact Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _

variable (A : Type (u + 1)) [CommRing A]

/-- The unit-normalized constant pullback compositor is the canonical composition comparison,
transported along `constantRingIso_comp`. -/
theorem moduleGComp_eq_exchangeModuleComposition {V W Z : Scheme.{u}} (h : Z ⟶ W)
    (k : W ⟶ V) :
    ProEtale.StrictTower.moduleGComp A h k =
      eqToIso (congrArg (proEtaleRingModulePullback (h ≫ k) (exchangeConstantRing V A)
          (exchangeConstantRing Z A))
        (ProEtale.StrictTower.constantRingIso_comp A h k)) ≪≫
        exchangeModuleComposition h k (exchangeConstantRing V A) (exchangeConstantRing W A)
          (exchangeConstantRing Z A) (ProEtale.StrictTower.constantRingIso A k)
          (ProEtale.StrictTower.constantRingIso A h) :=
  leftAdjointCompIso_symm_eq_exchangeModuleComposition h k _ _ _ _ _ _
    (ProEtale.StrictTower.constantRingIso_comp A h k) _
    (Classical.choose_spec (ProEtale.StrictTower.moduleRComp_existsUnique A h k)).1

/-- The two constant coefficient identifications are the same isomorphism. -/
theorem exchangeConstantIso_eq_constantRingIso {V W : Scheme.{u}} (f : V ⟶ W) :
    exchangeConstantIso f A = ProEtale.StrictTower.constantRingIso A f :=
  rfl

variable {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- At module level, the constant square compositor is the canonical module square. -/
theorem exchangeConstantSquare_exchangeModuleSquare (sq : ChosenCartesianSquare g' f' f g) :
    (exchangeConstantSquare (A := A) sq).exchangeModuleSquare =
      ProEtale.StrictTower.moduleSquareG A g' f' f g sq.w := by
  rw [ProEtale.StrictTower.moduleSquareG_eq, moduleGComp_eq_exchangeModuleComposition,
    moduleGComp_eq_exchangeModuleComposition]
  apply Iso.ext
  simp only [StrictTowerRingedSquare.exchangeModuleSquare, exchangeConstantSquare,
    Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.trans_inv, eqToIso.inv,
    exchangeConstantIso_eq_constantRingIso, Category.assoc]
  exact Iso.inv_comp_eqToHom_comp_hom_eq
    (exchangeModuleComposition f' g _ _ _ (ProEtale.StrictTower.constantRingIso A g)
      (ProEtale.StrictTower.constantRingIso A f'))
    (exchangeModuleComposition g' f _ _ _ (ProEtale.StrictTower.constantRingIso A f)
      (ProEtale.StrictTower.constantRingIso A g')) _ _ _ _

/-- The canonical strict-tower square of the constant-coefficient ringed square is the
square compositor `squareG` of the constant-coefficient calculus. -/
theorem exchangeConstantSquare_exchangeTowerSquare (sq : ChosenCartesianSquare g' f' f g) :
    (exchangeConstantSquare (A := A) sq).exchangeTowerSquare =
      ProEtale.StrictTower.squareG A g' f' f g sq.w := by
  apply Iso.ext
  rw [ProEtale.StrictTower.squareG_lift, ProEtale.StrictTower.towerSquare_eq,
    ← exchangeConstantSquare_exchangeModuleSquare]
  rfl

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale.StrictTower

variable {U' U X' X : Scheme.{u}} {v : U' ⟶ U} {j' : U' ⟶ X'} {j : U ⟶ X} {g : X' ⟶ X}
  [IsOpenImmersion j] [IsOpenImmersion j'] (B : Type (u + 1)) [CommRing B]

/-- The constant-coefficient open-unit transpose is the unit-mate of the square compositor. -/
theorem betaInv_eq_mateEquiv_symm (sq : OpenImmersionSquare v j' j g) :
    betaInv B v j' j g sq.w =
      (mateEquiv (jAdj B j) (jAdj B j')).symm (squareG B v j' j g sq.w).inv := by
  ext M
  exact (mateEquiv_symm_app_eq_homEquiv_symm _ _ _ M).symm

end AlgebraicGeometry.ProEtale.StrictTower
