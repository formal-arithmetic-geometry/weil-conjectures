/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekProperCoefficientMate
public import WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearCoinducedTransition
public import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# The restriction comparison of a tower geometry is the canonical one

The ordinary restriction/pullback comparison recorded by the generic geometric calculus of a
tower geometry `g` is the canonical comparison `restrictionPullbackIso`. It is pinned by the
horizontal compatibility of the actual finite adjunction units (`ordinaryUnitTransition`).

Both comparisons have adjunction transposes which are "the finite unit on sections": for the
canonical comparison this is the identity-on-sections description of the restricted direct
image, for the recorded one it is `ordinaryUnitTransition`, but only on sections in the image of
a system transition. Since every module is the evaluation of a system with invertible
transitions (`SemilinearSections.natTrans_ext_of_transition`), the two transposes agree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.Scheme

/-- The adjunction transpose of the canonical restriction/pullback comparison is the finite
unit on sections (Stacks, Tag 0D6E). -/
theorem proEtaleRingRestrictionPullbackInv_homEquiv_heq {U V : Scheme.{u}} (f : U ⟶ V)
    (RV SV : Sheaf (ProEt.topology V) CommRingCat.{u + 1})
    (RU SU : Sheaf (ProEt.topology U) CommRingCat.{u + 1})
    (aV : RV ⟶ SV) (aU : RU ⟶ SU)
    (cR : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj RV ≅ RU)
    (cS : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj SV ≅ SU)
    (comm : cR.hom ≫ aU = (proEtaleSheafInverseImage f CommRingCat.{u + 1}).map aV ≫ cS.hom)
    (M : proEtaleRingModules V SV) (W : V.ProEtᵒᵖ) (z : M.val.obj W) :
    (((proEtaleRingModuleAdjunction f RV RU cR).homEquiv _ _)
        ((proEtaleRingRestrictionPullbackInv f RV SV RU SU aV aU cR cS comm).app M)).val.app W z ≍
      ((proEtaleRingModuleAdjunction f SV SU cS).unit.app M).val.app W z := by
  have happ : (proEtaleRingModuleAdjunction f RV RU cR).homEquiv _ _
      ((proEtaleRingRestrictionPullbackInv f RV SV RU SU aV aU cR cS comm).app M) =
      (proEtaleRingRestrictScalars aV).map
          ((proEtaleRingModuleAdjunction f SV SU cS).unit.app M) ≫
        (proEtaleRingRestrictionDirectImage f RV SV RU SU aV aU cR cS comm).hom.app _ := by
    rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    rfl
  rw [happ]
  refine HEq.trans ?_ (heq_of_eq ((Classical.choose_spec
    (proEtaleRingRestrictionDirectImage_existsUnique f RV SV RU SU aV aU cR cS comm)).1
      ((proEtaleRingModulePullback f SV SU cS).obj M) W
      (((proEtaleRingModuleAdjunction f SV SU cS).unit.app M).val.app W z)))
  rfl

/-- The adjunction transpose of the canonical restriction/pullback comparison, transported
along equalities of the coefficient maps, is still the finite unit on sections. -/
theorem proEtaleRingRestrictionPullbackInv_eqToIso_homEquiv_heq {U V : Scheme.{u}}
    (f : U ⟶ V) (RV SV : Sheaf (ProEt.topology V) CommRingCat.{u + 1})
    (RU SU : Sheaf (ProEt.topology U) CommRingCat.{u + 1})
    (aV : RV ⟶ SV) (aU : RU ⟶ SU)
    (cR : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj RV ≅ RU)
    (cS : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj SV ≅ SU)
    (comm : cR.hom ≫ aU = (proEtaleSheafInverseImage f CommRingCat.{u + 1}).map aV ≫ cS.hom)
    (hI : IsIso (proEtaleRingRestrictionPullbackInv f RV SV RU SU aV aU cR cS comm))
    (aV' : RV ⟶ SV) (hV : aV' = aV) (aU' : RU ⟶ SU) (hU : aU' = aU)
    (M : proEtaleRingModules V SV) (W : V.ProEtᵒᵖ) (z : M.val.obj W) :
    (((proEtaleRingModuleAdjunction f RV RU cR).homEquiv _ _)
        ((Functor.isoWhiskerRight (eqToIso (congrArg (fun a ↦ proEtaleRingRestrictScalars a) hV))
            (proEtaleRingModulePullback f RV RU cR) ≪≫
          @asIso _ _ _ _ (proEtaleRingRestrictionPullbackInv f RV SV RU SU aV aU cR cS comm)
            hI ≪≫
          Functor.isoWhiskerLeft (proEtaleRingModulePullback f SV SU cS)
            (eqToIso (congrArg (fun a ↦ proEtaleRingRestrictScalars a) hU)).symm).hom.app
          M)).val.app W z ≍
      ((proEtaleRingModuleAdjunction f SV SU cS).unit.app M).val.app W z := by
  subst hV hU
  have he : (Functor.isoWhiskerRight (eqToIso (congrArg (fun a ↦ proEtaleRingRestrictScalars a)
        (rfl : aV' = aV'))) (proEtaleRingModulePullback f RV RU cR) ≪≫
      @asIso _ _ _ _ (proEtaleRingRestrictionPullbackInv f RV SV RU SU aV' aU' cR cS comm) hI ≪≫
      Functor.isoWhiskerLeft (proEtaleRingModulePullback f SV SU cS)
        (eqToIso (congrArg (fun a ↦ proEtaleRingRestrictScalars a)
          (rfl : aU' = aU'))).symm).hom.app
        M = (proEtaleRingRestrictionPullbackInv f RV SV RU SU aV' aU' cR cS comm).app M := by
    simp
  rw [he]
  exact proEtaleRingRestrictionPullbackInv_homEquiv_heq f RV SV RU SU aV' aU' cR cS comm M W z

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale.SpShriekTransition

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The adjunction transpose of `restrictionPullbackIso` is the finite unit on sections. -/
theorem restrictionPullbackIso_homEquiv_heq {Z Y : Scheme.{u}} (p : Z ⟶ Y) {m n : ℕ}
    (h : m ≤ n) (P : SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y)
      (SpTowerShriek.B l E Y m)) (W : Y.ProEtᵒᵖ) (z : P.val.obj W) :
    (((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p).homEquiv _ _)
        ((restrictionPullbackIso l E p h).hom.app P)).val.app W z ≍
      ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E m) p).unit.app P).val.app W z :=
  proEtaleRingRestrictionPullbackInv_eqToIso_homEquiv_heq p _ _ _ _ _ _ _ _ _ _ _
    (coefficientMap_eq l E Y h) _ (coefficientMap_eq l E Z h) P W z
/-- The adjunction transpose of a natural transformation, as a natural transformation. -/
private def transposeNatTrans {A B D : Type*} [Category* A] [Category* B]
    [Category* D] {F : A ⥤ B} {G : A ⥤ D} {L : B ⥤ D} {R : D ⥤ B} (adj : L ⊣ R)
    (T : F ⋙ L ⟶ G) : F ⟶ G ⋙ R :=
  (Functor.rightUnitor F).inv ≫ Functor.whiskerLeft F adj.unit ≫
    (Functor.associator F L R).inv ≫ Functor.whiskerRight T R

private theorem transposeNatTrans_app {A B D : Type*} [Category* A] [Category* B]
    [Category* D] {F : A ⥤ B} {G : A ⥤ D} {L : B ⥤ D} {R : D ⥤ B}
    (adj : L ⊣ R) (T : F ⋙ L ⟶ G) (X : A) :
    (transposeNatTrans adj T).app X = adj.homEquiv _ _ (T.app X) := by
  simp [transposeNatTrans, Adjunction.homEquiv_unit]

/-- Under the horizontal unit compatibility, the transpose of a restriction comparison
compatible with the termwise pullback transitions is the finite unit on the image of every
system transition, hence agrees there with the transpose of `restrictionPullbackIso`. -/
theorem transition_comp_homEquiv_eq_of_unitTransition {Z Y : Scheme.{u}} (p : Z ⟶ Y)
    {m n : ℕ} (h : m ≤ n) (pull : SpTowerShriek.S l E Y ⥤ SpTowerShriek.S l E Z)
    (e : ∀ k, pull ⋙ SpTowerShriek.ev l E Z k ≅
      SpTowerShriek.ev l E Y k ⋙ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p)
    (hu : SpTowerShriek.OrdinaryUnitTransition l E p pull e)
    (θ : SemilinearSections.res.{u + 1, u, u + 1}
        (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h) ⋙
        proEtaleConstantRingPullback (SpTowerShriek.R l E n) p ≅
      proEtaleConstantRingPullback (SpTowerShriek.R l E m) p ⋙
        SemilinearSections.res.{u + 1, u, u + 1}
          (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z)
            (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h))
    (M : SpTowerShriek.S l E Y)
    (hθ : (SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Z)
          (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h).app (pull.obj M) ≫
        (SemilinearSections.res.{u + 1, u, u + 1}
          (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z)
            (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h)).map ((e m).hom.app M) =
      (e n).hom.app M ≫
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) p).map
          ((SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Y)
            (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h).app M) ≫
        θ.hom.app ((SpTowerShriek.ev l E Y m).obj M)) :
    (SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h).app M ≫
        (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p).homEquiv _ _
          (θ.hom.app ((SpTowerShriek.ev l E Y m).obj M)) =
      (SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h).app M ≫
        (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p).homEquiv _ _
          ((restrictionPullbackIso l E p h).hom.app ((SpTowerShriek.ev l E Y m).obj M)) := by
  unfold SpTowerShriek.OrdinaryUnitTransition SpTowerShriek.OrdinaryUnitTransitionModel at hu
  have h3 : (SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Y)
        (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h).app M ≫
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p).homEquiv _ _
        (θ.hom.app ((SpTowerShriek.ev l E Y m).obj M)) =
    (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p).homEquiv _ _
      ((e n).inv.app M ≫
        (SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Z)
          (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h).app (pull.obj M) ≫
        (SemilinearSections.res.{u + 1, u, u + 1}
          (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z)
            (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h)).map ((e m).hom.app M)) :=
    (Adjunction.homEquiv_naturality_left _ _ _).symm.trans
      (congrArg _ (((Iso.app (e n) M).eq_inv_comp).2 hθ.symm))
  ext U x
  have h4 := hu M h U x (SheafOfModules.restrictScalarsSection _ _ U
    (((SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Y)
      (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h).app M).val.app U x))
    (SheafOfModules.restrictScalarsSection_heq _ _ _ _).symm
  have h5 := restrictionPullbackIso_homEquiv_heq l E p h ((SpTowerShriek.ev l E Y m).obj M) U
    (SheafOfModules.restrictScalarsSection _ _ U
      (((SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Y)
        (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h).app M).val.app U x))
  exact eq_of_heq ((heq_of_eq (congrArg (fun φ ↦ φ.val.app U x) h3)).trans (h4.trans h5.symm))

/-- **The pinning argument** in constant-coefficient coordinates: a restriction comparison
compatible with the termwise pullback transitions of a pullback satisfying the horizontal unit
compatibility is `restrictionPullbackIso`. -/
theorem restrictionPullback_eq_of_unitTransition {Z Y : Scheme.{u}} (p : Z ⟶ Y)
    {m n : ℕ} (h : m ≤ n) (pull : SpTowerShriek.S l E Y ⥤ SpTowerShriek.S l E Z)
    (e : ∀ k, pull ⋙ SpTowerShriek.ev l E Z k ≅
      SpTowerShriek.ev l E Y k ⋙ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p)
    (hu : SpTowerShriek.OrdinaryUnitTransition l E p pull e)
    (θ : SemilinearSections.res.{u + 1, u, u + 1}
        (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h) ⋙
        proEtaleConstantRingPullback (SpTowerShriek.R l E n) p ≅
      proEtaleConstantRingPullback (SpTowerShriek.R l E m) p ⋙
        SemilinearSections.res.{u + 1, u, u + 1}
          (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z)
            (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h))
    (hθ : ∀ M : SpTowerShriek.S l E Y,
      (SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Z)
          (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h).app (pull.obj M) ≫
        (SemilinearSections.res.{u + 1, u, u + 1}
          (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z)
            (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h)).map ((e m).hom.app M) =
      (e n).hom.app M ≫
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) p).map
          ((SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Y)
            (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h).app M) ≫
        θ.hom.app ((SpTowerShriek.ev l E Y m).obj M)) :
    θ = restrictionPullbackIso l E p h := by
  have key := SemilinearSections.natTrans_ext_of_transition.{u + 1, u, u + 1} (ProEt.topology Y)
    (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h
    (transposeNatTrans (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p) θ.hom)
    (transposeNatTrans (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p)
      (restrictionPullbackIso l E p h).hom) (fun M ↦ by
        rw [transposeNatTrans_app, transposeNatTrans_app]
        exact transition_comp_homEquiv_eq_of_unitTransition l E p h pull e hu θ M (hθ M))
  refine Iso.ext (NatTrans.ext (funext fun P ↦ ?_))
  apply ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p).homEquiv _ _).injective
  rw [← transposeNatTrans_app, ← transposeNatTrans_app, key]

/-- **The pinning argument**, with the data of the generic geometry as free variables. -/
theorem restrictionPullback_heq_of_unitTransition {Z Y : Scheme.{u}} (p : Z ⟶ Y) {m n : ℕ}
    (h : m ≤ n)
    (Cf : ℕ → Sheaf (ProEt.topology Z) CommRingCat.{u + 1}) (σ : ∀ k, Cf (k + 1) ⟶ Cf k)
    (L : ∀ k, SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y)
        (SpTowerShriek.B l E Y k) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (Cf k))
    (Rt : ∀ k, SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (Cf k) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y) (SpTowerShriek.B l E Y k))
    (adj : ∀ k, L k ⊣ Rt k)
    (pullG : SpTowerShriek.S l E Y ⥤
      SemilinearSections.Systems.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ)
    (eG : ∀ k, pullG ⋙
        SemilinearSections.evaluation.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ k ≅
      SpTowerShriek.ev l E Y k ⋙ L k)
    (θ : SemilinearSections.res.{u + 1, u, u + 1}
        (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h) ⋙ L n ≅
      L m ⋙ SemilinearSections.res.{u + 1, u, u + 1}
        (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ h))
    (hθ : ∀ M : SpTowerShriek.S l E Y,
      (SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ h).app
          (pullG.obj M) ≫
        (SemilinearSections.res.{u + 1, u, u + 1}
          (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ h)).map
            ((eG m).hom.app M) =
      (eG n).hom.app M ≫
        (L n).map ((SemilinearSections.transition.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h).app M) ≫
        θ.hom.app ((SpTowerShriek.ev l E Y m).obj M))
    (pull : SpTowerShriek.S l E Y ⥤ SpTowerShriek.S l E Z)
    (e : ∀ k, pull ⋙ SpTowerShriek.ev l E Z k ≅
      SpTowerShriek.ev l E Y k ⋙ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p)
    (hu : SpTowerShriek.OrdinaryUnitTransition l E p pull e)
    (hC : Cf = SpTowerShriek.B l E Z) (hσ : σ ≍ SpTowerShriek.tau l E Z)
    (hL : ∀ k, HEq
      (⟨L k, Rt k, adj k⟩ :
        Σ L' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology Z) (Cf k),
        Σ R' : SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology Z) (Cf k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y k), L' ⊣ R')
      (⟨proEtaleConstantRingPullback (SpTowerShriek.R l E k) p,
        proEtaleConstantRingPushforward (SpTowerShriek.R l E k) p,
        proEtaleConstantRingAdjunction (SpTowerShriek.R l E k) p⟩ :
        Σ L' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Z) (SpTowerShriek.B l E Z k),
        Σ R' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Z) (SpTowerShriek.B l E Z k) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y k), L' ⊣ R'))
    (hpull : pull ≍ pullG) (he : ∀ k, e k ≍ eG k) :
    θ ≍ restrictionPullbackIso l E p h := by
  subst hC
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hpull
  have hL' (k : ℕ) := eq_of_heq (hL k)
  obtain rfl : L = fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) p :=
    funext fun k ↦ congrArg Sigma.fst (hL' k)
  obtain rfl : Rt = fun k ↦ proEtaleConstantRingPushforward (SpTowerShriek.R l E k) p :=
    funext fun k ↦ congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj (hL' k)).2)
  obtain rfl : adj = fun k ↦ proEtaleConstantRingAdjunction (SpTowerShriek.R l E k) p :=
    funext fun k ↦ eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (hL' k)).2)).2
  obtain rfl : e = eG := funext fun k ↦ eq_of_heq (he k)
  exact heq_of_eq (restrictionPullback_eq_of_unitTransition l E p h pull e hu θ hθ)

/-- **The recorded restriction comparison is canonical.** -/
theorem restrictionPullback_heq (b : SpTowerShriek.Base l E) {Z Y : Scheme.{u}} {p : Z ⟶ Y}
    (g : SpTowerShriek.Geometry l E b p) {m n : ℕ} (h : m ≤ n) :
    g.generic.restrictionPullback h ≍ restrictionPullbackIso l E p h :=
  restrictionPullback_heq_of_unitTransition l E p h g.generic.coefficients
    g.generic.coefficientTransition (fun k ↦ (g.generic.inverseImage k).modules)
    g.generic.levelPush g.generic.levelAdjunction g.generic.pull
    g.generic.ordinaryPullEvaluation (g.generic.restrictionPullback h)
    (g.generic.ordinaryPullTransition h) g.pull g.ordinaryPullEvaluation
    g.ordinaryUnitTransition g.coefficients g.transitions g.levelAdjunction_eq g.pull_eq
    g.ordinaryPullEvaluation_eq

end AlgebraicGeometry.ProEtale.SpShriekTransition
