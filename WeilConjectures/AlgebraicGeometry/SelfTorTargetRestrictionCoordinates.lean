/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.TensorPullback
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
public import WeilConjectures.AlgebraicGeometry.DerivedTensorStructure
public import Mathlib.AlgebraicGeometry.Modules.Tilde

public import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction

public import WeilConjectures.AlgebraicGeometry.SelfTorAffineSection

public import WeilConjectures.RingTheory.SelfTorRestrictionCertificate

import WeilConjectures.AlgebraicGeometry.SelfTorChosenResolutionCharts
import WeilConjectures.RingTheory.SelfTorRestrictionResolutionIndependence

/-! # Affine Tor coordinates compatible with resolution-induced restriction

Derived-homology coordinates on affine charts that commute with the algebraic Tor restriction
maps induced by resolutions.

## References

* [Stacks, Tag 06YH]
* [Stacks, Tag 06YG]
* [Stacks, Tag 00LS]
* [Stacks, Tag 01I6]
-/

@[expose] public section
set_option autoImplicit false
universe u w
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem restrict_homologyπ
    (A B : Type u) [CommRing A] [CommRing B] (φ : A →+* B)
    (L : ChainComplex (ModuleCat.{u} B) ℕ) (n : ℕ) :
    (((ModuleCat.restrictScalars φ).mapHomologicalComplex (.down ℕ)).obj L).homologyπ n ≫
      ((L.sc n).mapHomologyIso (ModuleCat.restrictScalars φ)).hom =
    ((L.sc n).mapCyclesIso (ModuleCat.restrictScalars φ)).hom ≫
      (ModuleCat.restrictScalars φ).map (L.homologyπ n) := by
  let S := L.sc n
  let F := ModuleCat.restrictScalars φ
  change (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
    (S.mapCyclesIso F).hom ≫ F.map S.homologyπ
  let h := S.homologyData.left
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [(h.map F).homologyπ_comp_homologyIso_hom_assoc]
  change (h.map F).cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv = _
  rw [← F.map_comp, h.π_comp_homologyIso_inv, F.map_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem tensorComparison_cycle_formula
    (A B : Type u) [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (φ : A →+* B) (n : ℕ)
    (P : ProjectiveResolution (ModuleCat.of A (A ⧸ I)))
    (R : ProjectiveResolution (ModuleCat.of B (B ⧸ J)))
    (k : ((tensorRight (ModuleCat.of A (A ⧸ I))).mapHomologicalComplex
        (.down ℕ)).obj P.complex ⟶
      ((ModuleCat.restrictScalars φ).mapHomologicalComplex (.down ℕ)).obj
        (((tensorRight (ModuleCat.of B (B ⧸ J))).mapHomologicalComplex
          (.down ℕ)).obj R.complex)) :
    let TA := (tensorRight (ModuleCat.of A (A ⧸ I))).mapHomologicalComplex (.down ℕ)
    let TB := (tensorRight (ModuleCat.of B (B ⧸ J))).mapHomologicalComplex (.down ℕ)
    let e := ((TB.obj R.complex).sc n).mapHomologyIso (ModuleCat.restrictScalars φ)
    let q := fun x ↦
      (R.isoLeftDerivedObj (tensorRight (ModuleCat.of B (B ⧸ J))) n).inv
        (e.hom (HomologicalComplex.homologyMap k n
          ((P.isoLeftDerivedObj (tensorRight (ModuleCat.of A (A ⧸ I))) n).hom x)))
    ∀ (z : (TA.obj P.complex).cycles n) (w : (TB.obj R.complex).cycles n),
      (TB.obj R.complex).iCycles n w = k.f n ((TA.obj P.complex).iCycles n z) →
      (R.isoLeftDerivedObj (tensorRight (ModuleCat.of B (B ⧸ J))) n).hom
        (q ((P.isoLeftDerivedObj (tensorRight (ModuleCat.of A (A ⧸ I))) n).inv
          ((TA.obj P.complex).homologyπ n z))) =
        (TB.obj R.complex).homologyπ n w := by
  intro TA TB e q z w hw
  let eP := P.isoLeftDerivedObj (tensorRight (ModuleCat.of A (A ⧸ I))) n
  let eR := R.isoLeftDerivedObj (tensorRight (ModuleCat.of B (B ⧸ J))) n
  have hP := congrArg (fun f ↦ f ((TA.obj P.complex).homologyπ n z)) eP.inv_hom_id
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hP
  have hR := congrArg (fun f ↦ f (e.hom (HomologicalComplex.homologyMap k n
    ((TA.obj P.complex).homologyπ n z)))) eR.inv_hom_id
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hR
  change eR.hom (eR.inv (e.hom (HomologicalComplex.homologyMap k n
    (eP.hom (eP.inv ((TA.obj P.complex).homologyπ n z)))))) = _
  rw [hP, hR]
  let zF := HomologicalComplex.cyclesMap k n z
  let ec := ((TB.obj R.complex).sc n).mapCyclesIso (ModuleCat.restrictScalars φ)
  have hπ := congrArg (fun f ↦ f z) (HomologicalComplex.homologyπ_naturality k n)
  simp only [ConcreteCategory.comp_apply] at hπ
  rw [hπ]
  have heπ := congrArg (fun f ↦ f zF) (restrict_homologyπ A B φ (TB.obj R.complex) n)
  simp only [ConcreteCategory.comp_apply] at heπ
  have hec := congrArg (fun f ↦ f zF)
    (((TB.obj R.complex).sc n).mapCyclesIso_hom_iCycles (ModuleCat.restrictScalars φ))
  have hkc := congrArg (fun f ↦ f z) (HomologicalComplex.cyclesMap_i k n)
  simp only [ConcreteCategory.comp_apply] at hec hkc
  have hcw : ec.hom zF = w := by
    apply (ModuleCat.mono_iff_injective ((TB.obj R.complex).iCycles n)).mp inferInstance
    exact hec.trans (hkc.trans hw.symm)
  exact heπ.trans (congrArg ((TB.obj R.complex).homologyπ n) hcw)


/-- The derived-homology coordinates commute with the actual algebraic Tor restriction
on every Tor element. -/
theorem exists_selfTor_target_restriction_coordinates
    {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))]
    [IsClosedImmersion i] (n : ℕ) :
    let B := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
    let S := DerivedCategory.singleFunctor
      (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) 0
    let Q := (Scheme.Modules.tensorPullback i).obj
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) (-(n : ℤ))).obj
          (S.obj B ⊗ S.obj B))
    let T := fun U : Y.affineOpens ↦
      tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom ⋙
        Scheme.Modules.pushforward U.val.ι ⋙ Scheme.Modules.tensorPullback i
    ∃ t : ∀ U : Y.affineOpens,
        ((T U).obj _).over (i ⁻¹ᵁ U.val) ≅ Q.over (i ⁻¹ᵁ U.val),
      ∀ (V U : Y.affineOpens) (h : V.val ≤ U.val)
        (_hbasic : ∃ f : Γ(Y, U.val), Y.basicOpen f = V.val),
        ∃ q : (((Tor' (ModuleCat.{u} (Γ(Y, U.val) : Type u)) n).obj
            (ModuleCat.of _ ((Γ(Y, U.val) : Type u) ⧸ i.ker.ideal U))).obj
            (ModuleCat.of _ ((Γ(Y, U.val) : Type u) ⧸ i.ker.ideal U))) →
          (((Tor' (ModuleCat.{u} (Γ(Y, V.val) : Type u)) n).obj
            (ModuleCat.of _ ((Γ(Y, V.val) : Type u) ⧸ i.ker.ideal V))).obj
            (ModuleCat.of _ ((Γ(Y, V.val) : Type u) ⧸ i.ker.ideal V))),
          IsSelfTorRestrictionMap (Γ(Y, U.val) : Type u) (Γ(Y, V.val) : Type u)
            (i.ker.ideal U) (i.ker.ideal V) (Y.presheaf.map (homOfLE h).op).hom n q ∧
          ∀ x,
            (t U).hom.val.app (op (Over.mk (homOfLE (i.preimage_mono h))))
                (((T U).obj _).val.map (homOfLE (i.preimage_mono h)).op
                  (selfTorAffineSection i U _ x)) =
              (t V).hom.val.app (op (Over.mk (𝟙 (i ⁻¹ᵁ V.val))))
                (selfTorAffineSection i V _ (q x))  := by
  obtain ⟨t, ht⟩ := exists_selfTor_chosen_resolution_charts.{u, w} i n
  refine ⟨t, ?_⟩
  intro V U h hbasic
  obtain ⟨ψ, a, k, hψ, ha, hk, hsections⟩ := ht V U h hbasic
  let A := (Γ(Y, U.val) : Type u)
  let C := (Γ(Y, V.val) : Type u)
  let I := i.ker.ideal U
  let J := i.ker.ideal V
  let φ := (Y.presheaf.map (homOfLE h).op).hom
  let P := projectiveResolution (ModuleCat.of A (A ⧸ I))
  let R := projectiveResolution (ModuleCat.of C (C ⧸ J))
  let TC := (tensorRight (ModuleCat.of C (C ⧸ J))).mapHomologicalComplex (.down ℕ)
  let e := ((TC.obj R.complex).sc n).mapHomologyIso (ModuleCat.restrictScalars φ)
  let q := fun x ↦
    (R.isoLeftDerivedObj (tensorRight (ModuleCat.of C (C ⧸ J))) n).inv
      (e.hom (HomologicalComplex.homologyMap k n
        ((P.isoLeftDerivedObj (tensorRight (ModuleCat.of A (A ⧸ I))) n).hom x)))
  refine ⟨q, ?_, hsections⟩
  apply selfTor_restriction_certificate_of_resolution A C I J φ n q P R
    ψ a k hψ ha hk
  exact tensorComparison_cycle_formula A C I J φ n P R k

end AlgebraicGeometry
