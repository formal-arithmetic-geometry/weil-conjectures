/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Etaleness of the affine fibre algebra

## References

* Stacks Project, Tag 0BJF, fibre-algebra argument
* Stacks Project, Tag 0BJF, fibre-algebra argument, and affine base change
-/

@[expose] public section
universe u
open CategoryTheory Limits
namespace AlgebraicGeometry.Scheme

/-- An affine fibre is etale precisely when its residue-field tensor algebra is etale. -/
theorem etale_fibre_iff_etale_tensor_section_algebra
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (U : Y.affineOpens) (y : Y) (hy : y ∈ U.val) :
    letI := (f.app U.val).hom.toAlgebra
    letI := (Y.evaluation U.val y hy).hom.toAlgebra
    Etale (f.fiberToSpecResidueField y) ↔
      Algebra.Etale (Y.residueField y)
        (TensorProduct (Γ(Y, U.val)) (Y.residueField y) (Γ(X, f ⁻¹ᵁ U.val))) := by
  let := (f.app U.val).hom.toAlgebra
  let := (Y.evaluation U.val y hy).hom.toAlgebra
  let hB := U.property.preimage f
  have hchart : IsPullback (Spec.map (f.app U.val)) hB.fromSpec U.property.fromSpec f := by
    apply IsOpenImmersion.isPullback
    · simpa only [Hom.appLE_eq_app] using (IsAffineOpen.SpecMap_appLE_fromSpec f U.property hB
        le_rfl).symm
    · simp
  have heval : Spec.map (Y.evaluation U.val y hy) ≫ U.property.fromSpec =
      Y.fromSpecResidueField y := by
    rw [evaluation, Spec.map_comp, Category.assoc,
      ← IsAffineOpen.fromSpecStalk, IsAffineOpen.fromSpecStalk_eq_fromSpecStalk]
    rfl
  let R := Γ(Y, U.val)
  let B := Γ(X, f ⁻¹ᵁ U.val)
  let k := Y.residueField y
  let e := pullbackSpecIso R k B
  have ht : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap k (TensorProduct R k B))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)))
      (Spec.map (Y.evaluation U.val y hy)) (Spec.map (f.app U.val)) := by
    apply IsPullback.of_iso_pullback _ e.symm
    · exact pullbackSpecIso_inv_fst' R k B
    · exact pullbackSpecIso_inv_snd R k B
    · constructor
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext r
      simp [R, B, k, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hf := ht.flip.paste_horiz hchart.flip
  rw [heval] at hf
  change Etale (pullback.snd f (Y.fromSpecResidueField y)) ↔ _
  rw [← hf.isoPullback_inv_snd, MorphismProperty.cancel_left_of_respectsIso (P := @Etale)]
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap

end AlgebraicGeometry.Scheme
