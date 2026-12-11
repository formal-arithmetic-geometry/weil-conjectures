/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.DiagonalConormalDerivation
import WeilConjectures.AlgebraicGeometry.DiagonalConormalAffineIdealClass

/-! # Generation of affine conormal sections by the difference derivation

## References

* Stacks Project, Tags 08S2, 01KJ, 01R3 and 00RW
-/

@[expose] public section

universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry
variable {X S : Scheme.{u}}

/-- The values of a normalized difference derivation generate affine conormal sections
(Stacks, Tags 08S2, 01R3 and 00RW). -/
theorem diagonalConormal_affine_derivation_span (f : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val)
    (D : (diagonalConormal f).val.Derivation' f.pullbackPresheafToPresheaf)
    (hD : IsDiagonalConormalDerivation f D) :
    Submodule.span Γ(X, U.val) (Set.range (fun a : Γ(X, U.val) ↦
      D.d (X := op U.val) a)) = ⊤ :=
  open CategoryTheory.Limits in
  open scoped TensorProduct in
  by
  let : Algebra Γ(S, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
  let W := (pullback.fst f f) ⁻¹ᵁ U.val ⊓ (pullback.snd f f) ⁻¹ᵁ U.val
  have hδ : U.val ≤ (pullback.diagonal f) ⁻¹ᵁ W := by
    simp only [W, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
      pullback.diagonal_fst, pullback.diagonal_snd, Scheme.Hom.id_preimage, inf_idem]
    exact le_rfl
  obtain ⟨r, q, hq, hr₂, hr₁, hclass⟩ := diagonalConormal_affine_ideal_class f U V hUV
  let t (a : Γ(X, U.val)) : KaehlerDifferential.ideal Γ(S, V.val) Γ(X, U.val) :=
    ⟨(1 : Γ(X, U.val)) ⊗ₜ[Γ(S, V.val)] a - a ⊗ₜ[Γ(S, V.val)] (1 : Γ(X, U.val)),
      KaehlerDifferential.one_smul_sub_smul_one_mem_ideal Γ(S, V.val) a⟩
  have hqt (a : Γ(X, U.val)) : q (t a) = D.d (X := op U.val) a := by
    obtain ⟨s, hs, hqs⟩ := hclass hδ (t a)
    have hs' : (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (pullback.diagonal f).toRingCatSheafHom)).val.app (op W) s =
          (pullback.snd f f).appLE U.val W inf_le_right a -
            (pullback.fst f f).appLE U.val W inf_le_left a := by
      rw [hs]
      change r (_ - _) = _
      rw [map_sub, hr₂, hr₁]
    exact hqs.trans (hD U.val W inf_le_left inf_le_right hδ a s hs').symm
  have ht : Submodule.span Γ(X, U.val) (Set.range t) = ⊤ := by
    exact (Submodule.span_range_subtype_eq_top_iff
      ((KaehlerDifferential.ideal Γ(S, V.val) Γ(X, U.val)).restrictScalars Γ(X, U.val))
      (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal Γ(S, V.val))).mpr
        (KaehlerDifferential.submodule_span_range_eq_ideal Γ(S, V.val) Γ(X, U.val))
  have hrange : q '' Set.range t =
      Set.range (fun a : Γ(X, U.val) ↦ D.d (X := op U.val) a) := by
    rw [← Set.range_comp]
    congr 1
    funext a
    exact hqt a
  rw [← hrange]
  calc
    Submodule.span Γ(X, U.val) (q '' Set.range t) =
        (Submodule.span Γ(X, U.val) (Set.range t)).map q :=
      (Submodule.map_span q (Set.range t)).symm
    _ = ⊤ := by
      rw [ht]
      exact (Submodule.map_top q).trans (LinearMap.range_eq_top.mpr hq)

end AlgebraicGeometry
