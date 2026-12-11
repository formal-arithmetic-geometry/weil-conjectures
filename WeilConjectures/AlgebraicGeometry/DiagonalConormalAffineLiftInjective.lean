/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.DiagonalConormalDerivation
import WeilConjectures.AlgebraicGeometry.DiagonalConormalAffineIdealClassCore
import WeilConjectures.AlgebraicGeometry.DiagonalConormalAffineIdealClassQ
import WeilConjectures.AlgebraicGeometry.AffineConormalSectionsExistence
import WeilConjectures.AlgebraicGeometry.DiagonalConormal
import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction

/-! # Injectivity of the affine diagonal conormal lift

## References

* Stacks Project, Tags 08S2, 01KJ, 01R3 and 00RW
-/

@[expose] public section

universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry
variable {X S : Scheme.{u}}

/-- The lift of a normalized difference derivation has no kernel on an affine chart
(Stacks, Tags 08S2 and 00RW). -/
theorem diagonalConormal_affine_lift_injective (f : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val)
    (D : (diagonalConormal f).val.Derivation' f.pullbackPresheafToPresheaf)
    (hD : IsDiagonalConormalDerivation f D)
    (e : CommRingCat.KaehlerDifferential (f.appLE V.val U.val hUV) →ₗ[Γ(X, U.val)]
      Γ(diagonalConormal f, U.val))
    (he : ∀ a : Γ(X, U.val), e (CommRingCat.KaehlerDifferential.d a) =
      D.d (X := op U.val) a) : Function.Injective e := by
  open CategoryTheory.Limits in
  open scoped TensorProduct in
  let : Algebra Γ(S, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
  let W := (pullback.fst f f) ⁻¹ᵁ U.val ⊓ (pullback.snd f f) ⁻¹ᵁ U.val
  have hδ : U.val ≤ (pullback.diagonal f) ⁻¹ᵁ W := by
    simp only [W, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
      pullback.diagonal_fst, pullback.diagonal_snd, Scheme.Hom.id_preimage, inf_idem]
    exact le_rfl
  obtain ⟨r, hr₂, hr₁, hlift⟩ := diagonalConormal_affine_ideal_class_core f U V hUV
  obtain ⟨c, hc⟩ := diagonalConormal_affine_ideal_class_q f U V hUV r hr₂ hr₁
  have hcd (a : Γ(X, U.val)) : c (CommRingCat.KaehlerDifferential.d a) =
      D.d (X := op U.val) a := by
    let j : KaehlerDifferential.ideal Γ(S, V.val) Γ(X, U.val) :=
      ⟨(1 : Γ(X, U.val)) ⊗ₜ[Γ(S, V.val)] a - a ⊗ₜ[Γ(S, V.val)] (1 : Γ(X, U.val)),
        KaehlerDifferential.one_smul_sub_smul_one_mem_ideal Γ(S, V.val) a⟩
    obtain ⟨s, hs⟩ := hlift j
    have hs' : (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (pullback.diagonal f).toRingCatSheafHom)).val.app (op W) s =
          (pullback.snd f f).appLE U.val W inf_le_right a -
            (pullback.fst f f).appLE U.val W inf_le_left a := by
      rw [hs]
      change r (_ - _) = _
      rw [map_sub, hr₂, hr₁]
    exact (hc hδ j s hs).trans (hD U.val W inf_le_left inf_le_right hδ a s hs').symm
  have hec : e = c.toLinearMap := by
    have h : ModuleCat.ofHom e = ModuleCat.ofHom c.toLinearMap := by
      apply CommRingCat.KaehlerDifferential.ext
      intro a
      exact (he a).trans (hcd a).symm
    exact congrArg (fun g ↦ g.hom) h
  rw [hec]
  exact c.injective

end AlgebraicGeometry
