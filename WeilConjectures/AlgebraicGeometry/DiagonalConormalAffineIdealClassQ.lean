/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module
public import WeilConjectures.AlgebraicGeometry.DiagonalConormal
public import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction
public import Mathlib.RingTheory.Kaehler.Basic
import WeilConjectures.AlgebraicGeometry.AffineOpenKernelConormalSections
import Mathlib.AlgebraicGeometry.PullbackCarrier
/-! # Affine diagonal cotangent comparison

## References

* Stacks Project, Tags 08S2, 01KJ and 01R3
-/

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct
namespace AlgebraicGeometry
variable {X S : Scheme.{u}}
-- The chart and scalar-action transports elaborate several nested sheaf module instances.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Affine diagonal cotangent equivalence and unit formula, assuming tensor coordinates
(Stacks, Tags 08S2, 01KJ and 01R3). -/
theorem diagonalConormal_affine_ideal_class_q (f : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val)
    : letI : Algebra Γ(S, V.val) Γ(X, U.val) :=
        (f.appLE V.val U.val hUV).hom.toAlgebra
      let W := (pullback.fst f f) ⁻¹ᵁ U.val ⊓ (pullback.snd f f) ⁻¹ᵁ U.val
      ∀ (r : (Γ(X, U.val) ⊗[Γ(S, V.val)] Γ(X, U.val)) ≃+* Γ(pullback f f, W)),
        (∀ a : Γ(X, U.val), r ((1 : Γ(X, U.val)) ⊗ₜ[Γ(S, V.val)] a) =
          (pullback.snd f f).appLE U.val W inf_le_right a) →
        (∀ a : Γ(X, U.val), r (a ⊗ₜ[Γ(S, V.val)] (1 : Γ(X, U.val))) =
          (pullback.fst f f).appLE U.val W inf_le_left a) →
        ∃ e : KaehlerDifferential Γ(S, V.val) Γ(X, U.val) ≃ₗ[Γ(X, U.val)]
            Γ(diagonalConormal f, U.val),
          ∀ (hδ : U.val ≤ (pullback.diagonal f) ⁻¹ᵁ W)
            (j : KaehlerDifferential.ideal Γ(S, V.val) Γ(X, U.val))
            (s : Γ(kernel (SheafOfModules.unitToPushforwardObjUnit
              (pullback.diagonal f).toRingCatSheafHom), W)),
            (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
              (pullback.diagonal f).toRingCatSheafHom)).val.app (op W) s = r j →
            e (KaehlerDifferential.fromIdeal Γ(S, V.val) Γ(X, U.val) j) =
              (diagonalConormal f).presheaf.map (homOfLE hδ).op
                (((Classical.choose (Scheme.Modules.exists_tensorPullbackAdjunction
                  (pullback.diagonal f))).unit.app
                    (kernel (SheafOfModules.unitToPushforwardObjUnit
                      (pullback.diagonal f).toRingCatSheafHom))).val.app (op W) s) := by
  classical
  dsimp only
  let : Algebra Γ(S, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
  let W := (pullback.fst f f) ⁻¹ᵁ U.val ⊓ (pullback.snd f f) ⁻¹ᵁ U.val
  intro r hright hleft
  have hpre : (pullback.diagonal f) ⁻¹ᵁ W = U.val := by
    simp only [W, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
      pullback.diagonal_fst, pullback.diagonal_snd, Scheme.Hom.id_preimage, inf_idem]
  have hδ : U.val ≤ (pullback.diagonal f) ⁻¹ᵁ W := hpre.ge
  have hW : IsAffineOpen W := by
    let g := f.resLE V.val U.val hUV
    let m := pullback.map g g f f U.val.ι U.val.ι V.val.ι
      (f.resLE_comp_ι hUV) (f.resLE_comp_ι hUV)
    have : IsAffine U.val.toScheme := U.property
    have : IsAffine V.val.toScheme := V.property
    have : IsOpenImmersion m :=
      Scheme.pullback_map_isOpenImmersion ..
    have hm : W = m.opensRange := by
      apply TopologicalSpace.Opens.ext
      rw [Scheme.Hom.coe_opensRange, Scheme.Pullback.range_map]
      simp only [Scheme.Opens.range_ι]
      rfl
    rw [hm]
    exact isAffineOpen_opensRange m
  have hp₁ (a : Γ(X, U.val)) :
      (pullback.diagonal f).appLE W U.val hδ
        ((pullback.fst f f).appLE U.val W inf_le_left a) = a := by
    have h := Scheme.Hom.appLE_comp_appLE (pullback.diagonal f)
      (pullback.fst f f) U.val W U.val inf_le_left hδ
    simp only [pullback.diagonal_fst] at h
    have hid : Scheme.Hom.appLE (𝟙 X) U.val U.val (by simp) = 𝟙 Γ(X, U.val) := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Scheme.Hom.id_preimage,
        homOfLE_refl, op_id, Category.id_comp]
      exact X.presheaf.map_id _
    rw [hid] at h
    exact congrArg (fun q ↦ q a) h
  have hp₂ (a : Γ(X, U.val)) :
      (pullback.diagonal f).appLE W U.val hδ
        ((pullback.snd f f).appLE U.val W inf_le_right a) = a := by
    have h := Scheme.Hom.appLE_comp_appLE (pullback.diagonal f)
      (pullback.snd f f) U.val W U.val inf_le_right hδ
    simp only [pullback.diagonal_snd] at h
    have hid : Scheme.Hom.appLE (𝟙 X) U.val U.val (by simp) = 𝟙 Γ(X, U.val) := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Scheme.Hom.id_preimage,
        homOfLE_refl, op_id, Category.id_comp]
      exact X.presheaf.map_id _
    rw [hid] at h
    exact congrArg (fun q ↦ q a) h
  have hmul : ((pullback.diagonal f).appLE W U.val hδ).hom.comp r.toRingHom =
      (Algebra.TensorProduct.lmul' Γ(S, V.val) :
        Γ(X, U.val) ⊗[Γ(S, V.val)] Γ(X, U.val) →ₐ[Γ(S, V.val)] Γ(X, U.val)).toRingHom := by
    apply RingHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      change (pullback.diagonal f).appLE W U.val hδ (r (a ⊗ₜ[Γ(S, V.val)] b)) = a * b
      rw [show a ⊗ₜ[Γ(S, V.val)] b =
        (a ⊗ₜ[Γ(S, V.val)] (1 : Γ(X, U.val))) *
          ((1 : Γ(X, U.val)) ⊗ₜ[Γ(S, V.val)] b) by simp]
      rw [map_mul, hleft, hright, map_mul, hp₁, hp₂]
  have hsurj : Function.Surjective
      (((pullback.diagonal f).appLE W U.val hδ).hom.comp r.toRingHom) := by
    intro a
    refine ⟨a ⊗ₜ[Γ(S, V.val)] (1 : Γ(X, U.val)), ?_⟩
    change (pullback.diagonal f).appLE W U.val hδ (r _) = a
    rw [hleft, hp₁]
  let : Module (Γ(X, U.val) ⊗[Γ(S, V.val)] Γ(X, U.val))
      Γ((Scheme.Modules.tensorPullback (pullback.diagonal f)).obj
        (kernel (SheafOfModules.unitToPushforwardObjUnit
          (pullback.diagonal f).toRingCatSheafHom)), U.val) := Module.compHom _
        (((pullback.diagonal f).appLE W U.val hδ).hom.comp r.toRingHom)
  obtain ⟨e, he⟩ := Scheme.Modules.affineOpen_kernel_conormal_sections
    (pullback.diagonal f) ⟨W, hW⟩ U hδ hpre
    (Γ(X, U.val) ⊗[Γ(S, V.val)] Γ(X, U.val)) r
    (KaehlerDifferential.ideal Γ(S, V.val) Γ(X, U.val))
    (by rw [hmul]; rfl) hsurj
  dsimp only at e he
  let eA : KaehlerDifferential Γ(S, V.val) Γ(X, U.val) ≃ₗ[Γ(X, U.val)]
      Γ(diagonalConormal f, U.val) :=
    { e.toAddEquiv with
      map_smul' := by
        intro a x
        change e (a • x) = a • e x
        refine (congrArg e (IsScalarTower.algebraMap_smul
          (Γ(X, U.val) ⊗[Γ(S, V.val)] Γ(X, U.val)) a x).symm).trans ?_
        refine (e.map_smul (algebraMap Γ(X, U.val) _ a) x).trans ?_
        change (((pullback.diagonal f).appLE W U.val hδ).hom.comp r.toRingHom)
          (algebraMap Γ(X, U.val) _ a) • e x = a • e x
        have ha : (((pullback.diagonal f).appLE W U.val hδ).hom.comp r.toRingHom)
            (algebraMap Γ(X, U.val) (Γ(X, U.val) ⊗[Γ(S, V.val)] Γ(X, U.val)) a) = a := by
          rw [hmul]
          simp [Algebra.TensorProduct.algebraMap_apply]
        exact congrArg (fun b : Γ(X, U.val) ↦ b • e x) ha }
  refine ⟨eA, ?_⟩
  intro h j s hs
  change e ((KaehlerDifferential.ideal Γ(S, V.val) Γ(X, U.val)).toCotangent j) = _
  exact he j s hs
end AlgebraicGeometry
