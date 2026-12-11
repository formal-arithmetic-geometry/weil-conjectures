/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SemilinearSystemModels
public import WeilConjectures.Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Scalar extension transposes along sectionwise bases

test
-/

@[expose] public noncomputable section

universe c v r

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings

namespace WeilConjectures.SemilinearSections

variable {C : Type c} [Category.{v} C] [EssentiallySmall.{r} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J CommRingCat.{r}} {φ : R ⟶ R'}

theorem ScalarData.isIso_homEquiv_symm_of_basis (A : ScalarData.{c, v, r} φ)
    {Y : Mod.{c, v, r} J R} {M : Mod.{c, v, r} J R'} (a : Y ⟶ (res.{c, v, r} φ).obj M)
    (h : ∀ U : Cᵒᵖ, ∃ (ι : Type r) (_ : Fintype ι) (b : ι → R'.obj.obj U),
      Function.Bijective (fun t : ι → R.obj.obj U ↦ ∑ i, φ.hom.app U (t i) * b i) ∧
      Function.Bijective (fun y : ι → Y.val.obj U ↦
        ∑ i, b i • (show M.val.obj U from a.val.app U (y i)))) :
    IsIso ((A.ordinaryAdjunction.homEquiv Y M).symm a) := by
  let f := (A.ordinaryAdjunction.homEquiv Y M).symm a
  let adj := PresheafOfModules.sheafificationAdjunction.{r, v, r, c}
    (𝟙 (ring.{c, v, r} J R').obj)
  let ψ := adj.homEquiv _ _ (eqToHom (A.model.obj_eq Y).symm ≫ f)
  have hψ (U : Cᵒᵖ) (y : Y.val.obj U) :
      ψ.app U ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U, (φ.hom.app U).hom] y) = a.val.app U y := by
    sorry
  have hbij (U : Cᵒᵖ) : Function.Bijective (ψ.app U) := by
    obtain ⟨ι, _, b, hb, hy⟩ := h U
    let _ : Module (R.obj.obj U) (R'.obj.obj U) := Module.compHom _ (φ.hom.app U).hom
    have key := TensorProduct.bijective_sum_tmul_of_bijective_sum
      (X := Y.val.obj U) (φ.hom.app U).hom (fun _ _ ↦ rfl) b hb
    have heq (y : ι → Y.val.obj U) :
        ψ.app U (∑ i, b i ⊗ₜ[R.obj.obj U, (φ.hom.app U).hom] y i) =
          ∑ i, b i • (show M.val.obj U from a.val.app U (y i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hψ]
      have hs := ModuleCat.ExtendScalars.smul_tmul (f := (φ.hom.app U).hom)
        (M := Y.val.obj U) (b i) 1 (y i)
      rw [mul_one] at hs
      rw [← hs]
      exact (ψ.app U).hom.map_smul _ _
    refine (Function.Bijective.of_comp_iff _ key).1 ?_
    simpa only [Function.comp_def, heq] using hy
  have : IsIso ψ := by
    rw [← isIso_iff_of_reflects_iso ψ (PresheafOfModules.toPresheaf _),
      NatTrans.isIso_iff_isIso_app]
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).2 (hbij U)
  have hf : IsIso ((adj.homEquiv _ M).symm ψ) := by
    rw [Adjunction.homEquiv_counit]
    infer_instance
  rw [Equiv.symm_apply_apply] at hf
  exact IsIso.of_isIso_comp_left (eqToHom (A.model.obj_eq Y).symm) f

end WeilConjectures.SemilinearSections
