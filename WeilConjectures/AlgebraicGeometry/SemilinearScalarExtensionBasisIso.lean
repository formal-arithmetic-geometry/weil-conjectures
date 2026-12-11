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

Let `A : ScalarData φ` be normalized scalar-extension data along `φ : R ⟶ R'`, and let
`a : Y ⟶ res φ M` be a morphism from an `R`-module sheaf to the restriction of an `R'`-module
sheaf. Suppose that on every object `U` there is a finite family `b` in `R'(U)` which is a basis
of `R'(U)` over `R(U)` and such that `y ↦ ∑ᵢ bᵢ • a(yᵢ)` is a bijection `Y(U)^ι ≃ M(U)`. Then the
adjoint transpose `E Y ⟶ M` of `a` is an isomorphism.

## Main statements

* `ScalarData.isIso_homEquiv_symm_of_basis`: the transpose is an isomorphism.

## Implementation details

The transpose, composed with the sheafification unit, is the sectionwise map
`β ⊗ y ↦ β • a(y)` on the presheaf `R' ⊗_R Y`. The basis hypotheses make it bijective on every
section, hence an isomorphism of presheaves of modules, and the transpose is its sheafification
followed by the (invertible) counit.
-/

@[expose] public noncomputable section

universe c v r

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings

namespace WeilConjectures.SemilinearSections

variable {C : Type c} [Category.{v} C] [EssentiallySmall.{r} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J CommRingCat.{r}} {φ : R ⟶ R'}

/-- If on every section `R'` has a finite `R`-basis `b` along `φ` and `y ↦ ∑ᵢ bᵢ • a(yᵢ)` is
bijective, then the transpose of `a : Y ⟶ res φ M` under the ordinary scalar-extension
adjunction is an isomorphism. -/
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
    have h1 : ψ.app U ((1 : R'.obj.obj U) ⊗ₜ[R.obj.obj U, (φ.hom.app U).hom] y) =
        (eqToHom (A.model.obj_eq Y).symm ≫ f).val.app U (extensionUnit φ Y U y) := rfl
    have h2 : A.ordinaryAdjunction.homEquiv Y M f = a := Equiv.apply_symm_apply _ _
    rw [Adjunction.homEquiv_unit] at h2
    rw [h1, ← A.unit_section, ← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
      ← SheafOfModules.comp_val, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← h2]
    rfl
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
