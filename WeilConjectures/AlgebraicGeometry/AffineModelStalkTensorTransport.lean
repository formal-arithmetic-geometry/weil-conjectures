/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import WeilConjectures.AlgebraicGeometry.Modules.FlatPullbackStalk
import WeilConjectures.AlgebraicGeometry.AffineModelStalkPresentation

/-! # Natural intermediate stalk tensor comparisons

## References

* Stacks Project, Tags 008H, 0098, 008B and 01BH
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory TensorProduct
namespace AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false in
/-- Natural affine-model comparison after extension from the original stalk
(Stacks, Tags 01BH and 008B). -/
theorem exists_affine_model_stalk_tensor_transport
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) (V : Z.Opens) (z : V.toScheme)
    (U : Y.affineOpens) (hzU : i z.val ∈ U.val) :
    let A := (Γ(Y, U.val) : Type u)
    let S := (Y.presheaf.stalk (i z.val) : Type u)
    let R := (V.toScheme.presheaf.stalk z : Type u)
    let φ : S →+* R := (i.stalkMap z.val ≫ V.ι.stalkMap z).hom
    letI : Algebra S R := φ.toAlgebra
    let ρ : A →+* R := ((Y.presheaf.germ U.val (i z.val) hzU) ≫
      i.stalkMap z.val ≫ V.ι.stalkMap z).hom
    letI : Algebra A R := ρ.toAlgebra
    let T := tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom
    ∃ γ : ∀ (F : Y.Modules) (M : ModuleCat.{u} A),
      ((Scheme.Modules.restrictFunctor U.val.ι).obj F ≅ T.obj M) →
        (R ⊗[S] F.presheaf.stalk (i z.val)) ≃+ R ⊗[A] M,
      ∀ (F G : Y.Modules) (M N : ModuleCat.{u} A) (c : F ⟶ G) (d : M ⟶ N)
        (eF : (Scheme.Modules.restrictFunctor U.val.ι).obj F ≅ T.obj M)
        (eG : (Scheme.Modules.restrictFunctor U.val.ι).obj G ≅ T.obj N),
        (Scheme.Modules.restrictFunctor U.val.ι).map c ≫ eG.hom = eF.hom ≫ T.map d →
        ∀ x, γ G N eG ((c.stalkLinearMap (i z.val)).baseChange R x) =
          d.hom.baseChange R (γ F M eF x) := by
  dsimp
  let A := (Γ(Y, U.val) : Type u)
  let S := (Y.presheaf.stalk (i z.val) : Type u)
  let R := (V.toScheme.presheaf.stalk z : Type u)
  let φ : S →+* R := (i.stalkMap z.val ≫ V.ι.stalkMap z).hom
  let : Algebra S R := φ.toAlgebra
  let ρ : A →+* R := ((Y.presheaf.germ U.val (i z.val) hzU) ≫
    i.stalkMap z.val ≫ V.ι.stalkMap z).hom
  let : Algebra A R := ρ.toAlgebra
  let ψ : A →+* S := (Y.presheaf.germ U.val (i z.val) hzU).hom
  let : Algebra A S := ψ.toAlgebra
  let : IsScalarTower A S R := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let T := tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom
  obtain ⟨δ, hδ⟩ := exists_affine_model_stalk_presentation (i z.val) U hzU
  let γ : ∀ (F : Y.Modules) (M : ModuleCat.{u} A),
      ((Scheme.Modules.restrictFunctor U.val.ι).obj F ≅ T.obj M) →
        (R ⊗[S] F.presheaf.stalk (i z.val)) ≃+ R ⊗[A] M := fun F M e ↦
    ((δ F M e).baseChange S R).symm.toAddEquiv.trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A S R R M).toAddEquiv
  refine ⟨γ, ?_⟩
  intro F G M N c d eF eG h x
  have hn (t : R ⊗[A] M) :
      (γ G N eG).symm (d.hom.baseChange R t) =
        (c.stalkLinearMap (i z.val)).baseChange R ((γ F M eF).symm t) := by
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
    | tmul r m =>
      change r ⊗ₜ[S] (δ G N eG) (1 ⊗ₜ[A] d.hom m) =
        r ⊗ₜ[S] c.stalkLinearMap (i z.val) ((δ F M eF) (1 ⊗ₜ[A] m))
      rw [hδ F G M N c d eF eG h]
      rfl
  apply (γ G N eG).symm.injective
  change (γ G N eG).symm ((γ G N eG)
    ((c.stalkLinearMap (i z.val)).baseChange R x)) = _
  simpa only [AddEquiv.symm_apply_apply] using (hn ((γ F M eF) x)).symm
end AlgebraicGeometry
