/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.TensorPullback
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import WeilConjectures.AlgebraicGeometry.Modules.FlatPullbackStalk
import WeilConjectures.AlgebraicGeometry.RestrictedTensorPullbackStalk
import WeilConjectures.AlgebraicGeometry.AffineModelStalkTensorTransport

/-! # Natural stalk comparison for the pullback of an affine tilde model

## References

* Stacks Project, Tags 008H, 0098, 008B and 01BH
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory TensorProduct

namespace AlgebraicGeometry

/-- A sheaf isomorphism to an affine tilde model induces a tensor stalk
identification, naturally for morphisms respecting the affine identifications.
There is no flatness or closed immersion hypothesis (Stacks, Tags 008H, 0098, 008B and 01BH). -/
theorem exists_affine_model_tensorPullback_stalk
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) (V : Z.Opens) (z : V.toScheme)
    (U : Y.affineOpens) (hzU : i z.val ∈ U.val) :
    let A := (Γ(Y, U.val) : Type u)
    let R := (V.toScheme.presheaf.stalk z : Type u)
    let ρ : A →+* R := ((Y.presheaf.germ U.val (i z.val) hzU) ≫
      i.stalkMap z.val ≫ V.ι.stalkMap z).hom
    letI : Algebra A R := ρ.toAlgebra
    let T := tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom
    ∃ τ : ∀ (F : Y.Modules) (M : ModuleCat.{u} A),
      ((Scheme.Modules.restrictFunctor U.val.ι).obj F ≅ T.obj M) →
        ((Scheme.Modules.restrictFunctor V.ι).obj
          ((Scheme.Modules.tensorPullback i).obj F)).presheaf.stalk z ≃+ R ⊗[A] M,
      ∀ (F G : Y.Modules) (M N : ModuleCat.{u} A) (c : F ⟶ G) (d : M ⟶ N)
        (eF : (Scheme.Modules.restrictFunctor U.val.ι).obj F ≅ T.obj M)
        (eG : (Scheme.Modules.restrictFunctor U.val.ι).obj G ≅ T.obj N),
        (Scheme.Modules.restrictFunctor U.val.ι).map c ≫ eG.hom = eF.hom ≫ T.map d →
        ∀ x, τ G N eG
          (((Scheme.Modules.restrictFunctor V.ι).map
            ((Scheme.Modules.tensorPullback i).map c)).stalkLinearMap z x) =
          d.hom.baseChange R (τ F M eF x) := by
  let ρ : (Γ(Y, U.val) : Type u) →+* (V.toScheme.presheaf.stalk z : Type u) :=
    ((Y.presheaf.germ U.val (i z.val) hzU) ≫ i.stalkMap z.val ≫ V.ι.stalkMap z).hom
  let := ρ.toAlgebra
  let φ : (Y.presheaf.stalk (i z.val) : Type u) →+*
      (V.toScheme.presheaf.stalk z : Type u) := (i.stalkMap z.val ≫ V.ι.stalkMap z).hom
  let := φ.toAlgebra
  dsimp only
  obtain ⟨β, hβ⟩ := exists_restricted_tensorPullback_stalk i V z
  obtain ⟨γ, hγ⟩ := exists_affine_model_stalk_tensor_transport i V z U hzU
  refine ⟨fun F M e ↦ (β F).trans (γ F M e), ?_⟩
  intro F G M N c d eF eG h x
  change γ G N eG (β G _) = d.hom.baseChange _ (γ F M eF (β F x))
  rw [hβ F G c x]
  exact hγ F G M N c d eF eG h (β F x)

end AlgebraicGeometry
