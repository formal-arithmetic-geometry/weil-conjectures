/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.DiagonalConormal
public import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction
public import Mathlib.RingTheory.Kaehler.Basic
import WeilConjectures.AlgebraicGeometry.DiagonalConormalAffineIdealClassCore
import WeilConjectures.AlgebraicGeometry.DiagonalConormalAffineIdealClassQ

/-! # The affine diagonal ideal class map

## References

* Stacks Project, Tags 08S2, 01KJ and 01R3
-/

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct
namespace AlgebraicGeometry
variable {X S : Scheme.{u}}

/-- On an affine diagonal chart the tensor multiplication kernel maps onto the
actual conormal sections, compatibly with the canonical tensor-pullback unit.
This statement is independent of any normalized derivation (Stacks, Tags 08S2, 01KJ and 01R3). -/
theorem diagonalConormal_affine_ideal_class (f : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    letI : Algebra Γ(S, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
    let W := (pullback.fst f f) ⁻¹ᵁ U.val ⊓ (pullback.snd f f) ⁻¹ᵁ U.val
    ∃ (r : (Γ(X, U.val) ⊗[Γ(S, V.val)] Γ(X, U.val)) ≃+* Γ(pullback f f, W))
      (q : KaehlerDifferential.ideal Γ(S, V.val) Γ(X, U.val) →ₗ[Γ(X, U.val)]
        Γ(diagonalConormal f, U.val)),
      Function.Surjective q ∧
      (∀ a : Γ(X, U.val), r ((1 : Γ(X, U.val)) ⊗ₜ[Γ(S, V.val)] a) =
        (pullback.snd f f).appLE U.val W inf_le_right a) ∧
      (∀ a : Γ(X, U.val), r (a ⊗ₜ[Γ(S, V.val)] (1 : Γ(X, U.val))) =
        (pullback.fst f f).appLE U.val W inf_le_left a) ∧
      ∀ (hδ : U.val ≤ (pullback.diagonal f) ⁻¹ᵁ W)
        (j : KaehlerDifferential.ideal Γ(S, V.val) Γ(X, U.val)),
        ∃ s : Γ(kernel (SheafOfModules.unitToPushforwardObjUnit
            (pullback.diagonal f).toRingCatSheafHom), W),
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (pullback.diagonal f).toRingCatSheafHom)).val.app (op W) s = r j ∧
          q j = (diagonalConormal f).presheaf.map (homOfLE hδ).op
            (((Classical.choose (Scheme.Modules.exists_tensorPullbackAdjunction
              (pullback.diagonal f))).unit.app
                (kernel (SheafOfModules.unitToPushforwardObjUnit
                  (pullback.diagonal f).toRingCatSheafHom))).val.app (op W) s) := by
  let : Algebra Γ(S, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
  obtain ⟨r, hr₂, hr₁, hlift⟩ := diagonalConormal_affine_ideal_class_core f U V hUV
  obtain ⟨e, he⟩ := diagonalConormal_affine_ideal_class_q f U V hUV r hr₂ hr₁
  let q := e.toLinearMap.comp
    ((KaehlerDifferential.fromIdeal Γ(S, V.val) Γ(X, U.val)).restrictScalars Γ(X, U.val))
  refine ⟨r, q, e.surjective.comp
    (KaehlerDifferential.fromIdeal_surjective Γ(S, V.val) Γ(X, U.val)), hr₂, hr₁, ?_⟩
  intro hδ j
  obtain ⟨s, hs⟩ := hlift j
  exact ⟨s, hs, he hδ j s hs⟩

end AlgebraicGeometry
