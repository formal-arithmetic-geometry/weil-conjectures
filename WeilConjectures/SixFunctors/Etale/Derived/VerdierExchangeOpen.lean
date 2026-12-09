/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Stability.OpenImmersion
public import WeilConjectures.SixFunctors.Etale.Derived.TensorHom

/-!
# Verdier duality exchanges extension by zero and direct image

For a quasi-compact open immersion `j : U ⟶ X`, a structure morphism `a_X : X ⟶ S` and torsion
coefficients, the Verdier duals `𝔻_X` and `𝔻_U` (taken with respect to `a_X` and `a_X ∘ j`)
satisfy `𝔻_X j_! ≅ Rj_* 𝔻_U`, naturally.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {U X S : Scheme.{u}} (j : U ⟶ X)
  (aX : X ⟶ S) [IsOpenImmersion j] [QuasiCompact j] [HasCompactification j]
  [HasCompactification aX] [HasCompactification (j ≫ aX)]

/-- **Verdier duality and extension by zero.** For a quasi-compact open immersion `j : U ⟶ X`,
with `a_X : X ⟶ S` the structure morphism of `X` and `a_U = j ≫ a_X` that of `U`, for torsion
coefficients there is an isomorphism

`𝔻_X (j_! M) ≅ Rj_* 𝔻_U M`

natural in `M`, where `j_!` is extension by zero. It is the exchange
`𝔻_X Rj_! ≅ Rj_* 𝔻_U` combined with `Rj_! ≅ j_!`. -/
theorem nonempty_verdierDual_openImmersionLowerShriek_natIso :
    Nonempty (D((j)_!open[ModuleCat.{u + 1} Λ]).op ⋙ verdierDual _ aX ≅
      verdierDual _ (j ≫ aX) ⋙ R((j)_*[ModuleCat.{u + 1} Λ])) := by
  obtain ⟨e⟩ := nonempty_verdierDual_rightDerivedLowerShriek_natIso Λ j aX
  exact ⟨Functor.isoWhiskerRight (NatIso.op (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j))
    (verdierDual _ aX) ≪≫ e⟩

end Etale

end AlgebraicGeometry
