/-
Copyright (c) 2026 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import
  WeilConjectures.SixFunctors.Etale.SmoothBaseChange.HigherDirectImage.CohomPresheafLocal
public import
  WeilConjectures.SixFunctors.Etale.SmoothBaseChange.HigherDirectImage.CohomPresheafNaturality
import WeilConjectures.AlgebraicGeometry.CyclicHigherDirectImageLocalVanishing
import WeilConjectures.AlgebraicGeometry.ConstantModuleHigherDirectImageCyclicReduction

/-!
# Higher direct images as sheafified cohomology presheaves

For `h : Y ⟶ X` and `K ∈ D⁺(Y_ét, Λ)`, the `q`-th cohomology sheaf of `Rh_* K` receives a
canonical map from the presheaf `W ↦ H^q(W ×_X Y, K|)` on the small étale site of `X`
(`WeilConjectures.SixFunctors.Etale.SmoothBaseChange.HigherDirectImage.CohomPresheafBasic`). For
`h` quasi-compact and quasi-separated it identifies `R^q h_* K` with the sheafification of that
presheaf
(`WeilConjectures.SixFunctors.Etale.SmoothBaseChange.HigherDirectImage.CohomPresheafLocal`).
This file deduces a vanishing criterion for `R^q h_* (Λ/dΛ)`. That higher direct images commute
with filtered colimits is in
`WeilConjectures.SixFunctors.Etale.SmoothBaseChange.HigherDirectImage.FilteredColimit`.

## Main statements

- `AlgebraicGeometry.Etale.isZero_higherDirectImage_constantModSheaf_of_forall_exists`: the
  higher direct image `R^q h_* (Λ/dΛ)` vanishes as soon as every class of
  `H^q(U ×_X Y, ℤ/e)`, for `e ∣ d` and `U` affine étale over `X`, dies on an étale cover of `U`.

## References

- Stacks Project, Lemma 59.51.6, <https://stacks.math.columbia.edu/tag/03Q8>
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor AlgebraicGeometry.Etale

namespace AlgebraicGeometry

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- Vanishing of higher direct images of constant coefficients: let `h : Y ⟶ X` be
quasi-compact and quasi-separated and `d q : ℕ`. Suppose that for every `e ∣ d`, every affine
scheme `U` étale over `X` and every class `ξ ∈ H^q(Y ×_X U, ℤ/e)` there is an étale covering
`{V i ⟶ U}` such that `ξ` dies after pullback to every `Y ×_X V i`. Then
`R^q h_* (Λ/dΛ) = 0`. -/
@[stacks 03Q8]
theorem Etale.isZero_higherDirectImage_constantModSheaf_of_forall_exists {X Y : Scheme.{u}}
    (h : Y ⟶ X) [QuasiCompact h] [QuasiSeparated h] (d q : ℕ)
    (H : ∀ e : ℕ, e ∣ d → ∀ ⦃U : Scheme.{u}⦄ (u : U ⟶ X) [Etale u] [IsAffine U]
      (ξ : Sheaf.H ((pullback h u).constantZMod e) q),
      ∃ (ι : Type u) (V : ι → Scheme.{u}) (v : ∀ i, V i ⟶ U), (∀ i, Etale (v i)) ∧
        (∀ x : U, ∃ i y, (v i).base y = x) ∧
        ∀ i, Etale.cohomologyMap (pullback.map h (v i ≫ u) h u (𝟙 Y) (v i) (𝟙 X) (by simp)
          (by simp)) _ q ξ = 0) :
    IsZero (Etale.higherDirectImage Λ h q (Etale.constantModSheaf Λ Y d)) := by
  apply Etale.isZero_constantModHigherDirectImage_of_cyclic Λ h d q
  intro e he
  exact Etale.isZero_cyclicHigherDirectImage_of_locally_zero h e q (H e he)


end AlgebraicGeometry
