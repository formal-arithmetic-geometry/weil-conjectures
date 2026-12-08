/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass

/-!
# Vanishing of the corner terms of the open–closed decomposition at a rational point

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` a separated `Ω`-scheme of
finite type, `j : U ⟶ X` a quasi-compact open immersion and `x : Spec Ω ⟶ X` a closed point not in
the image of `j`. For `B` on `U` and `A` on the point, the pieces `K' = j_! B` and `K'' = Rx_* A`
have disjoint supports. This file states the vanishing of the corner morphism groups on `X ×_Ω X`
used by the additivity of trace classes along the open–closed triangle
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_add_of_distTriang`):

* no morphism of degree `-1` from the class `R(𝟙, h)_! Λ_X` of the graph of an endomorphism `h`
  fixing `x` to `Rx_* A ⊠ 𝔻_X (j_! B)`
  (`AlgebraicGeometry.Etale.eq_zero_of_lowerShriek_graph_closedPiece`);
* no morphism of degree `-1` from `j_! B ⊠ 𝔻_X K` or from `K ⊠ 𝔻_X (Rx_* A)` to
  `Rx_* A' ⊠ 𝔻_X (j_! B')` (`AlgebraicGeometry.Etale.eq_zero_of_openPiece_closedPiece`,
  `AlgebraicGeometry.Etale.eq_zero_of_closedPiece_closedPiece`);
* no morphism of degree `1` from `j_! B ⊠ 𝔻_X (Rx_* A)` to `RΔ_* ω_X`
  (`AlgebraicGeometry.Etale.eq_zero_of_openPiece_shift_diagonal`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ]

section Corners

variable [Finite Λ] {Ω : Type u} [Field Ω] [HasInvertibleExponent Λ (Spec (.of Ω))]
  {X U : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j] {x : Spec (.of Ω) ⟶ X}
  [IsClosedImmersion x]

/-- There is no morphism of degree `-1` from the class `R(𝟙, h)_! Λ_X` of the graph of an
endomorphism `h` fixing `x` to `Rx_* A ⊠ 𝔻_X (j_! B)`. -/
theorem eq_zero_of_lowerShriek_graph_closedPiece (hjx : Disjoint (Set.range j.base)
      (Set.range x.base)) {h : X ⟶ X} (w : 𝟙 X ≫ a = h ≫ a)
    [HasCompactification (pullback.lift (𝟙 X) h w)] (hx : x ≫ h = x)
    {A : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B)
    (φ : (R(pullback.lift (𝟙 X) h w)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)
        ((verdierDual Λ a).obj (op ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B))))⟦(-1 : ℤ)⟧) :
    φ = 0 := by
  sorry

/-- There is no morphism of degree `-1` from `j_! B ⊠ 𝔻_X K` to `Rx_* A ⊠ 𝔻_X (j_! B')`. -/
theorem eq_zero_of_openPiece_closedPiece (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    {A : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B B' : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B)
    (hB' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B')
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    (φ : externalProduct (ModuleCat.{u + 1} Λ) a a ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B)
        ((verdierDual Λ a).obj (op K)) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A)
        ((verdierDual Λ a).obj (op ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B'))))⟦(-1 : ℤ)⟧) :
    φ = 0 := by
  sorry

/-- There is no morphism of degree `-1` from `K ⊠ 𝔻_X (Rx_* A)` to `Rx_* A' ⊠ 𝔻_X (j_! B)`. -/
theorem eq_zero_of_closedPiece_closedPiece (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    {A A' : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (hA' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A')
    (hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B)
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    (φ : externalProduct (ModuleCat.{u + 1} Λ) a a K
        ((verdierDual Λ a).obj (op ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A))) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A')
        ((verdierDual Λ a).obj (op ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B))))⟦(-1 : ℤ)⟧) :
    φ = 0 := by
  sorry

/-- The corner `j_! B ⊠ 𝔻_X (Rx_* A)`, supported on `U ×_s {x}`, has no morphism of degree `1`
to `RΔ_* ω_X`. -/
theorem eq_zero_of_openPiece_shift_diagonal [HasCompactification a]
    (hjx : Disjoint (Set.range j.base) (Set.range x.base))
    {A : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hA : constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ A)
    (hB : constructibleFiniteTor (ModuleCat.{u + 1} Λ) U B)
    (φ : (externalProduct (ModuleCat.{u + 1} Λ) a a ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj B)
        ((verdierDual Λ a).obj (op ((R((x)_*[ModuleCat.{u + 1} Λ])).obj A))))⟦(1 : ℤ)⟧ ⟶
      (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) :
    φ = 0 := by
  sorry

end Corners

end AlgebraicGeometry.Etale
