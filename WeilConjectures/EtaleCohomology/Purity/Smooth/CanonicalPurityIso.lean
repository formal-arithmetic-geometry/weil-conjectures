/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.CanonicalPurityBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality

/-!
# The canonical purity map is an isomorphism

For `f : X ⟶ Y` smooth separated of pure relative dimension `d` and a finite coefficient ring `Λ`
whose exponent is invertible on `X`, the canonical purity map
`γ_f(K) : Lf^* K(d)[2d] ⟶ Rf^! K` (`AlgebraicGeometry.Etale.canonicalSmoothPurityMap`) is an
isomorphism for every `K`, since the canonical tensor map `ω_f ⊗ᴸ Lf^* K ⟶ Rf^! K` is
(`AlgebraicGeometry.Etale.exists_dualizingComplex_iso_and_tensor`).

## Main definitions

- `AlgebraicGeometry.Etale.canonicalSmoothPurityIso`: the natural isomorphism
  `γ_f : Lf^*(-)(d)[2d] ≅ Rf^!`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ]
  {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f] [IsSeparated f]
  [HasCompactification f] [HasInvertibleExponent Λ X] {k : Type u} [Field k]
  (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]

/-- The canonical purity map `γ_f(K) : Lf^* K(d)[2d] ⟶ Rf^! K` is an isomorphism. -/
instance isIso_canonicalSmoothPurityMap
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsIso (canonicalSmoothPurityMap Λ f d aY K) := by
  obtain ⟨-, -, -, -, h⟩ := exists_dualizingComplex_iso_and_tensor Λ f d
  have := h K
  rw [canonicalSmoothPurityMap]
  infer_instance

/-- **Smooth purity, finite coefficients.** For `f : X ⟶ Y` smooth separated of pure relative
dimension `d`, the canonical purity isomorphism `γ_f(K) : Lf^* K(d)[2d] ≅ Rf^! K`, natural in
`K`, whose components are the canonical purity maps `canonicalSmoothPurityMap`. -/
noncomputable def canonicalSmoothPurityIso :
    L((f)^*[ModuleCat.{u + 1} Λ]) ⋙ twistShift Λ X d ≅ R(f)^![Λ] :=
  NatIso.ofComponents (fun K ↦ asIso (canonicalSmoothPurityMap Λ f d aY K))
    (fun φ ↦ (canonicalSmoothPurityMap_naturality Λ f d aY φ).symm)

@[simp]
lemma canonicalSmoothPurityIso_hom_app
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (canonicalSmoothPurityIso Λ f d aY).hom.app K = canonicalSmoothPurityMap Λ f d aY K :=
  rfl

end AlgebraicGeometry.Etale
