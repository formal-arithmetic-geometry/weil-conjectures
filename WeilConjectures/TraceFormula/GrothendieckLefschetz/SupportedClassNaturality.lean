/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalProductMap
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.SupportedClass

/-!
# Naturality of the supported classes, finite coefficients

For a cohomological correspondence `c` on `X` and `f : K₁ ⟶ K₂` in `Dctf(X, Λ)` intertwining
coefficient maps `u₁`, `u₂` on `K₁`, `K₂`, the supported classes satisfy
`(𝟙 ⊠ 𝔻 f) ∘ σ_{K₂}(u₂) = (f ⊠ 𝟙) ∘ σ_{K₁}(u₁)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.supportedClass_naturality`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- **Naturality of the supported classes**: for `f : K₁ ⟶ K₂` intertwining coefficient maps
`u₁`, `u₂` on `K₁`, `K₂` (`Lc₂^* f ≫ u₂ = u₁ ≫ Rc₁^! f`), the supported classes satisfy
`(𝟙 ⊠ 𝔻 f) ∘ σ_{K₂}(u₂) = (f ⊠ 𝟙) ∘ σ_{K₁}(u₁)` as morphisms `Rs_! Λ_C ⟶ K₂ ⊠ 𝔻 K₁`. -/
theorem supportedClass_naturality
    {K₁ K₂ : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (h₁ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₁)
    (h₂ : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₂) (f : K₁ ⟶ K₂)
    (u₁ : (D((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K₁ ⟶ (R(c.c₁)^![Λ]).obj K₁)
    (u₂ : (D((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K₂ ⟶ (R(c.c₁)^![Λ]).obj K₂)
    (hf : (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).map f ≫ (c.withCoeff K₂ u₂).coeff =
      (c.withCoeff K₁ u₁).coeff ≫ (R(c.c₁)^![Λ]).map f) :
    (c.withCoeff K₂ u₂).supportedClass h₂ ≫
        externalProductMap (ModuleCat.{u + 1} Λ) a a (𝟙 K₂) ((verdierDual Λ a).map f.op) =
      (c.withCoeff K₁ u₁).supportedClass h₁ ≫
        externalProductMap (ModuleCat.{u + 1} Λ) a a f (𝟙 ((verdierDual Λ a).obj (op K₁))) := by
  sorry

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
