/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass

/-!
# The supported class of a cohomological correspondence, finite coefficients

Let `c = (C, c₁, c₂, u)` be a cohomological correspondence on `K ∈ Dctf(X, Λ)` with support
`s = (c₁, c₂) : C ⟶ X ×_s X`. Its *supported class* is the morphism
`σ_K(u) : Rs_! Λ_C ⟶ K ⊠ 𝔻_X K`, the `Rs_! ⊣ Rs^!` adjoint of the mate `ũ : Λ_C ⟶ 𝓗_c(K)`
followed by the external duality isomorphism `𝓗_c(K) ≅ Rs^! (K ⊠ 𝔻_X K)`. The trace class of `c`
is the image of `e_K ∘ σ_K(u) : Rs_! Λ_C ⟶ RΔ_* ω_X` under an additive map which only depends on
the scheme and the legs of `c`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_traceClassOfKernel`).

## Main definitions

- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.withCoeff`: the correspondence with the same
  scheme and legs and another coefficient object and map.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClassOfKernel`: the additive map
  `Hom(Rs_! Λ_C, RΔ_* ω_X) →+ Hom(Λ_Fix(c), ω_Fix(c))`.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.supportedClass`: the supported class.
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

/-- The correspondence with the scheme and the legs of `c` and the coefficient map
`u' : c₂^* K' ⟶ Rc₁^! K'` on another object `K'`. -/
@[simps]
def withCoeff (K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (u' : (D((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K' ⟶ (R(c.c₁)^![Λ]).obj K') :
    CohomologicalCorrespondence Λ a K' where
  C := c.C
  c₁ := c.c₁
  c₂ := c.c₂
  w := c.w
  isSeparated := c.isSeparated
  locallyOfFiniteType := c.locallyOfFiniteType
  quasiCompact := c.quasiCompact
  u := u'

/-- The tail `Rs^! RΔ_* ω_X ≅ Rι_* Rd^! ω_X ≅ Rι_* ω_Fix(c)` of the trace morphism: dual base
change in the cartesian fixed square and the composition isomorphism of the dualizing
complexes. -/
noncomputable def traceMapTail :
    (R(c.support)^![Λ]).obj
        ((R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) ⟶
      (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).obj
        (dualizingComplex Λ c.fixedSchemeHom) :=
  ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ
      (isPullback_fixedScheme a c.c₁ c.c₂ c.w)).app (dualizingComplex Λ a)).hom ≫
    (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).map
      (rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a
        (rightDerivedLowerShriekCompIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a)).hom

/-- The additive map `Hom(Rs_! Λ_C, RΔ_* ω_X) →+ Hom(Λ_Fix(c), ω_Fix(c))` through which the trace
class factors: the `Rs_! ⊣ Rs^!` adjoint, the tail of the trace morphism and the `Lι^* ⊣ Rι_*`
adjoint, read through `Λ_Fix(c) ≅ Lι^* Λ_C`. -/
noncomputable def traceClassOfKernel :
    ((R(c.support)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _) ⟶
        (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) →+
      BorelMooreSection Λ c.fixedSchemeHom :=
  (Preadditive.leftComp _ (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ)
      (fixedSchemeι a c.c₁ c.c₂ c.w)).inv).comp
    (((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (fixedSchemeι a c.c₁ c.c₂ c.w)).homAddEquiv _ _).symm.toAddMonoidHom.comp
    ((Preadditive.rightComp _ c.traceMapTail).comp
      ((rightDerivedUpperShriekAdjunction Λ c.support).homAddEquiv _ _).toAddMonoidHom))

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The *supported class* `σ_K(u) : Rs_! Λ_C ⟶ K ⊠ 𝔻_X K` of a cohomological correspondence on
`K ∈ Dctf(X, Λ)`: the `Rs_! ⊣ Rs^!` adjoint of the mate `ũ : Λ_C ⟶ 𝓗_c(K)` followed by the external
duality isomorphism `𝓗_c(K) ≅ Rs^! (K ⊠ 𝔻_X K)`. -/
noncomputable def supportedClass (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    (R(c.support)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _) ⟶
      externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) :=
  ((rightDerivedUpperShriekAdjunction Λ c.support).homEquiv _ _).symm
    (c.mate ≫ (c.verdierDualityIso hK).hom)

/-- The trace class is the image of `e_K ∘ σ_K(u) : Rs_! Λ_C ⟶ RΔ_* ω_X` under
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClassOfKernel`. -/
theorem traceClass_eq_traceClassOfKernel
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.traceClass hK = c.traceClassOfKernel (c.supportedClass hK ≫ evaluationKernel a K) := by
  simp only [traceClassOfKernel, supportedClass, AddMonoidHom.coe_comp, Function.comp_apply,
    AddEquiv.coe_toAddMonoidHom, Adjunction.homAddEquiv_apply, Adjunction.homAddEquiv_symm_apply,
    Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  simp only [traceClass, traceMap, traceMapTail, Preadditive.leftComp, Preadditive.rightComp,
    AddMonoidHom.mk'_apply, Category.assoc]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
