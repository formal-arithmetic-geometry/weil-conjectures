/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.GlobalOperator
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClassTriangle

/-!
# Additivity of the trace classes of graph correspondences along a triangle

For a graph correspondence `(𝟙, h)` with coefficient `ψ : Lh^* K ⟶ K`, a distinguished triangle
`K' ⟶ K ⟶ K'' ⟶ K'⟦1⟧` in `Dctf(X, Λ)` and coefficients `ψ'`, `ψ''` of the graph of `h` on `K'`,
`K''` compatible with `ψ`, the trace classes are additive, `Tr(ψ) = Tr(ψ') + Tr(ψ'')`, as soon as
the four corner morphism groups vanish. This is the additivity of trace classes along a
distinguished triangle
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_add_of_distTriang`) for the
graph correspondences, whose coefficient maps are `ψ`, `ψ'`, `ψ''` read through `R(𝟙 X)^! ≅ 𝟭`.

## Main statements

- `CohomologicalCorrespondence.traceClass_graphOfLeftDerived_eq_add_of_distTriang`
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ]

/-! ### The coefficient maps of graph correspondences -/

namespace CohomologicalCorrespondence

variable [Finite Λ] {Ω : Type u} [Field Ω] {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)}
  [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The coefficient map of the graph correspondence with coefficient `ψ` is `ψ` followed by
`𝟭 ≅ R(𝟙 X)^!`. -/
lemma coeff_graphOfLeftDerived_eq (h : X ⟶ X) (hh : h ≫ a = a)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (graphOfLeftDerived h hh ψ).coeff = ψ ≫ (rightDerivedUpperShriekIdIso Λ X).inv.app K :=
  (Iso.eq_comp_inv ((rightDerivedUpperShriekIdIso Λ X).app K)).2
    (coeff_graphOfLeftDerived_comp h hh ψ)

/-- The graph correspondence with another coefficient `ψ'`, written with
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.withCoeff`, has coefficient map `ψ'`
followed by `𝟭 ≅ R(𝟙 X)^!`. -/
lemma withCoeff_graphOfLeftDerived_coeff (h : X ⟶ X) (hh : h ≫ a = a)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    {K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ' : L((h)^*[ModuleCat.{u + 1} Λ]).obj K' ⟶ K') :
    ((graphOfLeftDerived h hh ψ).withCoeff K'
        (((leftDerivedUpperStarIsoMapDerivedCategory _ h).inv.app K' ≫ ψ') ≫
          (rightDerivedUpperShriekIdIso Λ X).inv.app K')).coeff =
      ψ' ≫ (rightDerivedUpperShriekIdIso Λ X).inv.app K' :=
  coeff_graphOfLeftDerived_eq h hh ψ'

/-- The graph correspondence with coefficient `ψ`, with its coefficient replaced by that of
`ψ'`, is the graph correspondence with coefficient `ψ'`. -/
lemma withCoeff_graphOfLeftDerived (h : X ⟶ X) (hh : h ≫ a = a)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    {K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ' : L((h)^*[ModuleCat.{u + 1} Λ]).obj K' ⟶ K') :
    (graphOfLeftDerived h hh ψ).withCoeff K'
        (((leftDerivedUpperStarIsoMapDerivedCategory _ h).inv.app K' ≫ ψ') ≫
          (rightDerivedUpperShriekIdIso Λ X).inv.app K') =
      graphOfLeftDerived h hh ψ' :=
  rfl

/-- The trace class of the graph correspondence with coefficient `ψ`, with its coefficient
replaced by that of `ψ'`, is the trace class of the graph correspondence with coefficient
`ψ'`. -/
lemma traceClass_withCoeff_graphOfLeftDerived [HasInvertibleExponent Λ (Spec (.of Ω))]
    (h : X ⟶ X) (hh : h ≫ a = a) (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    {K' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K')
    (ψ' : L((h)^*[ModuleCat.{u + 1} Λ]).obj K' ⟶ K') :
    @Eq (BorelMooreSection Λ (graphOfLeftDerived h hh ψ).fixedSchemeHom)
      (((graphOfLeftDerived h hh ψ).withCoeff K'
        (((leftDerivedUpperStarIsoMapDerivedCategory _ h).inv.app K' ≫ ψ') ≫
          (rightDerivedUpperShriekIdIso Λ X).inv.app K')).traceClass hK')
      ((graphOfLeftDerived h hh ψ').traceClass hK') :=
  rfl

/-- **Additivity of the trace classes of a graph correspondence along a distinguished
triangle**: for a distinguished triangle `K' ⟶ K ⟶ K'' ⟶ K'⟦1⟧` in `Dctf(X, Λ)` and coefficients
`ψ'`, `ψ''` of the graph of `h` on `K'`, `K''` compatible with `ψ`, if the four corner morphism
groups vanish then `Tr(ψ) = Tr(ψ') + Tr(ψ'')`. -/
theorem traceClass_graphOfLeftDerived_eq_add_of_distTriang
    [HasInvertibleExponent Λ (Spec (.of Ω))] (h : X ⟶ X) (hh : h ≫ a = a)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {K' K'' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K')
    (hK'' : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K'')
    {ε : K' ⟶ K} {η : K ⟶ K''} {δ : K'' ⟶ K'⟦(1 : ℤ)⟧} (hT : Triangle.mk ε η δ ∈ distTriang _)
    (ψ' : L((h)^*[ModuleCat.{u + 1} Λ]).obj K' ⟶ K')
    (ψ'' : L((h)^*[ModuleCat.{u + 1} Λ]).obj K'' ⟶ K'')
    (hψ' : (L((h)^*[ModuleCat.{u + 1} Λ])).map ε ≫ ψ = ψ' ≫ ε)
    (hψ'' : (L((h)^*[ModuleCat.{u + 1} Λ])).map η ≫ ψ'' = ψ ≫ η)
    (h₁ : ∀ φ : (R((graphOfLeftDerived h hh ψ).support)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a K'' ((verdierDual Λ a).obj (op K')))⟦(-1 : ℤ)⟧,
        φ = 0)
    (h₂ : ∀ φ : externalProduct (ModuleCat.{u + 1} Λ) a a K' ((verdierDual Λ a).obj (op K)) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a K'' ((verdierDual Λ a).obj (op K')))⟦(-1 : ℤ)⟧,
        φ = 0)
    (h₃ : ∀ φ : externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K'')) ⟶
      (externalProduct (ModuleCat.{u + 1} Λ) a a K'' ((verdierDual Λ a).obj (op K')))⟦(-1 : ℤ)⟧,
        φ = 0)
    (h₄ : ∀ φ : (externalProduct (ModuleCat.{u + 1} Λ) a a K'
        ((verdierDual Λ a).obj (op K'')))⟦(1 : ℤ)⟧ ⟶
      (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a), φ = 0) :
    (graphOfLeftDerived h hh ψ).traceClass hK =
      @HAdd.hAdd (BorelMooreSection Λ (graphOfLeftDerived h hh ψ).fixedSchemeHom) _ _ instHAdd
        ((graphOfLeftDerived h hh ψ').traceClass hK')
        ((graphOfLeftDerived h hh ψ'').traceClass hK'') := by
  refine ((graphOfLeftDerived h hh ψ).traceClass_eq_add_of_distTriang hK hK' hK'' hT
    (((leftDerivedUpperStarIsoMapDerivedCategory _ h).inv.app K' ≫ ψ') ≫
      (rightDerivedUpperShriekIdIso Λ X).inv.app K')
    (((leftDerivedUpperStarIsoMapDerivedCategory _ h).inv.app K'' ≫ ψ'') ≫
      (rightDerivedUpperShriekIdIso Λ X).inv.app K'') ?_ ?_ h₁ h₂ h₃ h₄).trans
    (congrArg₂ (· + ·) (traceClass_withCoeff_graphOfLeftDerived h hh ψ hK' ψ')
      (traceClass_withCoeff_graphOfLeftDerived h hh ψ hK'' ψ''))
  · refine (congrArg (_ ≫ ·) (coeff_graphOfLeftDerived_eq h hh ψ)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (withCoeff_graphOfLeftDerived_coeff h hh ψ ψ')).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hψ').trans
      ((Category.assoc _ _ _).trans ((congrArg (ψ' ≫ ·)
        ((rightDerivedUpperShriekIdIso Λ X).inv.naturality ε)).trans (Category.assoc _ _ _).symm)))
  · refine (congrArg (_ ≫ ·) (withCoeff_graphOfLeftDerived_coeff h hh ψ ψ'')).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (coeff_graphOfLeftDerived_eq h hh ψ)).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hψ'').trans
      ((Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·)
        ((rightDerivedUpperShriekIdIso Λ X).inv.naturality η)).trans (Category.assoc _ _ _).symm)))

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
