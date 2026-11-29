/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.CohomologicalSmoothness
public import WeilConjectures.PoincareDuality.ProjectionFormula
public import WeilConjectures.SmoothPurity.IntegralDualizingComplexIso

/-!
# The integral tensor map `Rf^! 𝒪_E ⊗ᴸ Lf^* K ⟶ Rf^! K`

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` and `f : X ⟶ Y` a morphism of separated
`k`-schemes of finite type. This file defines the tensor map
`θ_{f,K} : Rf^! 𝒪_{E,Y} ⊗ᴸ Lf^* K ⟶ Rf^! K` on bounded constructible `𝒪_E`-complexes
(`ProEtale.CondensedRing.PadicIntegersRingObj.upperShriekUnitTensorMap`), natural in `K`
(`ProEtale.CondensedRing.PadicIntegersRingObj.upperShriekUnitTensorNatTrans`), and proves that
it is an isomorphism when `f` is smooth of pure relative dimension `d`
(`ProEtale.CondensedRing.PadicIntegersRingObj.isIso_upperShriekUnitTensorMap`).

## Main statements

- `PadicIntegersRingObj.nonempty_arrowIso_etaleReduction_upperShriekUnitTensorMap`:
  modulo `ℓⁿ`, read on the étale site, `θ_{f,K}` is the étale tensor map
  `Etale.dualizingComplexTensorMap` of the reduction of `K`, up to isomorphism of arrows.
- `PadicIntegersRingObj.isIso_upperShriekUnitTensorMap`: for `f` smooth of pure
  relative dimension `d`, `θ_{f,K}` is an isomorphism.

## Implementation details

`θ_{f,K}` is the adjunct under `Rf_! ⊣ Rf^!` of
`Rf_!(Rf^! 𝒪_E ⊗ᴸ Lf^* K) ≅ Rf_! Rf^! 𝒪_E ⊗ᴸ K ⟶ 𝒪_E ⊗ᴸ K ≅ K`, the inverse of the projection
formula followed by the counit and the left unitor, exactly as the étale tensor map.

For smooth `f`, the étale tensor map is an isomorphism by finite smooth purity
(`Etale.isIso_dualizingComplexTensorMap_of_smoothOfRelativeDimension`), so the reduction of
`θ_{f,K}` modulo `ℓ` is an isomorphism, and `θ_{f,K}` is one by derived Nakayama
(`isIso_of_isIso_etaleReduction_map`). The compatibility of `θ` with the reduction is left as
`sorry`: it needs the reduction functors to be compatible with the projection formula and with
the counits of `Rf_! ⊣ Rf^!`, which is not formalised.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] (f : X ⟶ Y)

/-- The **tensor map** `θ_{f,K} : Rf^! 𝒪_{E,Y} ⊗ᴸ Lf^* K ⟶ Rf^! K` on bounded constructible
`𝒪_E`-complexes: the adjunct under `Rf_! ⊣ Rf^!` of the inverse of the projection formula
followed by the counit and the left unitor. -/
noncomputable def upperShriekUnitTensorMap (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _) ⊗
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj K ⟶
      (boundedConstructibleUpperShriek ℓ E f).obj K :=
  (boundedConstructibleUpperShriekAdjunction ℓ E f).homEquiv _ _
    (inv (boundedConstructibleExceptionalProjectionMorphism ℓ E f _ K) ≫
      ((boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app (𝟙_ _) ▷ K) ≫ (λ_ K).hom)

/-- The tensor map is natural in `K`. -/
@[reassoc]
lemma upperShriekUnitTensorMap_naturality
    {K K' : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (φ : K ⟶ K') :
    (boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _) ◁
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).map φ ≫
      upperShriekUnitTensorMap ℓ E f K' =
      upperShriekUnitTensorMap ℓ E f K ≫ (boundedConstructibleUpperShriek ℓ E f).map φ := by
  let adj := boundedConstructibleUpperShriekAdjunction ℓ E f
  let ω := (boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _)
  have hPF := boundedConstructibleExceptionalProjectionMorphism_natural_right ℓ E f ω φ
  have hPF' : (boundedConstructibleLowerShriek ℓ E f).map
      (ω ◁ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).map φ) ≫
        inv (boundedConstructibleExceptionalProjectionMorphism ℓ E f ω K') =
      inv (boundedConstructibleExceptionalProjectionMorphism ℓ E f ω K) ≫
        ((boundedConstructibleLowerShriek ℓ E f).obj ω ◁ φ) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hPF, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [upperShriekUnitTensorMap, upperShriekUnitTensorMap, ← adj.homEquiv_naturality_left,
    ← adj.homEquiv_naturality_right, reassoc_of% hPF']
  simp only [Category.assoc, whisker_exchange_assoc]
  exact congrArg _ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (leftUnitor_naturality φ)))

/-- The tensor map `θ_f : Rf^! 𝒪_{E,Y} ⊗ᴸ Lf^*(-) ⟶ Rf^!(-)`, as a natural transformation. -/
@[simps]
noncomputable def upperShriekUnitTensorNatTrans :
    boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ⋙
        tensorLeft ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _)) ⟶
      boundedConstructibleUpperShriek ℓ E f where
  app K := upperShriekUnitTensorMap ℓ E f K
  naturality _ _ φ := upperShriekUnitTensorMap_naturality ℓ E f φ

/-- **The tensor map is compatible with the reduction modulo `ℓⁿ`**: read on the étale site, the
reduction of `θ_{f,K}` is isomorphic, as an arrow, to the étale tensor map
`Rf^! Λ_Y ⊗ᴸ Lf^* K_Λ ⟶ Rf^! K_Λ` of the reduction `K_Λ` of `K`, for `Λ = 𝒪_E ⧸ ℓⁿ`. -/
theorem nonempty_arrowIso_etaleReduction_upperShriekUnitTensorMap [HasCompactification f.left]
    (n : ℕ) (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    Nonempty (Arrow.mk ((etaleReduction ℓ E n X).map (upperShriekUnitTensorMap ℓ E f K)) ≅
      Arrow.mk (Etale.dualizingComplexTensorMap (integersModPowCoeff.{u} ℓ E n) f.left
        ((etaleReduction ℓ E n Y).obj K))) := by
  sorry

/-- **Smooth purity for the integral tensor map**: for `f` smooth of pure relative dimension `d`,
`θ_{f,K} : Rf^! 𝒪_{E,Y} ⊗ᴸ Lf^* K ⟶ Rf^! K` is an isomorphism. -/
theorem isIso_upperShriekUnitTensorMap [NeZero (ℓ : k)] (d : ℕ)
    [SmoothOfRelativeDimension d f.left] (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    IsIso (upperShriekUnitTensorMap ℓ E f K) := by
  have := HasCompactification.of_over f
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E 1) X.left :=
    HasInvertibleExponent.of_hom X.hom
  obtain ⟨e⟩ := nonempty_arrowIso_etaleReduction_upperShriekUnitTensorMap ℓ E f 1 K
  have := Etale.isIso_dualizingComplexTensorMap_of_smoothOfRelativeDimension
    (integersModPowCoeff.{u} ℓ E 1) (d := d) f.left ((etaleReduction ℓ E 1 Y).obj K)
  have : IsIso ((etaleReduction ℓ E 1 X).map (upperShriekUnitTensorMap ℓ E f K)) :=
    (Arrow.isIso_iff_isIso_of_isIso e.hom).2 this
  exact isIso_of_isIso_etaleReduction_map ℓ E one_ne_zero _ this

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
