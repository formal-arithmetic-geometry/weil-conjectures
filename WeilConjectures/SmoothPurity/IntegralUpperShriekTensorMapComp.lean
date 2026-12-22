/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ConjugateRightAdjointUniq
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionUnitTensorMap
public import WeilConjectures.PoincareDuality.ProjectionFormulaCompositionIntegral
public import WeilConjectures.PoincareDuality.ProjectionFormulaMonoidalIntegral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.ShriekCompositionExtendScalars
public import WeilConjectures.SmoothPurity.IntegralUpperShriekTensorMap

/-!
# Composition of the integral tensor maps `Rf^! 𝒪_E ⊗ Lf^* K ⟶ Rf^! K`

For a morphism `f : X ⟶ Y` of separated `k`-schemes of finite type, the *tensor map*
`θ_f(K) : Rf^! 𝒪_E ⊗ Lf^* K ⟶ Rf^! K` of bounded constructible `𝒪_E`-complexes
(`ProEtale.CondensedRing.PadicIntegersRingObj.upperShriekTensorMap`) is the transpose under
`Rf_! ⊣ Rf^!` of the inverse projection formula followed by the counit; the purity map
`PadicIntegersRingObj.upperShriekUnitTensorMap` is `θ_f` precomposed with the symmetry
(`PadicIntegersRingObj.upperShriekUnitTensorMap_eq`).

For `f : X ⟶ Y` and `g : Y ⟶ Z`, the tensor maps are compatible with the composition isomorphism
`R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` (`boundedConstructibleUpperShriekComp_padicIntegers`):
`PadicIntegersRingObj.upperShriekTensorMap_comp`. This follows from the compatibility of the
exceptional projection morphism with composition
(`PadicIntegersRingObj.exceptionalProjection_comp`) and with the tensor structure of `Lf^*`
(`PadicIntegersRingObj.boundedConstructibleExceptionalProjection_tensor`), by the abstract
`CategoryTheory.Adjunction.unitTensorMap_comp`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The condensed ring `𝒪̲_E`. -/
local macro "𝐎" : term =>
  `(Profinite.padicIntegersRingObj $(Lean.mkIdent `ℓ) $(Lean.mkIdent `E).val)

variable {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom]

/-- The *tensor map* `θ_f(K) : Rf^! 𝒪_E ⊗ Lf^* K ⟶ Rf^! K` of bounded constructible
`𝒪_E`-complexes: the transpose under `Rf_! ⊣ Rf^!` of the inverse of the projection formula
followed by the counit, composed with the left unitor. -/
noncomputable def upperShriekTensorMap (f : X ⟶ Y) (K : Dᵇc(Y.left)⟦𝐎⟧) :
    (boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _) ⊗
        (boundedConstructibleUpperStar 𝐎 ℓ f).obj K ⟶
      (boundedConstructibleUpperShriek ℓ E.val f).obj K :=
  (boundedConstructibleUpperShriekAdjunction ℓ E.val f).projectionTensorMap
      (boundedConstructibleExceptionalProjectionMorphism ℓ E.val f) (𝟙_ _) K ≫
    (boundedConstructibleUpperShriek ℓ E.val f).map (λ_ K).hom

attribute [local instance] boundedConstructibleBraiding in
/-- The purity map `Lf^* K ⊗ Rf^! 𝒪_E ⟶ Rf^! K` is the tensor map precomposed with the
symmetry. -/
lemma upperShriekUnitTensorMap_eq (f : X ⟶ Y) (K : Dᵇc(Y.left)⟦𝐎⟧) :
    upperShriekUnitTensorMap ℓ E.val f K = (β_ _ _).hom ≫ upperShriekTensorMap ℓ E f K := by
  rw [upperShriekTensorMap, Adjunction.projectionTensorMap, ← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_left, upperShriekUnitTensorMap]
  simp only [Category.assoc, boundedConstructibleExceptionalProjection_app_app]

/-- The tensor map is natural in `K`. -/
@[reassoc]
lemma whiskerLeft_map_comp_upperShriekTensorMap (f : X ⟶ Y) {K K' : Dᵇc(Y.left)⟦𝐎⟧}
    (φ : K ⟶ K') :
    (boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _) ◁
        (boundedConstructibleUpperStar 𝐎 ℓ f).map φ ≫ upperShriekTensorMap ℓ E f K' =
      upperShriekTensorMap ℓ E f K ≫ (boundedConstructibleUpperShriek ℓ E.val f).map φ :=
  Adjunction.whiskerLeft_map_comp_projectionTensorMap_unit _ _
    (fun _ _ _ h ↦ boundedConstructibleExceptionalProjectionMorphism_natural_right ℓ E.val f _ h) φ

/-- The composition isomorphism `R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` is the isomorphism of right adjoints
induced by `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!`. -/
lemma boundedConstructibleUpperShriekComp_padicIntegers_eq_rightAdjointUniq (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g =
      Adjunction.rightAdjointUniq
        ((boundedConstructibleUpperShriekAdjunction ℓ E.val (f ≫ g)).ofNatIsoLeft
          (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g))
        ((boundedConstructibleUpperShriekAdjunction ℓ E.val f).comp
          (boundedConstructibleUpperShriekAdjunction ℓ E.val g)) := by
  have h := Adjunction.conjugateIsoEquiv_comp_hom_eq_rightAdjointUniq_inv
    (boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (boundedConstructibleUpperShriekAdjunction ℓ E.val g)
    (boundedConstructibleUpperShriekAdjunction ℓ E.val (f ≫ g))
    (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g)
  ext1
  rw [← Iso.inv_eq_inv, ← h]
  rfl

/-- The composition isomorphism `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` is compatible with the exceptional
projection morphisms. -/
lemma projectionCompCompatible_boundedConstructibleLowerShriekComp_padicIntegers (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    Adjunction.ProjectionCompCompatible
      (boundedConstructibleExceptionalProjectionMorphism ℓ E.val f)
      (boundedConstructibleExceptionalProjectionMorphism ℓ E.val g)
      (boundedConstructibleExceptionalProjectionMorphism ℓ E.val (f ≫ g))
      (fun N ↦ (boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom.app N)
      (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g) := by
  constructor
  intro M N
  have h := exceptionalProjection_comp ℓ E f g M N
  have hn := (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g).hom.naturality
    (M ◁ (boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom.app N)
  dsimp only [Functor.comp_map] at hn
  erw [← hn]
  rw [reassoc_of% h]
  erw [Iso.inv_hom_id_app, Category.comp_id]

/-- **The tensor maps are compatible with composition**: for `f : X ⟶ Y` and `g : Y ⟶ Z`, through
the composition isomorphisms `R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` and `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` and the
tensor structure of `Lf^*`, the tensor map `θ_{f ≫ g}(K)` precomposed with
`θ_f(Rg^! 𝒪_E) : Rf^! 𝒪_E ⊗ Lf^* Rg^! 𝒪_E ⟶ Rf^! Rg^! 𝒪_E` is `θ_f(Rg^! K) ∘ Lf^* θ_g(K)`. -/
theorem upperShriekTensorMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (K : Dᵇc(Z.left)⟦𝐎⟧) :
    (upperShriekTensorMap ℓ E f ((boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
        (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _)) ▷
        (boundedConstructibleUpperStar 𝐎 ℓ (f ≫ g)).obj K ≫
      upperShriekTensorMap ℓ E (f ≫ g) K ≫
        (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app K =
    (α_ _ _ _).hom ≫ (boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _) ◁
      ((boundedConstructibleUpperStar 𝐎 ℓ f).obj
          ((boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ◁
          (boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom.app K ≫
        Functor.LaxMonoidal.μ (boundedConstructibleUpperStar 𝐎 ℓ f) _ _ ≫
        (boundedConstructibleUpperStar 𝐎 ℓ f).map (upperShriekTensorMap ℓ E g K)) ≫
      upperShriekTensorMap ℓ E f ((boundedConstructibleUpperShriek ℓ E.val g).obj K) := by
  have hc := Adjunction.projectionTensorMap_comp_rightAdjointUniq
    (boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (boundedConstructibleUpperShriekAdjunction ℓ E.val g)
    (boundedConstructibleUpperShriekAdjunction ℓ E.val (f ≫ g)) _ _ _
    (fun h N ↦ boundedConstructibleExceptionalProjectionMorphism_natural_left ℓ E.val f h N)
    (fun h N ↦ boundedConstructibleExceptionalProjectionMorphism_natural_left ℓ E.val g h N)
    _ _ (projectionCompCompatible_boundedConstructibleLowerShriekComp_padicIntegers ℓ E f g)
  rw [← boundedConstructibleUpperShriekComp_padicIntegers_eq_rightAdjointUniq] at hc
  have ha := fun N N' ↦ Adjunction.projectionTensorMap_unit_whiskerRight_projectionTensorMap
    (boundedConstructibleUpperShriekAdjunction ℓ E.val f) _
    (fun h N ↦ boundedConstructibleExceptionalProjectionMorphism_natural_left ℓ E.val f h N)
    (fun N N' ↦ (Functor.Monoidal.μIso (boundedConstructibleUpperStar 𝐎 ℓ f) N N').inv)
    (fun M N N' ↦ by
      have h := boundedConstructibleExceptionalProjection_tensor ℓ E.val f M N N'
      simp only [boundedConstructibleExceptionalProjection_app_app] at h
      rw [h, Functor.Monoidal.μIso_inv]
      simp only [Category.assoc, ← Functor.map_comp, ← whiskerLeft_comp,
        Functor.Monoidal.μ_δ, whiskerLeft_id, Category.comp_id]
      erw [Iso.hom_inv_id_assoc]) N N'
  have := Adjunction.unitTensorMap_comp _ _ _
    (upperShriekTensorMap ℓ E f) (upperShriekTensorMap ℓ E g) (upperShriekTensorMap ℓ E (f ≫ g))
    (fun _ ↦ rfl) (fun _ ↦ rfl) _ (boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom
    (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g) hc ha
    (fun φ ↦ whiskerLeft_map_comp_upperShriekTensorMap ℓ E f φ) K
  simpa only [Functor.Monoidal.μIso_inv, Functor.Monoidal.inv_δ] using this

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
