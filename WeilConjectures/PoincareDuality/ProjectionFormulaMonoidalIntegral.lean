/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.FullSubcategoryUnitor
public import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Subcategory
public import WeilConjectures.PoincareDuality.ProjectionFormulaMonoidalOfCompactification

/-!

# The integral exceptional projection morphism is a module structure

The exceptional projection morphism `PF^!_{f,K,B} : Rf_! K ⊗ᴸ B ⟶ Rf_! (K ⊗ᴸ Lf^* B)` on bounded
constructible `𝒪_E`-complexes
(`ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleExceptionalProjection`) is
compatible with the unit and the tensor structure of `Lf^*` in its second variable, in exactly
the form of the hypotheses `hunit` and `hassoc` of
`CategoryTheory.Adjunction.isIso_exceptionalTensorMap`.
This is the `𝒪_E`-analogue of `WeilConjectures.PoincareDuality.ProjectionFormulaMonoidal`.

These are the images under the faithful inclusion of the statements on the unbounded derived
categories (`WeilConjectures.PoincareDuality.ProjectionFormulaMonoidalOfCompactification`), proved
for an arbitrary compactification and specialised to `compactificationOverField f`.

## Main statements

- `ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleExceptionalProjection_unit`,
  `ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleExceptionalProjection_tensor`.

## Implementation notes

As in `WeilConjectures.PoincareDuality.ProjectionFormulaMonoidal`, the underlying morphisms are
rewritten into the ambient derived categories with `rfl`-lemmas, used with `rw` rather than
`dsimp` so that the kernel does not unfold the derived functors.

-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

set_option hygiene false in
/-- The condensed ring `𝒪̲_E`. -/
local notation "𝐎" => Profinite.padicIntegersRingObj.{u} ℓ E

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (f : X ⟶ Y)

/-- `Rf_!^c` on bounded constructible `𝒪_E`-complexes is `Rf_!(c)` on underlying morphisms. -/
lemma boundedConstructibleLowerShriekOfCompactification_map_hom (c : Compactification f.left)
    {K K' : Dᵇc(X.left)⟦𝐎⟧} (φ : K ⟶ K') :
    ((boundedConstructibleLowerShriekOfCompactification ℓ E c).map φ).hom =
      (Rf_!(c)⟦𝐎⟧).map φ.hom :=
  rfl

/-- The unit of the derived pullback on bounded constructible `𝒪_E`-complexes is that of `Lf^*`
on underlying objects. -/
lemma boundedConstructibleUpperStar_ε_hom :
    (ε (boundedConstructibleUpperStar 𝐎 ℓ f)).hom = ε L((f.left)^*⟦𝐎⟧) :=
  rfl

/-- The multiplication of the derived pullback on bounded constructible `𝒪_E`-complexes is that
of `Lf^*` on underlying objects. -/
lemma boundedConstructibleUpperStar_μ_hom (B C : Dᵇc(Y.left)⟦𝐎⟧) :
    (μ (boundedConstructibleUpperStar 𝐎 ℓ f) B C).hom = μ L((f.left)^*⟦𝐎⟧) B.obj C.obj :=
  rfl

/-- The exceptional projection morphism of a compactification `c`, restricted to bounded
constructible `𝒪_E`-complexes, is unital. -/
lemma boundedConstructibleExceptionalProjectionMorphismOfCompactification_unit
    (c : Compactification f.left) (K : Dᵇc(X.left)⟦𝐎⟧) :
    ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ 𝟙_ _)
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
          (K ⊗ (boundedConstructibleUpperStar 𝐎 ℓ f).obj (𝟙_ _)))
        (exceptionalProjectionMorphismOfCompactification 𝐎 c K.obj (𝟙_ _)) =
      (ρ_ _).hom ≫ (boundedConstructibleLowerShriekOfCompactification ℓ E c).map
        ((ρ_ K).inv ≫ K ◁ ε (boundedConstructibleUpperStar 𝐎 ℓ f)) := by
  refine ObjectProperty.hom_ext (P := boundedConstructible _) ?_
  dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    ObjectProperty.rightUnitor_hom_hom]
  rw [boundedConstructibleLowerShriekOfCompactification_map_hom ℓ E f c]
  dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.whiskerLeft_hom,
    ObjectProperty.rightUnitor_inv_hom]
  rw [boundedConstructibleUpperStar_ε_hom]
  exact exceptionalProjectionMorphismOfCompactification_unit 𝐎 c K.obj

/-- The exceptional projection morphism of a compactification `c`, restricted to bounded
constructible `𝒪_E`-complexes, is associative. -/
lemma boundedConstructibleExceptionalProjectionMorphismOfCompactification_tensor
    (c : Compactification f.left) (K : Dᵇc(X.left)⟦𝐎⟧) (B C : Dᵇc(Y.left)⟦𝐎⟧) :
    ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ (B ⊗ C))
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
          (K ⊗ (boundedConstructibleUpperStar 𝐎 ℓ f).obj (B ⊗ C)))
        (exceptionalProjectionMorphismOfCompactification 𝐎 c K.obj (B ⊗ C).obj) =
      (α_ _ _ _).inv ≫
        ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            (K ⊗ (boundedConstructibleUpperStar 𝐎 ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification 𝐎 c K.obj B.obj) ▷ C ≫
        ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            (K ⊗ (boundedConstructibleUpperStar 𝐎 ℓ f).obj B) ⊗ C)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            ((K ⊗ (boundedConstructibleUpperStar 𝐎 ℓ f).obj B) ⊗
              (boundedConstructibleUpperStar 𝐎 ℓ f).obj C))
          (exceptionalProjectionMorphismOfCompactification 𝐎 c
            (K ⊗ (boundedConstructibleUpperStar 𝐎 ℓ f).obj B).obj C.obj) ≫
        (boundedConstructibleLowerShriekOfCompactification ℓ E c).map
          ((α_ _ _ _).hom ≫ K ◁ μ (boundedConstructibleUpperStar 𝐎 ℓ f) B C) := by
  refine ObjectProperty.hom_ext (P := boundedConstructible _) ?_
  dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    ObjectProperty.whiskerRight_hom, ObjectProperty.associator_inv_hom]
  rw [boundedConstructibleLowerShriekOfCompactification_map_hom ℓ E f c]
  dsimp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.whiskerLeft_hom,
    ObjectProperty.associator_hom_hom]
  rw [boundedConstructibleUpperStar_μ_hom]
  exact exceptionalProjectionMorphismOfCompactification_tensor 𝐎 c K.obj B.obj C.obj

/-- **Unitality of the exceptional projection morphism** on bounded constructible
`𝒪_E`-complexes, in the form of the hypothesis `hunit` of
`CategoryTheory.Adjunction.isIso_exceptionalTensorMap`. -/
lemma boundedConstructibleExceptionalProjection_unit (A : Dᵇc(X.left)⟦𝐎⟧) :
    ((boundedConstructibleExceptionalProjection ℓ E f).app A).app (𝟙_ _) =
      (ρ_ ((boundedConstructibleLowerShriek ℓ E f).obj A)).hom ≫
        (boundedConstructibleLowerShriek ℓ E f).map
          ((ρ_ A).inv ≫ A ◁ ε (boundedConstructibleUpperStar 𝐎 ℓ f)) :=
  boundedConstructibleExceptionalProjectionMorphismOfCompactification_unit ℓ E f
    (compactificationOverField f) A

/-- **Associativity of the exceptional projection morphism** on bounded constructible
`𝒪_E`-complexes, in the form of the hypothesis `hassoc` of
`CategoryTheory.Adjunction.isIso_exceptionalTensorMap`. -/
lemma boundedConstructibleExceptionalProjection_tensor (A : Dᵇc(X.left)⟦𝐎⟧)
    (B C : Dᵇc(Y.left)⟦𝐎⟧) :
    ((boundedConstructibleExceptionalProjection ℓ E f).app A).app (B ⊗ C) =
      (α_ _ _ _).inv ≫ (((boundedConstructibleExceptionalProjection ℓ E f).app A).app B ▷ C) ≫
        ((boundedConstructibleExceptionalProjection ℓ E f).app
          (A ⊗ (boundedConstructibleUpperStar 𝐎 ℓ f).obj B)).app C ≫
        (boundedConstructibleLowerShriek ℓ E f).map
          ((α_ _ _ _).hom ≫ A ◁ μ (boundedConstructibleUpperStar 𝐎 ℓ f) B C) :=
  boundedConstructibleExceptionalProjectionMorphismOfCompactification_tensor ℓ E f
    (compactificationOverField f) A B C

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
