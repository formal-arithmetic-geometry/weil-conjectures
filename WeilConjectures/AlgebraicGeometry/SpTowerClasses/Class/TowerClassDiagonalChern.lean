/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonal
import WeilConjectures.AlgebraicGeometry.CartierPoleBoundaryPicard
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.FiniteExactArrow.FiniteExactArrowCalculus

/-!
# The Chern normalization of the diagonal class

Let `Δ : P ⟶ P ×_S P` be the diagonal of the projective line, a Cartier divisor. On constant
towers of abelian sheaves on `P ×_S P`, the supported integral unit `ℤ ⟶ Δ_* ℤ` followed by the
Cartier boundary `Δ_* ℤ ⟶ 𝔾ₘ[1]` is the class of the line bundle `O(Δ)`. Consequently, for the
diagonal arrow `Δ_* O_E ⟶ O_E(1)[2]` defined by the Cartier boundary, the coefficient unit
`O_E ⟶ Δ_* O_E` followed by the diagonal arrow is the first Chern class of `O(Δ)` as soon as the
supported source is identified with `Δ_* O_E` compatibly with the units.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.supportedIntegralUnit_comp_diagonalBoundary`: the
  supported unit followed by the Cartier boundary of the diagonal is the class of `O(Δ)`.
* `AlgebraicGeometry.ProEtale.SpTowerClasses.unitArrow_comp_diagonalArrow`: the unit followed by
  the diagonal arrow is the first Chern class of `O(Δ)`, given the source normalization.
* `AlgebraicGeometry.ProEtale.SpTowerClasses.Diagonal.ofSourceIso`: a diagonal construction from
  a unit-compatible identification of the supported source with `Δ_* O_E`.

## Implementation details

The tower statement is the image under the exact constant-tower functor and the comparison from
the étale to the pro-étale site of the étale identity
`AlgebraicGeometry.Etale.supportedIntegralUnit_comp_cartierPoleBoundary`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

/-- On the pro-étale site of `P ×_S P`, the supported integral unit followed by the Cartier
boundary of the diagonal is the class of `O(Δ)`. -/
theorem supportedIntegralUnit_comp_diagonalIntegralBoundary (S : Scheme.{u}) :
    (Ext.mk₀ (supportedIntegralUnit S)).comp (-diagonalIntegralBoundary S) (zero_add 1) =
      (Ext.mk₀ (integerComparison (diagonalSurface S)).inv).comp
        ((Scheme.Pic.toCohomologicalPicardGroup (diagonalSurface S)
          (diagonalPic S)).mapExactFunctor
            (comparisonUpperStar AddCommGrpCat.{u + 1} (diagonalSurface S))) (zero_add 1) := by
  have h : (Ext.mk₀ (Etale.supportedIntegralUnit (diagonalImmersion S))).comp
      (Etale.cartierPoleBoundary (diagonalImmersion S) (diagonalImmersion_cartier S))
        (zero_add 1) =
      Scheme.Pic.toCohomologicalPicardGroup (diagonalSurface S) (diagonalPic S) :=
    Etale.supportedIntegralUnit_comp_cartierPoleBoundary (diagonalImmersion S)
      (diagonalImmersion_cartier S)
  rw [diagonalIntegralBoundary, neg_neg, transportBoundarySource, supportedIntegralUnit,
    ← h, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.mk₀_comp_mk₀,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero]
  congr 1
  simp only [Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

/-- `supportedIntegralUnit_comp_diagonalBoundary` before applying the constant-tower functor:
the supported unit followed by the Cartier boundary is the étale line-bundle class. -/
private theorem supportedIntegralUnit_comp_diagonalBoundary_aux (S : Scheme.{u}) :
    (DerivedCategory.singleFunctor (DiagonalAb (diagonalSurface S)) 0).map
        (supportedIntegralUnit S) ≫
      extensionArrow (-diagonalIntegralBoundary S) ≫
        ((DerivedCategory.singleFunctor (DiagonalAb (diagonalSurface S)) 0).map
          (cartierUnitsComparison (diagonalSurface S)))⟦(1 : ℤ)⟧' =
      lineBundleEtaleClass (diagonalSurface S) (diagonalPic S) := by
  rw [lineBundleEtaleClass, mapExtensionEndpoints, ← Category.assoc, ← Category.assoc]
  congr 1
  have h := congrArg Ext.hom (supportedIntegralUnit_comp_diagonalIntegralBoundary S)
  rw [Ext.comp_hom, Ext.comp_hom, Ext.mk₀_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
    ShiftedHom.mk₀_comp, ← FiniteExactArrow.mapSingleArrow_ext] at h
  exact h

/-- On constant towers on `P ×_S P`, the supported integral unit followed by the Cartier boundary
of the diagonal is the class of the line bundle `O(Δ)`. -/
theorem supportedIntegralUnit_comp_diagonalBoundary (S : Scheme.{u}) :
    (DerivedCategory.singleFunctor (Ab (diagonalSurface S)) 0).map
        ((constant (diagonalSurface S)).map (supportedIntegralUnit S)) ≫ diagonalBoundary S =
      lineBundleClass (diagonalSurface S) (diagonalPic S) :=
  (FiniteExactArrow.mapSingleArrow_precomp _ _ _ _).symm.trans
    (congrArg (mapSingleArrow (constant (diagonalSurface S)) (1 : ℤ))
      (supportedIntegralUnit_comp_diagonalBoundary_aux S))

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- If the supported source is identified with `Δ_* O_E` compatibly with the units, then the
coefficient unit followed by the diagonal arrow is the first Chern class of `O(Δ)`. -/
theorem unitArrow_comp_diagonalArrow {b : SpTowerShriek.Base l E} {S : Scheme.{u}}
    (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g)
    (s : diagonalExtendedSource l E c ≅
      (SpTowerShriek.push l E b g).obj (unit (ProjectiveLine S) (Arings l E (ProjectiveLine S))))
    (hs : diagonalExtendedUnit l E c ≫ s.hom = unitArrow l E p) :
    unitArrow l E p ≫ diagonalArrow l E c s = firstChern l E c (diagonalPic S) := by
  rw [← hs]
  simp only [diagonalArrow, diagonalExtendedUnit, firstChern, firstChernR, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← supportedIntegralUnit_comp_diagonalBoundary]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- A diagonal construction from an identification of the supported source with `Δ_* O_E`
compatible with the units; its Chern normalization is `unitArrow_comp_diagonalArrow`. -/
def Diagonal.ofSourceIso {b : SpTowerShriek.Base l E} {S : Scheme.{u}}
    (c : Chern l E (diagonalSurface S))
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S))
    (p : CoefficientPullback l E b (diagonalImmersion S) g)
    (s : diagonalExtendedSource l E c ≅
      (SpTowerShriek.push l E b g).obj (unit (ProjectiveLine S) (Arings l E (ProjectiveLine S))))
    (hs : diagonalExtendedUnit l E c ≫ s.hom = unitArrow l E p) : Diagonal l E b S c where
  geometry := g
  coefficientPullback := p
  sourceIso := s
  source_normalization := hs
  chern_normalization := unitArrow_comp_diagonalArrow l E c p s hs

end AlgebraicGeometry.ProEtale.SpTowerClasses

attribute [instance high] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
