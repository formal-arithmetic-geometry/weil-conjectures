/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleCoordinates
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Finite.FiniteBoundaryExactTransport

/-!
# A generic derived-image lemma and the finite first Chern class

This file proves a generic lemma reading the image of an arrow `x : P ⟶ Q⟦n⟧` under the derived
functor of a composite `F ⋙ G` of exact functors through identifications with single complexes,
and identifies the two finite models of the first Chern class for a ring of characteristic `N`.

## Main results

* `SpTowerClasses.mapIso_inv_comp_map_comp_commShiftIso_comp_mapIso_hom`: the derived image of
  `x` under `F ⋙ G`, read in single-complex coordinates, is `x` transported along `F` then `G`.
* `Etale.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_of_charP`:
  the two finite models of the first Chern class agree, for a ring of characteristic `N`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasDerivedCategory.{w₃} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The image of an arrow `x : P ⟶ Q⟦n⟧` under the derived functor of a composite `F ⋙ G` of exact
functors, read through identifications `P ≅ X[0]`, `Q ≅ Y[0]`, `G(F(X)) ≅ X'` and
`G(F(Y)) ≅ Y'`, is the arrow `X[0] ⟶ Y[0]⟦n⟧` read from `x` transported along `F` and then
along `G`. -/
theorem mapIso_inv_comp_map_comp_commShiftIso_comp_mapIso_hom {X Y : C} {X' Y' : E}
    {P Q : DerivedCategory C} (p : (DerivedCategory.singleFunctor C 0).obj X ≅ P)
    (q : Q ≅ (DerivedCategory.singleFunctor C 0).obj Y)
    (u : G.obj (F.obj X) ≅ X') (v : G.obj (F.obj Y) ≅ Y') (n : ℤ) (x : P ⟶ Q⟦n⟧) :
    ((F ⋙ G).mapDerivedCategory.mapIso p.symm ≪≫
        ((F ⋙ G).mapDerivedCategorySingleFunctor 0).app X ≪≫
        (DerivedCategory.singleFunctor E 0).mapIso u).inv ≫
      (F ⋙ G).mapDerivedCategory.map x ≫
      ((F ⋙ G).mapDerivedCategory.commShiftIso n).hom.app Q ≫
      ((F ⋙ G).mapDerivedCategory.mapIso q ≪≫
        ((F ⋙ G).mapDerivedCategorySingleFunctor 0).app Y ≪≫
        (DerivedCategory.singleFunctor E 0).mapIso v).hom⟦n⟧' =
    (DerivedCategory.singleFunctor E 0).map u.inv ≫
      mapSingleArrow G n (mapSingleArrow F n (p.hom ≫ x ≫ q.hom⟦n⟧')) ≫
      ((DerivedCategory.singleFunctor E 0).map v.hom)⟦n⟧' := by
  rw [mapSingleArrow_composite]
  unfold mapSingleArrow
  simp [Functor.commShiftIso_hom_naturality_assoc]

end AlgebraicGeometry.ProEtale.SpTowerClasses

namespace AlgebraicGeometry.Etale

/-- **The two finite models of the first Chern class agree**, for a ring `Λ` of characteristic
`N`: read from `Λ[0]` and into `(μ_N ⊗ Λ)[2]`, the first Chern class
`AlgebraicGeometry.Etale.chernClass` is the canonical derived Chern arrow
`AlgebraicGeometry.Etale.ordinaryFiniteFirstChern`. -/
theorem singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_of_charP
    (Λ : Type (u + 1)) [CommRing Λ] (T : Scheme.{u}) [CompactSpace T]
    [QuasiSeparatedSpace T] [HasInvertibleExponent Λ T] [NeZero (ringChar Λ)]
    (N : ℕ) [CharP Λ N] (hT : IsUnit (N : Γ(T, ⊤))) (L : T.Pic) :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).hom ≫ chernClass Λ T L ≫
      (tateObjectOneIsoFiniteEtaleTateLine Λ N).hom⟦(2 : ℤ)⟧' =
    ordinaryFiniteFirstChern Λ N (CharP.cast_eq_zero Λ N) T hT L := by
  obtain rfl := ringChar.eq Λ N
  exact singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso Λ T L

end AlgebraicGeometry.Etale

