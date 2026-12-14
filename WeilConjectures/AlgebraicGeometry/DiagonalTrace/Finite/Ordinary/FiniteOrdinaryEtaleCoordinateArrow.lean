/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleCoordinates

/-!
# Étale arrows in coefficient coordinates

Let `Λ = O_E/ℓ^{n+1}`, let `C` be the comparison from étale to pro-étale constant coefficients
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparison`) and let `cc` be
coefficient coordinates on a scheme `T`. This file reads the image under `C` of an étale arrow
`x : 𝟙 ⟶ Λ(1)[2]`, in the coordinates `levelUnitCoordinateIso` and `levelTateCoordinateIso`, as
the coordinate arrow `finiteOrdinaryCoordinateArrow` of `x` read from `Λ[0]` and into
`(μ_{ℓ^{n+1}} ⊗ Λ)[2]`. It also identifies the first Chern class, read in this way, with the
canonical derived Chern arrow.

## Main results

* `AlgebraicGeometry.ProEtale.SpTowerClasses.mapSingleArrow_comp`: transporting a
  single-to-shifted-single arrow along a composite of exact functors is transporting it along
  each functor in turn.
* `Etale.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_of_charP`:
  the two finite models of the first Chern class agree, for a ring of characteristic `N`.
* `DiagonalTrace.levelUnitCoordinateIso_inv_comp_map_comp_levelTateCoordinateIso`:
  the coordinates of `C(x)` are `finiteOrdinaryCoordinateArrow` of `x`.
* `DiagonalTrace.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_levelRing`:
  the first Chern class with coefficients `Λ`, read from `Λ[0]` and into `(μ_{ℓ^{n+1}} ⊗ Λ)[2]`, is
  the canonical derived Chern arrow.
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

/-- Transporting a single-to-shifted-single arrow along a composite `F ⋙ G` of exact functors is
transporting it along `F` and then along `G`. -/
theorem mapSingleArrow_comp {X Y : C} (n : ℤ)
    (f : (DerivedCategory.singleFunctor C 0).obj X ⟶
      ((DerivedCategory.singleFunctor C 0).obj Y)⟦n⟧) :
    mapSingleArrow (F ⋙ G) n f = mapSingleArrow G n (mapSingleArrow F n f) := by
  unfold mapSingleArrow
  rw [← NatIso.naturality_1 (Functor.mapDerivedCategoryCompIso F G) f]
  simp only [Category.assoc,
    Functor.mapDerivedCategorySingleFunctor_inv_app_comp_mapDerivedCategoryCompIso_inv_app_assoc,
    ← NatTrans.shift_app_comm_assoc, Functor.commShiftIso_comp_hom_app, Functor.comp_map,
    Functor.map_comp]
  rw [← Functor.map_comp (shiftFunctor _ n),
    Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app,
    Functor.map_comp, Functor.commShiftIso_hom_naturality_assoc]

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
  rw [← mapSingleArrow_comp]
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

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

variable (n : ℕ) (T : Scheme.{u}) {hT : IsUnit ((l ^ (n + 1) : ℕ) : Γ(T, ⊤))}

/-- The first Chern class with coefficients `Λ = O_E/ℓ^{n+1}`, read from `Λ[0]` and into
`(μ_{ℓ^{n+1}} ⊗ Λ)[2]`, is the canonical derived Chern arrow
`AlgebraicGeometry.Etale.ordinaryFiniteFirstChern`. -/
theorem singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_levelRing
    [NeZero (ringChar 𝚲)] [HasInvertibleExponent 𝚲 T] [CompactSpace T]
    [QuasiSeparatedSpace T] (L : T.Pic) :
    (Etale.singleFunctorObjUnitIso (ModuleCat.{u + 1} 𝚲) T).hom ≫ Etale.chernClass 𝚲 T L ≫
        (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))).hom⟦(2 : ℤ)⟧' =
      Etale.ordinaryFiniteFirstChern (SpTowerClasses.FiniteRing l E n) (l ^ (n + 1))
        (ULift.ext (SpTowerClasses.coefficient_annihilates l E n)) T hT L :=
  Etale.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_of_charP _ T _ hT L

variable [Finite (SpTowerShriek.R l E n)] (cc : SpTowerP1.CoefficientCoordinates l E n T hT)
  [NeZero (ringChar 𝚲)] [HasInvertibleExponent 𝚲 T]

/-- In the coefficient coordinates `levelUnitCoordinateIso` and `levelTateCoordinateIso`, the
comparison `C(x)` of an étale arrow `x : 𝟙 ⟶ Λ(1)[2]` is the coordinate arrow
`finiteOrdinaryCoordinateArrow` of `x` read from `Λ[0]` and into `(μ_{ℓ^{n+1}} ⊗ Λ)[2]`. -/
theorem levelUnitCoordinateIso_inv_comp_map_comp_levelTateCoordinateIso
    (x : 𝟙_ (FiniteCoefficientEtaleDerivedCategory T 𝚲) ⟶
      (Etale.tateObject 𝚲 T 1)⟦(2 : ℤ)⟧) :
    (levelUnitCoordinateIso l E n T cc).inv ≫
        (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).map x ≫
        (((finiteCoefficientIntrinsicComparison T
          (SpTowerShriek.R l E n)).mapDerivedCategory).commShiftIso (2 : ℤ)).hom.app _ ≫
        (levelTateCoordinateIso l E n T cc).hom⟦(2 : ℤ)⟧' =
      finiteOrdinaryCoordinateArrow l E n T cc
        ((Etale.singleFunctorObjUnitIso (ModuleCat.{u + 1} 𝚲) T).hom ≫ x ≫
          (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))).hom⟦(2 : ℤ)⟧') :=
  SpTowerClasses.mapIso_inv_comp_map_comp_commShiftIso_comp_mapIso_hom
    (comparisonUpperStar (ModuleCat.{u + 1} 𝚲) T)
    (finiteCoefficientIntrinsicRealization T (SpTowerShriek.R l E n))
    (Etale.singleFunctorObjUnitIso (ModuleCat.{u + 1} 𝚲) T)
    (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))) cc.unit cc.line 2 x

end AlgebraicGeometry.ProEtale.DiagonalTrace
