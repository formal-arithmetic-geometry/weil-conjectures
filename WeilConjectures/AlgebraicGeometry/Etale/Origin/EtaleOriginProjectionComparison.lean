/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginPushforwardComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorCompatible
public import WeilConjectures.CategoryTheory.Adjunction.ComparisonCompatibleComp
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryCompNatIso
public import WeilConjectures.SixFunctors.ProEtale.Comparison.UpperStarUnit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerStarProjComparison

/-!
# The étale to pro-étale comparison and projection maps

Let `A` be a finite commutative ring and `C = finiteCoefficientIntrinsicDerivedComparison X A`
the comparison from the étale derived category with coefficients `ULift A` to the derived
category of modules over the pro-étale constant ring sheaf, `C = D(ν^* ⋙ F)` with `F` the
realization equivalence. For `f : X ⟶ Y`, the comparison commutes with the derived pullbacks
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPullbackIso`) and the
mate of this commutation compares the derived direct images
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPushforward`).

We show that `C` carries the étale projection map `Rf_* M ⊗ᴸ L ⟶ Rf_*(M ⊗ᴸ Lf^* L)` to the right
adjoint projection map of the constant-ring adjunction `Lf^* ⊣ Rf_*`, for any tensor structures
and tensor comparison `φ` of the constant-ring derived pullback that correspond, through the
realization, to the pro-étale derived tensor products and tensor comparison. At level `n` of the
tower calculus this applies to the level tensor products and the level tensor/pullback
comparison `levelTensorPullbackIso`.

## Main statements

All names below are in the namespace `AlgebraicGeometry.ProEtale`.

* `finiteCoefficientIntrinsicDerivedComparisonPullbackIso_symm_eq`:
  up to `C ≅ Lν^* ⋙ D(F)`, the commutation of `C` with the pullbacks is the horizontal pasting of
  the commutation of `Lν^*` with the pullbacks and of the realization square
  `SpTowerProjection.realizationPullbackSquare`.
* `comparisonCompatible_finiteCoefficientIntrinsicDerivedComparisonPullbackIso`:
  hence `C` is compatible with the tensor comparisons of the pullbacks, for the tensor
  isomorphisms `finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso`.
* `map_rightDerivedLowerStarProjectionMap_finiteCoefficientIntrinsicDerivedComparison`:
  the comparison of the projection maps.
* `exists_map_rightDerivedLowerStarProjectionMap_finiteCoefficientIntrinsicDerivedComparison`:
  its existential form, to be combined with
  `SpTowerProjection.exists_comparisonCompatible_realizationPullbackSquare`
  at level `n` of the tower calculus.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The derived commutation `D(ν^*) ⋙ Lf^* ≅ Lf^* ⋙ D(ν^*)` is the derived commutation
`Lν^* ⋙ Lf^* ≅ Lf^* ⋙ Lν^*` of
`AlgebraicGeometry.ProEtale.leftDerivedComparisonUpperStarCompUpperStarIso`, up to the
identifications `Lν^* ≅ D(ν^*)`. -/
theorem leftDerivedComparisonUpperStarCompUpperStarIso_transport (C : Type*)
    [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [MonoidalClosed C]
    [Abelian.HasFunctorialFlatResolution C] :
    Functor.isoWhiskerRight (comparisonUpperStar C Y).leftDerivedFunctorIsoMapDerivedCategory.symm
        L(ProEtale.upperStar C f) ≪≫
      leftDerivedComparisonUpperStarCompUpperStarIso C f ≪≫
      Functor.isoWhiskerLeft L(Etale.upperStar C f)
        (comparisonUpperStar C X).leftDerivedFunctorIsoMapDerivedCategory =
      derivedComparisonUpperStarUpperStarIso C f := by
  ext N
  simp only [leftDerivedComparisonUpperStarCompUpperStarIso, derivedComparisonUpperStarUpperStarIso,
    comparisonUpperStarCompUpperStarIso_eq,
    Functor.leftDerivedFunctorCompNatIso, Functor.leftDerivedFunctorCompIso,
    Functor.leftDerivedFunctorNatIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Functor.isoWhiskerLeft_inv,
    NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    ProEtale.leftDerivedUpperStarIsoMapDerivedCategory,
    Etale.leftDerivedUpperStarIsoMapDerivedCategory]
  rw [NatTrans.naturality_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The realization square `D(F_Y) ⋙ D(f^*_{const}) ≅ Lf^* ⋙ D(F_X)` of the tower calculus
(`AlgebraicGeometry.ProEtale.SpTowerProjection.realizationPullbackSquare`) is the intrinsic
derived pullback square `AlgebraicGeometry.Scheme.sfIntrinsicDerivedPullbackSquare`, up to the
identifications of the constant-ring pullback with the intrinsic one and of `Lf^*` with
`D(f^*)`. -/
theorem realizationPullbackSquare_eq :
    SpTowerProjection.realizationPullbackSquare A f =
      Functor.isoWhiskerLeft (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory
          (openSquareDerivedPullbackModel A f) ≪≫
        (sfIntrinsicDerivedPullbackSquare A f).symm ≪≫
        Functor.isoWhiskerRight
          (leftDerivedUpperStarIsoMapDerivedCategory
            (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).symm
          (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory := by
  ext K
  simp only [SpTowerProjection.realizationPullbackSquare, pullbackRealizationIso,
    sfIntrinsicDerivedPullbackSquare, openSquareDerivedPullbackModel,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.mapDerivedCategoryNatIso_trans, Category.assoc,
    leftDerivedUpperStarIsoMapDerivedCategory]
  have h := NatTrans.congr_app (Functor.mapDerivedCategoryCompIso_hom_comp_mapDerivedCategoryNatIso
    (sfIntrinsicModuleEquivalence Y A).functor (openSquarePullbackModel A f)) K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
  have hs (e : (sfIntrinsicModuleEquivalence Y A).functor ⋙
      (sfIntrinsicModuleEquivalence Y A).inverse ⋙
        ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f ⋙
          (sfIntrinsicModuleEquivalence X A).functor ≅
      ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f ⋙
        (sfIntrinsicModuleEquivalence X A).functor) :
      Functor.mapDerivedCategoryNatIso e.symm = (Functor.mapDerivedCategoryNatIso e).symm :=
    Iso.ext (Functor.mapDerivedCategoryNatIso_symm e)
  erw [reassoc_of% h]
  simp [hs]

/-- The comparison `C = D(ν^* ⋙ F)` from étale to pro-étale constant coefficients is the left
derived comparison pullback `Lν^*` followed by the derived realization `D(F)`. -/
def leftDerivedComparisonUpperStarCompRealizationIso (T : Scheme.{u}) :
    L(comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ⋙
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory ≅
      finiteCoefficientIntrinsicDerivedComparison T A :=
  Functor.isoWhiskerRight
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        T).leftDerivedFunctorIsoMapDerivedCategory _ ≪≫
    Functor.mapDerivedCategoryCompIso _ _

/-- **The commutation of the comparison with pullbacks is a pasting.** Up to the identifications
`C ≅ Lν^* ⋙ D(F)`, the commutation `C ⋙ Lf^* ≅ Lf^* ⋙ C` of
`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPullbackIso` is the
horizontal pasting of the commutation `Lν^* ⋙ Lf^* ≅ Lf^* ⋙ Lν^*` of the comparison pullbacks
and of the realization square of the tower calculus. -/
theorem finiteCoefficientIntrinsicDerivedComparisonPullbackIso_symm_eq :
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A f).symm =
      Functor.isoWhiskerRight (leftDerivedComparisonUpperStarCompRealizationIso A Y).symm
          (proEtaleConstantRingDerivedPullback A f) ≪≫
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (SpTowerProjection.realizationPullbackSquare A f) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight
            (leftDerivedComparisonUpperStarCompUpperStarIso
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f) _ ≪≫
          Functor.associator _ _ _) ≪≫
        Functor.isoWhiskerLeft _ (leftDerivedComparisonUpperStarCompRealizationIso A X) := by
  have h₁ : leftDerivedComparisonUpperStarCompUpperStarIso
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f =
      Functor.isoWhiskerRight (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          Y).leftDerivedFunctorIsoMapDerivedCategory _ ≪≫
        derivedComparisonUpperStarUpperStarIso _ f ≪≫
        Functor.isoWhiskerLeft _ (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          X).leftDerivedFunctorIsoMapDerivedCategory.symm := by
    rw [← leftDerivedComparisonUpperStarCompUpperStarIso_transport]
    ext K
    simp
  rw [h₁, realizationPullbackSquare_eq]
  ext K
  simp only [finiteCoefficientIntrinsicDerivedComparisonPullbackIso,
    leftDerivedComparisonUpperStarCompRealizationIso, Functor.comp_obj, Iso.symm_hom,
    Functor.isoWhiskerLeft_trans, Functor.isoWhiskerLeft_twice, Iso.trans_assoc,
    Functor.isoWhiskerRight_trans, Functor.isoWhiskerRight_twice, Iso.symm_self_id_assoc,
    Iso.self_symm_id_assoc, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.comp_map,
    Functor.associator_inv_app, Category.id_comp, NatTrans.naturality_assoc, Iso.trans_inv,
    Iso.symm_inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Category.assoc,
    Functor.map_comp]
  have n₁ := (sfIntrinsicDerivedPullbackSquare A f).inv.naturality
    ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
      Y).leftDerivedFunctorIsoMapDerivedCategory.inv.app K)
  have n₂ := (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
    f).inv.naturality ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
      Y).leftDerivedFunctorIsoMapDerivedCategory.inv.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
  have key : (sfIntrinsicDerivedEquivalence X A).functor.map
      (D(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).map
        ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          Y).leftDerivedFunctorIsoMapDerivedCategory.inv.app K)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          f).inv.app _) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        (L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).map
          ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
            Y).leftDerivedFunctorIsoMapDerivedCategory.hom.app K)) =
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
          f).inv.app _) := by
    erw [← Functor.map_comp, ← Functor.map_comp, reassoc_of% n₂, ← Functor.map_comp,
      Iso.inv_hom_id_app]
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  erw [reassoc_of% n₁, reassoc_of% key, ← Functor.map_comp_assoc _
    ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
      X).leftDerivedFunctorIsoMapDerivedCategory.inv.app _), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

open Functor in
/-- The tensor isomorphism `C(K ⊗ᴸ M) ≅ C K ⊗ C M` of the comparison `C`, for a tensor
structure `T` on the derived category of modules over the pro-étale constant ring sheaf
together with an identification `a` of the realization of the pro-étale derived tensor product
with `T`: the tensor isomorphism of `Lν^*` followed by `a`, transported along `C ≅ Lν^* ⋙ D(F)`
(`AlgebraicGeometry.ProEtale.leftDerivedComparisonUpperStarCompRealizationIso`). -/
def finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (T : Scheme.{u})
    {T_T : proEtaleDerivedCategory T A ⥤ proEtaleDerivedCategory T A ⥤
      proEtaleDerivedCategory T A}
    (a : (postcompose₂.obj (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ≅
      (((whiskeringLeft₂ _).obj (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory).obj
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory).obj T_T) :
    (postcompose₂.obj (finiteCoefficientIntrinsicDerivedComparison T A)).obj
        (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ≅
      (((whiskeringLeft₂ _).obj (finiteCoefficientIntrinsicDerivedComparison T A)).obj
        (finiteCoefficientIntrinsicDerivedComparison T A)).obj T_T :=
  Adjunction.tensorIsoOfIso
    (Adjunction.tensorCompIso
      (asIso (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        T).leftDerivedTensorComparison) a)
    (leftDerivedComparisonUpperStarCompRealizationIso A T)

section Projection

open Functor

variable {T_X : proEtaleDerivedCategory X A ⥤ proEtaleDerivedCategory X A ⥤
    proEtaleDerivedCategory X A}
  {T_Y : proEtaleDerivedCategory Y A ⥤ proEtaleDerivedCategory Y A ⥤
    proEtaleDerivedCategory Y A}
  {φ : (postcompose₂.obj (proEtaleConstantRingDerivedPullback A f)).obj T_Y ⟶
    (((whiskeringLeft₂ _).obj (proEtaleConstantRingDerivedPullback A f)).obj
      (proEtaleConstantRingDerivedPullback A f)).obj T_X}
  {aX : (postcompose₂.obj (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory).obj
      (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X) ≅
    (((whiskeringLeft₂ _).obj (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory).obj
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory).obj T_X}
  {aY : (postcompose₂.obj (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory).obj
      (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y) ≅
    (((whiskeringLeft₂ _).obj (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory).obj
      (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory).obj T_Y}

/-- **The comparison is compatible with the tensor comparisons of the pullbacks.** If the
realization square `D(F_Y) ⋙ D(f^*) ≅ Lf^* ⋙ D(F_X)` carries the pro-étale tensor comparison of
`Lf^*` to a tensor comparison `φ` of the constant-ring derived pullback (for identifications
`aX`, `aY` of the realized pro-étale tensor products with tensor structures `T_X`, `T_Y`), then
the commutation `C ⋙ Lf^* ≅ Lf^* ⋙ C` of the comparison `C` with the pullbacks carries the étale
tensor comparison of `Lf^*` to `φ`. -/
theorem comparisonCompatible_finiteCoefficientIntrinsicDerivedComparisonPullbackIso
    (H : Adjunction.ComparisonCompatible (SpTowerProjection.realizationPullbackSquare A f)
      (ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)
      φ aX aY) :
    Adjunction.ComparisonCompatible
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A f).symm
      (Etale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f) φ
      (finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A X aX)
      (finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A Y aY) := by
  rw [finiteCoefficientIntrinsicDerivedComparisonPullbackIso_symm_eq]
  exact ((comparisonCompatible_leftDerivedComparisonUpperStarCompUpperStarIso _ f).hComp
    H).transport _ _

/-- **The comparison carries the étale projection map to the pro-étale one.** Under the
hypothesis of `comparisonCompatible_finiteCoefficientIntrinsicDerivedComparisonPullbackIso`,
the comparison `C` carries the étale projection map `Rf_* M ⊗ᴸ L ⟶ Rf_*(M ⊗ᴸ Lf^* L)` to the
right adjoint projection map of the constant-ring adjunction `Lf^* ⊣ Rf_*` for `φ`, up to the
tensor isomorphisms of `C`, the commutation `C ⋙ Lf^* ≅ Lf^* ⋙ C` and its mate
`C ∘ Rf_* ⟶ Rf_* ∘ C`
(`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPushforward`). -/
theorem map_rightDerivedLowerStarProjectionMap_finiteCoefficientIntrinsicDerivedComparison
    (H : Adjunction.ComparisonCompatible (SpTowerProjection.realizationPullbackSquare A f)
      (ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)
      φ aX aY)
    (M : FiniteCoefficientEtaleDerivedCategory X (ULift.{u + 1, u} A))
    (L : FiniteCoefficientEtaleDerivedCategory Y (ULift.{u + 1, u} A)) :
    (finiteCoefficientIntrinsicDerivedComparison Y A).map
        (((Etale.rightDerivedLowerStarProjectionMap
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).app M).app L) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPushforward A f).app
        (((Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).obj M).obj
          ((L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).obj L)) ≫
      (proEtaleConstantRingPushforward A f).rightDerivedFunctor.map
        ((((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A X aX).hom.app M).app
            ((L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).obj L)) ≫
          (T_X.obj ((finiteCoefficientIntrinsicDerivedComparison X A).obj M)).map
            ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A f).hom.app L)) =
      ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A Y aY).hom.app
          ((Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).rightDerivedFunctor.obj
            M)).app L ≫
        (T_Y.map ((finiteCoefficientIntrinsicDerivedComparisonPushforward A f).app M)).app
          ((finiteCoefficientIntrinsicDerivedComparison Y A).obj L) ≫
        ((Adjunction.rightAdjointProjectionMap
          (proEtaleConstantRingAdjunction A f).mapDerivedCategoryRightDerivedAdjunction φ).app
          ((finiteCoefficientIntrinsicDerivedComparison X A).obj M)).app
          ((finiteCoefficientIntrinsicDerivedComparison Y A).obj L) :=
  Adjunction.map_rightAdjointProjectionMap_comp_mateEquiv
    (Etale.derivedUpperStarLowerStarAdjunction _ f)
    (proEtaleConstantRingAdjunction A f).mapDerivedCategoryRightDerivedAdjunction
    (comparisonCompatible_finiteCoefficientIntrinsicDerivedComparisonPullbackIso A f H) M L

/-- **The comparison carries the étale projection map to the pro-étale one**, existential form:
if the realization square is compatible with the pro-étale tensor comparison of `Lf^*` and a tensor
comparison `φ` of the constant-ring derived pullback (for some identifications of the realized
pro-étale tensor products), then there are tensor isomorphisms of the comparison `C`, compatible
with `φ` and the commutation `C ⋙ Lf^* ≅ Lf^* ⋙ C`, through which `C` carries the étale
projection map to the projection map of the constant-ring adjunction for `φ`. At level `n` of
the tower calculus the hypothesis is
`SpTowerProjection.exists_comparisonCompatible_realizationPullbackSquare`.
The étale projection map is `CategoryTheory.Adjunction.monoidalProjection` of `Lf^* ⊣ Rf_*`
(`AlgebraicGeometry.Etale.rightDerivedLowerStarProjectionMap_app_app_eq_monoidalProjection`). -/
theorem exists_map_rightDerivedLowerStarProjectionMap_finiteCoefficientIntrinsicDerivedComparison
    (h : ∃ (aX : (postcompose₂.obj
          (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X) ≅
      (((whiskeringLeft₂ _).obj (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory).obj
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory).obj T_X)
      (aY : (postcompose₂.obj (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y) ≅
      (((whiskeringLeft₂ _).obj (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory).obj
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory).obj T_Y),
      Adjunction.ComparisonCompatible (SpTowerProjection.realizationPullbackSquare A f)
        (ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)
        φ aX aY) :
    ∃ (mX : (postcompose₂.obj (finiteCoefficientIntrinsicDerivedComparison X A)).obj
        (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X) ≅
      (((whiskeringLeft₂ _).obj (finiteCoefficientIntrinsicDerivedComparison X A)).obj
        (finiteCoefficientIntrinsicDerivedComparison X A)).obj T_X)
      (mY : (postcompose₂.obj (finiteCoefficientIntrinsicDerivedComparison Y A)).obj
        (Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y) ≅
      (((whiskeringLeft₂ _).obj (finiteCoefficientIntrinsicDerivedComparison Y A)).obj
        (finiteCoefficientIntrinsicDerivedComparison Y A)).obj T_Y),
      Adjunction.ComparisonCompatible
        (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A f).symm
        (Etale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f) φ
        mX mY ∧
      ∀ (M : FiniteCoefficientEtaleDerivedCategory X (ULift.{u + 1, u} A))
        (L : FiniteCoefficientEtaleDerivedCategory Y (ULift.{u + 1, u} A)),
        (finiteCoefficientIntrinsicDerivedComparison Y A).map
            (((Etale.rightDerivedLowerStarProjectionMap
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).app M).app L) ≫
          (finiteCoefficientIntrinsicDerivedComparisonPushforward A f).app
            (((Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X).obj M).obj
              ((L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).obj L)) ≫
          (proEtaleConstantRingPushforward A f).rightDerivedFunctor.map
            ((mX.hom.app M).app ((L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
                f)).obj L) ≫
              (T_X.obj ((finiteCoefficientIntrinsicDerivedComparison X A).obj M)).map
                ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso A f).hom.app L)) =
        (mY.hom.app ((Etale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
            f).rightDerivedFunctor.obj M)).app L ≫
          (T_Y.map ((finiteCoefficientIntrinsicDerivedComparisonPushforward A f).app M)).app
            ((finiteCoefficientIntrinsicDerivedComparison Y A).obj L) ≫
          ((Adjunction.rightAdjointProjectionMap
            (proEtaleConstantRingAdjunction A f).mapDerivedCategoryRightDerivedAdjunction φ).app
            ((finiteCoefficientIntrinsicDerivedComparison X A).obj M)).app
            ((finiteCoefficientIntrinsicDerivedComparison Y A).obj L) := by
  obtain ⟨aX, aY, H⟩ := h
  refine ⟨finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A X aX,
    finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A Y aY,
    comparisonCompatible_finiteCoefficientIntrinsicDerivedComparisonPullbackIso A f H, fun M L ↦ ?_⟩
  exact map_rightDerivedLowerStarProjectionMap_finiteCoefficientIntrinsicDerivedComparison A f H M L

end Projection

namespace SpTowerProjection

open SpTowerShriek Functor

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

attribute [local instance 2000] CommRing.toRing

/-- At level `n` of the tower calculus, the realization square carries the pro-étale tensor
comparison of `Lf^*` to the level tensor/pullback comparison `levelTensorPullbackIso`, for some
identifications of the realized pro-étale tensor products with the level tensor products. -/
theorem exists_comparisonCompatible_realizationPullbackSquare (b : Base l E) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ) :
    ∃ (aX : (postcompose₂.obj
          (sfIntrinsicModuleEquivalence X (R l E n)).functor.mapDerivedCategory).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))) X) ≅
      (((whiskeringLeft₂ _).obj
        (sfIntrinsicModuleEquivalence X (R l E n)).functor.mapDerivedCategory).obj
        (sfIntrinsicModuleEquivalence X (R l E n)).functor.mapDerivedCategory).obj
          (curry.obj (levelTensor l E b X n)))
      (aY : (postcompose₂.obj
          (sfIntrinsicModuleEquivalence Y (R l E n)).functor.mapDerivedCategory).obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))) Y) ≅
      (((whiskeringLeft₂ _).obj
        (sfIntrinsicModuleEquivalence Y (R l E n)).functor.mapDerivedCategory).obj
        (sfIntrinsicModuleEquivalence Y (R l E n)).functor.mapDerivedCategory).obj
          (curry.obj (levelTensor l E b Y n))),
      Adjunction.ComparisonCompatible (realizationPullbackSquare (R l E n) f)
        (ProEtale.leftDerivedUpperStarTensorComparison
          (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n))) f)
        (curriedComparison (levelTensorPullbackIso l E b g n).hom) aX aY := by
  obtain ⟨M₀, h₀⟩ := exists_levelTensorPullbackIso_unitPureModel l E b g n
  have h3 := ProEtale.exists_realizationDerivedTensorIso X (R l E n)
    ((b.calculus X).levelClosed n) ((b.calculus X).levelTensorModels n)
  obtain ⟨aX, haX⟩ := h3
  have h4 := ProEtale.exists_realizationDerivedTensorIso Y (R l E n)
    ((b.calculus Y).levelClosed n) ((b.calculus Y).levelTensorModels n)
  obtain ⟨aY, haY⟩ := h4
  exact ⟨curriedIsoOfUncurried aX, curriedIsoOfUncurried aY,
    comparisonCompatible_realizationPullbackSquare (R l E n) f _ _ _ _ _ M₀ h₀ aY haY aX haX⟩

end SpTowerProjection

end AlgebraicGeometry.ProEtale
