/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginUnitorComparison
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleCoordinates
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnit
public import WeilConjectures.WeilSheaf.SmoothPuritySingleExactNormalization
public import WeilConjectures.AlgebraicGeometry.Comparison.ComparisonPureSections
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleUnitPullback

/-!
# The comparison of the étale unit in coefficient coordinates

Let `C` be the comparison from étale to pro-étale constant coefficients
`O_E/ℓ^{n+1}` on a scheme `T`. Two identifications of `C(𝟙)` with the level `n` evaluation of the
coefficient unit are available: `comparisonUnitIso` (through `C ≅ Lν^* ⋙ D(F)`, the unit
comparison of `Lν^*` and the realized unit) and the identification `levelUnitCoordinateIso` given
by coefficient coordinates. We show that they agree: both send `1` to `1`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerProjection.comparisonUnitIso_hom_eq`: `comparisonUnitIso` is
  `levelUnitCoordinateIso` followed by `Λ_T[0] ≅ Ev_n(O[0])`.

## Implementation details

The diagram chases in derived categories are proved for abstract categories and functors
(`CategoryTheory.Functor.leftDerivedComparison_unitIso_hom_eq`,
`CategoryTheory.Functor.mapDerivedCategorySingleFunctor_inv_app_comp_unit_comp`) and applied with
term-mode applications, which keeps the elaboration in the concrete categories cheap.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasDerivedCategory C] [Abelian.HasFunctorialFlatResolution C]

/-- The identification `𝟙[0] ≅ 𝟙` of the unit of `D(C)` followed by the unit comparison of the
localization functor `Q` is the identity of `Q 𝟙 = 𝟙[0]`. -/
lemma singleFunctorObjUnitIso_hom_comp_ε_Q :
    (singleFunctorObjUnitIso C).hom ≫ Functor.LaxMonoidal.ε (Q (C := C)) = 𝟙 _ := by
  have hη : (Functor.Monoidal.εIso (HomotopyCategory.quotient C (ComplexShape.up ℤ))).inv =
      𝟙 _ := by rfl
  have hQ : Functor.LaxMonoidal.ε (Q (C := C)) =
      (Functor.LaxMonoidal.ε Qh ≫ Qh.map (Functor.LaxMonoidal.ε (HomotopyCategory.quotient _ _))) ≫
        (quotientCompQhIso C).hom.app (𝟙_ _) := by
    rfl
  have hε : Functor.LaxMonoidal.ε (HomotopyCategory.quotient C (ComplexShape.up ℤ)) = 𝟙 _ := by
    rfl
  have hs : (singleFunctorIsoCompQ C 0).hom.app (𝟙_ _) = 𝟙 _ := by rfl
  simp only [singleFunctorObjUnitIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, asIso_inv, Category.assoc]
  rw [hη, hQ, hε, hs]
  simp only [Category.id_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  exact (quotientCompQhIso C).inv_hom_id_app _

end DerivedCategory

namespace AlgebraicGeometry.Etale

variable {A : Type*} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

/-- The identification of the unit of `D(X_ét)` with the unit sheaf in degree zero is the general
identification `DerivedCategory.singleFunctorObjUnitIso`. -/
lemma singleFunctorObjUnitIso_eq (X : Scheme.{u}) :
    singleFunctorObjUnitIso A X = DerivedCategory.singleFunctorObjUnitIso _ := by
  refine Iso.ext ?_
  simp only [singleFunctorObjUnitIso, DerivedCategory.singleFunctorObjUnitIso,
    DerivedCategory.singleFunctorObjIsoQh, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom,
    asIso_inv, Category.assoc]

end AlgebraicGeometry.Etale

namespace CategoryTheory.Functor

variable {𝒜 ℬ 𝒮 : Type*} [Category 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{u + 1} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [MonoidalClosed 𝒜] [BraidedCategory 𝒜]
  [HasDerivedCategory 𝒜] [Abelian.HasFunctorialFlatResolution 𝒜]
  [Category ℬ] [Abelian ℬ] [HasDerivedCategory ℬ] [Category 𝒮] [Abelian 𝒮] [HasDerivedCategory 𝒮]

/-- Let `F : 𝒜 ⥤ ℬ` and `ev : 𝒮 ⥤ ℬ` be exact and `r : F 𝟙 ≅ ev c`. The isomorphism
`D(F)(𝟙) ≅ D(F)(Q 𝟙) ≅ Q(F 𝟙[0]) ≅ Q(ev c[0]) ≅ D(ev)(c[0])`, read on `(F 𝟙)[0]` through
`D(F)(𝟙[0]) ≅ (F 𝟙)[0]` and `𝟙[0] ≅ 𝟙`, is `r` placed in degree zero. -/
lemma mapDerivedCategorySingleFunctor_inv_app_comp_unit_comp (F : 𝒜 ⥤ ℬ) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (ev : 𝒮 ⥤ ℬ) [ev.Additive]
    [PreservesFiniteLimits ev] [PreservesFiniteColimits ev] (c : 𝒮) (r : F.obj (𝟙_ 𝒜) ≅ ev.obj c) :
    (F.mapDerivedCategorySingleFunctor 0).inv.app (𝟙_ 𝒜) ≫
        F.mapDerivedCategory.map (DerivedCategory.singleFunctorObjUnitIso 𝒜).hom ≫
        F.mapDerivedCategory.map (LaxMonoidal.ε DerivedCategory.Q) ≫
        F.mapDerivedCategoryFactors.hom.app (𝟙_ _) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app
            (𝟙_ 𝒜) ≫ (HomologicalComplex.single ℬ (.up ℤ) 0).map r.hom ≫
          (HomologicalComplex.singleMapHomologicalComplex ev (.up ℤ) 0).inv.app c) ≫
        ev.mapDerivedCategoryFactors.inv.app ((HomologicalComplex.single 𝒮 (.up ℤ) 0).obj c) =
      (DerivedCategory.singleFunctor ℬ 0).map r.hom ≫
        (ev.mapDerivedCategorySingleFunctor 0).inv.app c := by
  rw [← Functor.map_comp_assoc, DerivedCategory.singleFunctorObjUnitIso_hom_comp_ε_Q,
    CategoryTheory.Functor.map_id, Category.id_comp,
    ← cancel_mono ((ev.mapDerivedCategorySingleFunctor 0).hom.app _)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Functor.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app,
    Functor.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app_assoc]
  erw [Category.comp_id, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ ?_
  apply HomologicalComplex.from_single_hom_ext
  simp [Functor.mapCochainComplexSingleFunctor]

section Comparison

variable {𝒜' ℳ : Type*} [Category.{u + 1} 𝒜'] [Abelian 𝒜'] [IsGrothendieckAbelian.{u + 1} 𝒜']
  [MonoidalCategory 𝒜'] [MonoidalPreadditive 𝒜'] [MonoidalClosed 𝒜'] [BraidedCategory 𝒜']
  [Abelian.HasFunctorialFlatResolution 𝒜']
  [Category.{u + 1} ℳ] [Abelian ℳ] [IsGrothendieckAbelian.{u + 1} ℳ]
  [MonoidalCategory ℳ] [MonoidalPreadditive ℳ] [MonoidalClosed ℳ] [BraidedCategory ℳ]
  [Abelian.HasFunctorialFlatResolution ℳ]

attribute [local instance] Functor.leftDerivedFunctorMonoidal

/-- Let `ν : 𝒜' ⥤ ℳ` be exact and monoidal, `Fr : ℳ ⥤ ℬ` exact, and let
`u : D(Fr)(𝟙) ⟶ D(ev)(c[0])` be `r : Fr 𝟙 ≅ ev c` placed in degree zero. Then
`C(𝟙) ≅ D(Fr)(Lν 𝟙) ⟶ D(Fr)(𝟙) ⟶ D(ev)(c[0])`, for `C = D(ν ⋙ Fr)`, is
`C(𝟙) ≅ C(𝟙[0]) ≅ (Fr (ν 𝟙))[0]` followed by `Fr (ν 𝟙) ⟶ Fr 𝟙 ≅ ev c` placed in degree zero. -/
lemma leftDerivedComparison_unit_eq (ν : 𝒜' ⥤ ℳ) [ν.Additive] [PreservesFiniteLimits ν]
    [PreservesFiniteColimits ν] [ν.PreservesKFlatQuasiIso] [ν.PreservesFlat] [ν.IsLeftAdjoint]
    [ν.Monoidal] (Fr : ℳ ⥤ ℬ) [Fr.Additive] [PreservesFiniteLimits Fr]
    [PreservesFiniteColimits Fr] (ev : 𝒮 ⥤ ℬ) [ev.Additive] [PreservesFiniteLimits ev]
    [PreservesFiniteColimits ev] (c : 𝒮) (r : Fr.obj (𝟙_ ℳ) ≅ ev.obj c)
    (u : Fr.mapDerivedCategory.obj (𝟙_ _) ⟶ ev.mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor 𝒮 0).obj c))
    (hu : (Fr.mapDerivedCategorySingleFunctor 0).inv.app (𝟙_ ℳ) ≫
        Fr.mapDerivedCategory.map (DerivedCategory.singleFunctorObjUnitIso ℳ).hom ≫ u =
      (DerivedCategory.singleFunctor ℬ 0).map r.hom ≫
        (ev.mapDerivedCategorySingleFunctor 0).inv.app c)
    (w : Fr.obj (ν.obj (𝟙_ 𝒜')) ⟶ ev.obj c) (hw : Fr.map (OplaxMonoidal.η ν) ≫ r.hom = w) :
    (isoWhiskerRight ν.leftDerivedFunctorIsoMapDerivedCategory Fr.mapDerivedCategory ≪≫
        mapDerivedCategoryCompIso ν Fr).inv.app (𝟙_ _) ≫
      Fr.mapDerivedCategory.map (OplaxMonoidal.η ν.leftDerivedFunctor) ≫ u =
    (ν ⋙ Fr).mapDerivedCategory.map (DerivedCategory.singleFunctorObjUnitIso 𝒜').inv ≫
      ((ν ⋙ Fr).mapDerivedCategorySingleFunctor 0).hom.app (𝟙_ 𝒜') ≫
      (DerivedCategory.singleFunctor ℬ 0).map w ≫
        (ev.mapDerivedCategorySingleFunctor 0).inv.app c := by
  have hη : OplaxMonoidal.η ν.leftDerivedFunctor = ν.leftDerivedFunctorObjUnitIso.hom := rfl
  rw [hη, leftDerivedFunctorObjUnitIso_hom_eq,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_eq_exact]
  have hF : Fr.mapDerivedCategory.map
      ((DerivedCategory.singleFunctor ℳ 0).map (OplaxMonoidal.η ν)) =
      (Fr.mapDerivedCategorySingleFunctor 0).hom.app _ ≫
        (DerivedCategory.singleFunctor ℬ 0).map (Fr.map (OplaxMonoidal.η ν)) ≫
        (Fr.mapDerivedCategorySingleFunctor 0).inv.app _ := by
    have h := (Fr.mapDerivedCategorySingleFunctor 0).hom.naturality (OplaxMonoidal.η ν)
    simp only [Functor.comp_map] at h
    rw [← reassoc_of% h, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have hι := ν.leftDerivedFunctorIsoMapDerivedCategory.inv.naturality
    (DerivedCategory.singleFunctorObjUnitIso 𝒜').inv
  have hC := (mapDerivedCategoryCompIso ν Fr).inv.naturality
    (DerivedCategory.singleFunctorObjUnitIso 𝒜').inv
  have hS := mapDerivedCategoryCompIso_hom_app_singleFunctor ν Fr (𝟙_ 𝒜')
  simp only [Iso.trans_inv, NatTrans.comp_app, isoWhiskerRight_inv, whiskerRight_app,
    Functor.map_comp, Category.assoc, hF, ← hw, ← hu]
  rw [← reassoc_of% hS, reassoc_of% hC]
  refine congrArg (_ ≫ ·) ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← hι, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- `leftDerivedComparison_unit_eq` in the form of composites of isomorphisms, for an
identification `s` of `𝟙[0]` with `𝟙` equal to `DerivedCategory.singleFunctorObjUnitIso`. -/
lemma leftDerivedComparison_unitIso_hom_eq (ν : 𝒜' ⥤ ℳ) [ν.Additive] [PreservesFiniteLimits ν]
    [PreservesFiniteColimits ν] [ν.PreservesKFlatQuasiIso] [ν.PreservesFlat] [ν.IsLeftAdjoint]
    [ν.Monoidal] (Fr : ℳ ⥤ ℬ) [Fr.Additive] [PreservesFiniteLimits Fr]
    [PreservesFiniteColimits Fr] (ev : 𝒮 ⥤ ℬ) [ev.Additive] [PreservesFiniteLimits ev]
    [PreservesFiniteColimits ev] (c : 𝒮) (r : Fr.obj (𝟙_ ℳ) ≅ ev.obj c)
    (U : Fr.mapDerivedCategory.obj (𝟙_ _) ≅ ev.mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor 𝒮 0).obj c))
    (hU : (Fr.mapDerivedCategorySingleFunctor 0).inv.app (𝟙_ ℳ) ≫
        Fr.mapDerivedCategory.map (DerivedCategory.singleFunctorObjUnitIso ℳ).hom ≫ U.hom =
      (DerivedCategory.singleFunctor ℬ 0).map r.hom ≫
        (ev.mapDerivedCategorySingleFunctor 0).inv.app c)
    (W : Fr.obj (ν.obj (𝟙_ 𝒜')) ≅ ev.obj c) (hW : Fr.map (OplaxMonoidal.η ν) ≫ r.hom = W.hom)
    (s : (DerivedCategory.singleFunctor 𝒜' 0).obj (𝟙_ 𝒜') ≅ 𝟙_ _)
    (hs : s = DerivedCategory.singleFunctorObjUnitIso 𝒜') :
    (((isoWhiskerRight ν.leftDerivedFunctorIsoMapDerivedCategory Fr.mapDerivedCategory ≪≫
        mapDerivedCategoryCompIso ν Fr).app (𝟙_ _)).symm ≪≫
      Fr.mapDerivedCategory.mapIso (Monoidal.εIso ν.leftDerivedFunctor).symm ≪≫ U).hom =
    ((ν ⋙ Fr).mapDerivedCategory.mapIso s.symm ≪≫
      ((ν ⋙ Fr).mapDerivedCategorySingleFunctor 0).app (𝟙_ 𝒜') ≪≫
      (DerivedCategory.singleFunctor ℬ 0).mapIso W).hom ≫
      (ev.mapDerivedCategorySingleFunctor 0).inv.app c := by
  subst hs
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Monoidal.εIso_inv, Iso.app_hom, Category.assoc]
  exact leftDerivedComparison_unit_eq ν Fr ev c r U.hom hU W.hom hW

end Comparison

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme SpTowerShriek SpTowerClasses SpTowerCalculus DiagonalTrace

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

attribute [local instance] Functor.leftDerivedFunctorMonoidal

/-- Coefficient coordinates of the unit are the realization of the unit comparison of `ν^*`
followed by `realizationTensorUnitIso`: both send `1` to `1`. -/
theorem realization_map_η_comp_realizationTensorUnitIso_hom (T : Scheme.{u}) (n : ℕ)
    [Finite (R l E n)] {hT : IsUnit ((l ^ (n + 1) : ℕ) : Γ(T, ⊤))}
    (cc : SpTowerP1.CoefficientCoordinates l E n T hT) :
    (sfIntrinsicModuleEquivalence T (R l E n)).functor.map
        (Functor.OplaxMonoidal.η
          (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) T)) ≫
      (realizationTensorUnitIso l E T n).hom = cc.unit.hom := by
  rw [← cancel_epi cc.unit.inv, Iso.inv_hom_id,
    ← cancel_epi (coefficientEvaluationUnitIso l E T n).hom, Category.comp_id]
  apply (SheafOfModules.unitHomEquiv _).injective
  ext W
  rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  rw [coefficientEvaluationUnitIso_hom_app_one]
  set U := Scheme.Etale.mk (𝟙 T)
  set g : W.unop ⟶ (toProEt T).obj U := (ProEt.isTerminalMkId T).from W.unop
  have h₂ : cc.unit.inv.val.app W ((toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj
      (CommRingCat.of (SpTowerP1.levelRing l E n)))).app W 1) =
      sfIntrinsicRealizationUnit T (R l E n) _ W
        (((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) T).obj
          (𝟙_ _)).obj.map g.op
          (((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) T).unit.app
            (𝟙_ _)).hom.app (Opposite.op U)
            ((toSheafify T.smallEtaleTopology ((Functor.const T.Etaleᵒᵖ).obj
              (ModuleCat.of (SpTowerP1.levelRing l E n) (SpTowerP1.levelRing l E n)))).app
                (Opposite.op U) (1 : SpTowerP1.levelRing l E n)))) := by
    rw [← cc.unit_sections (Opposite.op U) W g 1]
    exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.val.app W) cc.unit.hom_inv_id) _
  rw [h₂]
  refine (congrArg (fun y ↦ (realizationTensorUnitIso l E T n).hom.val.app W y)
    (sfIntrinsicRealizationUnit_naturality (R l E n) T _ W _)).trans ?_
  refine (congrArg (fun y ↦ (realizationTensorUnitIso l E T n).hom.val.app W
    (sfIntrinsicRealizationUnit T (R l E n) _ W y))
    ((comparison_pure_sections (ULift.{u + 1} (R l E n)) T).2 (Opposite.op U) W g 1)).trans ?_
  have h₁ := realizationTensorUnitIso_hom_unit l E T n W
  have h₃ : (toSheafify (ProEt.topology T) ((Functor.const T.ProEtᵒᵖ).obj
      (CommRingCat.of (SpTowerP1.levelRing l E n)))).app W 1 = 1 := map_one _
  refine (congrArg (fun y ↦ (realizationTensorUnitIso l E T n).hom.val.app W
    (sfIntrinsicRealizationUnit T (R l E n) _ W y)) ?_).trans (h₁.trans h₃.symm)
  rw [CategoryTheory.Sheaf.ε_sheafToPresheaf]
  rfl

/-- The realization of the unit, read on the realization of the étale unit placed in degree zero,
is `realizationTensorUnitIso` placed in degree zero. -/
theorem realizationUnitIso_hom_eq (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)] :
    ((sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategorySingleFunctor 0).inv.app
        (𝟙_ _) ≫
      (sfIntrinsicModuleEquivalence T (R l E n)).functor.mapDerivedCategory.map
        (_root_.DerivedCategory.singleFunctorObjUnitIso _).hom ≫
      (realizationUnitIso l E T n).hom =
    (_root_.DerivedCategory.singleFunctor _ 0).map (realizationTensorUnitIso l E T n).hom ≫
      ((ev l E T n).mapDerivedCategorySingleFunctor 0).inv.app _ :=
  Functor.mapDerivedCategorySingleFunctor_inv_app_comp_unit_comp _ _ _
    (realizationTensorUnitIso l E T n)

/-- **The comparison of the étale unit in coefficient coordinates.** The identification
`comparisonUnitIso : C(𝟙) ≅ Ev_n(O)` is the identification `C(𝟙) ≅ Λ_T[0]` of coefficient
coordinates followed by `Λ_T[0] ≅ Ev_n(O[0])`. -/
theorem comparisonUnitIso_hom_eq (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)]
    {hT : IsUnit ((l ^ (n + 1) : ℕ) : Γ(T, ⊤))}
    (cc : SpTowerP1.CoefficientCoordinates l E n T hT) :
    (comparisonUnitIso l E T n).hom =
      (levelUnitCoordinateIso l E n T cc).hom ≫
        ((ev l E T n).mapDerivedCategorySingleFunctor 0).inv.app _ :=
  Functor.leftDerivedComparison_unitIso_hom_eq _ _ _ _ _ _ (realizationUnitIso_hom_eq l E T n) _
    (realization_map_η_comp_realizationTensorUnitIso_hom l E T n cc) _
    (Etale.singleFunctorObjUnitIso_eq T)

end AlgebraicGeometry.ProEtale.SpTowerProjection
