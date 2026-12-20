/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTensorUnitLevels
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistLevels
import all WeilConjectures.SmoothPurity.CanonicalCoefficient.CanonicalCoefficientCompositionLaws
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSiteFiniteFree
import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorSection
import WeilConjectures.SecSmoothPurity.ModuleTensorGenerators
import Mathlib.CategoryTheory.Products.Bifunctor
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.TensorCoordinates.TowerClassTensorComparison

/-!
# Levels of the twist-shift constraint of coefficient towers

The twist-shift constraint `twistShiftIsoTensor : T ⋙ [2] ≅ L[2] ⊗ -` of strict systems is built,
through K-flat representatives, from the chain isomorphism `(F P)[2] ≅ L[2] ⊗ P` of a functor
`F ≅ - ⊗ L` (`WeilConjectures.CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor`). We make
this explicit: on a K-flat complex `P` it is the localization of the chain isomorphism
`twistShiftChainIso`, read through the total-tensor model of the system tensor product. At level
`n` and on K-flat complexes with flat terms, it is read through the tensor evaluation
`(b.calculus X).tensorEvaluation n` as the localization of a level chain map, which sends the pure
tensor `x ⊗ y` of the Tate line in degree `-2` and of `P` to the pure tensor `y ⊗ x`. We also
define the level `n` analogue `levelTwistShiftIsoTensor` and compute it on K-flat complexes.

## Main definitions

* `WeilConjectures.mapHomologicalComplexShiftChainIso`: the chain isomorphism `(F P)[n] ≅ L[n] ⊗ P`
  for `F ≅ - ⊗ L`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistShiftChainIso`: its instance for the Tate twist
  of strict systems.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistShiftIsoTensor`: the level `n` twist-shift
  constraint `(- ⊗ L_n) ⋙ [2] ≅ L_n[2] ⊗ -`.

## Main statements

* `WeilConjectures.CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor_hom_app_Q`: the
  computation of `mapDerivedCategoryShiftIsoTensor` on K-flat complexes.
* `WeilConjectures.mapHomologicalComplexShiftChainIso_inv_tensorSection`: the inverse chain
  isomorphism on pure tensors.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistShiftIsoTensor_hom_app_Q`: the twist-shift
  constraint on K-flat complexes.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistShiftIsoTensor_levelChain`: its level `n`
  evaluation on K-flat complexes with flat terms is the localization of a level chain map.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistShiftChainIso_inv_tensorSection`: the chain map
  on pure tensors; combined with
  `SemilinearSections.TensorComparisonModel.chain_comp_map_tensorSummand_tensorSection`
  this computes the level chain map on level pure tensors.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistShiftIsoTensor_hom_app_Q`: the level `n`
  constraint on K-flat complexes.

## Implementation details

The chosen normalized tensor model in `twistShiftIsoTensor` is transported along an equality of
closed structures; it is replaced by the tensor model of the system calculus using the uniqueness of
total-tensor models (`WeilConjectures.CanonicalCoefficient.tensorModels_unique`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u c v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace WeilConjectures

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Sheaf J CommRingCat.{max c v u})

set_option hygiene false in
/-- Module sheaves over `A`. -/
local notation "𝓜" =>
  SheafOfModules.{max c v u} ((sheafCompose J (forget₂ CommRingCat.{max c v u}
    RingCat.{max c v u})).obj A)

variable [HasSheafify J AddCommGrpCat.{max c v u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max c v u}]

attribute [local instance] SheafOfModules.isMonoidal_W_independentCoefficients
  SheafOfModules.monoidalCategory SheafOfModules.symmetricCategory
  SheafOfModules.preservesZeroMorphisms_curriedTensor_independentCoefficients
  SheafOfModules.preservesZeroMorphisms_curriedTensor_obj_independentCoefficients

/-- If `F ≅ - ⊗ L`, the termwise application of `F` followed by the shift by `n` is isomorphic,
as a functor of cochain complexes, to the total tensor product with `L[n]` on the left; the
localization of this isomorphism is `mapHomologicalComplexShiftIsoTotalTensor`. -/
def mapHomologicalComplexShiftChainIso (L : 𝓜) (F : 𝓜 ⥤ 𝓜) [F.Additive]
    (e : F ≅ tensorRight L) (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ shiftFunctor (CochainComplex 𝓜 ℤ) n ≅
      (Functor.curry.obj (coefficientTotalTensor.{u, c, v} J A)).obj
        (((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L)⟦n⟧) :=
  (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight L ≪≫ e.symm) _)
      _).symm ≪≫ (map₂CochainComplexShiftSingleIso.{u, c, v} J A L n).symm ≪≫
    (curryCoefficientTotalTensorIso.{u, c, v} J A _).symm

/-- `mapHomologicalComplexShiftIsoTotalTensor` is the localization of
`mapHomologicalComplexShiftChainIso`. -/
theorem mapHomologicalComplexShiftIsoTotalTensor_hom_app [HasDerivedCategory.{w} 𝓜] (L : 𝓜)
    (F : 𝓜 ⥤ 𝓜) [F.Additive] (e : F ≅ tensorRight L) (n : ℤ) (P : CochainComplex 𝓜 ℤ) :
    (mapHomologicalComplexShiftIsoTotalTensor.{u, c, v, w} J A L F e n).hom.app P =
      DerivedCategory.Q.map
        ((mapHomologicalComplexShiftChainIso.{u, c, v} J A L F e n).hom.app P) :=
  Category.id_comp _

omit [HasSheafify J AddCommGrpCat.{max c v u}] in
/-- On the summand of degree `(0, m)` of the total tensor product of `L[0]` with `P`, the
identification `mapBifunctorSingle₁Iso` with the termwise tensor product is the identification of
the degree zero term of `L[0]` with `L`. -/
@[reassoc]
theorem ιMapBifunctor_mapBifunctorSingle₁Iso_hom_f (L : 𝓜) (P : CochainComplex 𝓜 ℤ) (m : ℤ) :
    CochainComplex.ιMapBifunctor ((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L) P
        (curriedTensor 𝓜) 0 m m (zero_add m) ≫
      (CochainComplex.mapBifunctorSingle₁Iso (curriedTensor 𝓜) L P).hom.f m =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 L).hom ▷ P.X m := by
  rw [← cancel_epi ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 L).inv ▷ P.X m),
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ.f m)
    (CochainComplex.mapBifunctorSingle₁Iso (curriedTensor 𝓜) L P).inv_hom_id)
  rw [HomologicalComplex.comp_f, CochainComplex.mapBifunctorSingle₁Iso_inv_f, Category.assoc]
  rfl

/-- The term of degree `-n` of the complex `L[n]` is `L`. -/
def singleShiftXIso (L : 𝓜) (n : ℤ) :
    (((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L)⟦n⟧).X (-n) ≅ L :=
  CochainComplex.shiftFunctorObjXIso _ n (-n) 0 (neg_add_cancel n).symm ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 L

/-- On the summand of degree `(-n, k + n)` of the total tensor product of `L[n]` with `P`, the
inverse of `mapHomologicalComplexShiftChainIso` is the braiding `L ⊗ P^{k+n} ≅ P^{k+n} ⊗ L`
followed by `e⁻¹ : P^{k+n} ⊗ L ≅ F(P^{k+n})`. -/
theorem ιMapBifunctor_mapHomologicalComplexShiftChainIso_inv_app_f (L : 𝓜) (F : 𝓜 ⥤ 𝓜)
    [F.Additive] (e : F ≅ tensorRight L) (n k : ℤ) (P : CochainComplex 𝓜 ℤ) :
    HomologicalComplex.ιMapBifunctor (((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L)⟦n⟧) P
        (curriedTensor 𝓜) (.up ℤ) (-n) (k + n) k (by simp) ≫
      ((mapHomologicalComplexShiftChainIso.{u, c, v} J A L F e n).inv.app P).f k =
    (singleShiftXIso.{u, c, v} J A L n).hom ▷ P.X (k + n) ≫
      (β_ L (P.X (k + n))).hom ≫ e.inv.app (P.X (k + n)) := by
  simp [singleShiftXIso, mapHomologicalComplexShiftChainIso, map₂CochainComplexShiftSingleIso,
    curryCoefficientTotalTensorIso, Functor.map₂CochainComplexObjShiftIso,
    CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_assoc _ _ _ _ (-n) (k + n) k _ 0 (k + n)
      (by omega) rfl,
    ιMapBifunctor_mapBifunctorSingle₁Iso_hom_f_assoc.{u, c, v}]

section PureTensors

variable [EssentiallySmall.{max c v u} C]

omit [HasSheafify J AddCommGrpCat.{max c v u}] in
/-- Whiskering a morphism of module sheaves on the right sends a pure tensor `x ⊗ y` to
`f x ⊗ y`. -/
theorem whiskerRight_tensorSection {M M' : 𝓜} (f : M ⟶ M') (N : 𝓜) (U : Cᵒᵖ) (x : M.val.obj U)
    (y : N.val.obj U) :
    (f ▷ N).val.app U (SemilinearSections.tensorSection.{c, v, u} J A M N U x y) =
      SemilinearSections.tensorSection.{c, v, u} J A M' N U (f.val.app U x) y := by
  rw [← MonoidalCategory.tensorHom_id]
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 ((sheafCompose J (forget₂ CommRingCat.{max c v u} RingCat.{max c v u})).obj A).obj)
  have h1 := congrArg (fun k ↦ k.val.app U ((adj.unit.app (M.val ⊗ N.val)).app U (x ⊗ₜ y)))
    (SheafOfModules.tensorObjIsoSheafification_inv_naturality f (𝟙 N))
  have h2 := congrArg (fun k ↦ k.app U (x ⊗ₜ y))
    (adj.unit.naturality (f.val ⊗ₘ SheafOfModules.Hom.val (𝟙 N)))
  refine h1.trans ?_
  exact congrArg (fun z ↦ (SheafOfModules.tensorObjIsoSheafification M' N).inv.val.app U z)
    h2.symm

omit [HasSheafify J AddCommGrpCat.{max c v u}] in
/-- The braiding of module sheaves sends a pure tensor `x ⊗ y` to `y ⊗ x`. -/
theorem braiding_hom_tensorSection (M N : 𝓜) (U : Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (β_ M N).hom.val.app U (SemilinearSections.tensorSection.{c, v, u} J A M N U x y) =
      SemilinearSections.tensorSection.{c, v, u} J A N M U y x :=
  CochainPullback.moduleTmul_braiding M N U x y

/-- The inverse of `mapHomologicalComplexShiftChainIso` sends the pure tensor of a section `x`
of `L` in degree `-n` and a section `y` of `P` in degree `k + n` to `e⁻¹ (y ⊗ x)`. -/
theorem mapHomologicalComplexShiftChainIso_inv_tensorSection (L : 𝓜) (F : 𝓜 ⥤ 𝓜)
    [F.Additive] (e : F ≅ tensorRight L) (n k : ℤ) (P : CochainComplex 𝓜 ℤ) (U : Cᵒᵖ)
    (x : L.val.obj U) (y : (P.X (k + n)).val.obj U) :
    (((mapHomologicalComplexShiftChainIso.{u, c, v} J A L F e n).inv.app P).f k).val.app U
        ((HomologicalComplex.ιMapBifunctor (((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L)⟦n⟧)
          P (curriedTensor 𝓜) (.up ℤ) (-n) (k + n) k (by simp)).val.app U
          (SemilinearSections.tensorSection.{c, v, u} J A _ (P.X (k + n)) U
            ((singleShiftXIso.{u, c, v} J A L n).inv.val.app U x) y)) =
      (e.inv.app (P.X (k + n))).val.app U
        (SemilinearSections.tensorSection.{c, v, u} J A (P.X (k + n)) L U y x) := by
  refine (congrArg (fun φ ↦ φ.val.app U (SemilinearSections.tensorSection.{c, v, u} J A _
      (P.X (k + n)) U ((singleShiftXIso.{u, c, v} J A L n).inv.val.app U x) y))
    (ιMapBifunctor_mapHomologicalComplexShiftChainIso_inv_app_f.{u, c, v} J A L F e n k P)).trans ?_
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg (fun z ↦ (e.inv.app (P.X (k + n))).val.app U
      ((β_ L (P.X (k + n))).hom.val.app U z))
    (whiskerRight_tensorSection J A _ _ U _ y)).trans ?_
  refine congrArg (fun z ↦ (e.inv.app (P.X (k + n))).val.app U z)
    ((braiding_hom_tensorSection J A _ _ U _ y).trans ?_)
  rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
    Iso.inv_hom_id]
  rfl

omit [HasSheafify J AddCommGrpCat.{max c v u}] [J.WEqualsLocallyBijective AddCommGrpCat.{max c v u}]
  in
/-- The identification of the site tensor product with the monoidal tensor product sends the
monoidal pure tensor `x ⊗ y` to the site pure tensor `x ⊗ y`. -/
theorem siteSheafTensorRightIso_inv_tensorSection (M N : 𝓜) (U : Cᵒᵖ) (x : M.val.obj U)
    (y : N.val.obj U) :
    letI := SemilinearSections.abelianSheafify.{c, v, max c v u} J
    letI := SemilinearSections.locallyBijective.{c, v, max c v u} J
    ((SheafOfModules.siteSheafTensorRightIso A N).inv.app M).val.app U
        (SemilinearSections.tensorSection.{c, v, u} J A M N U x y) =
      SheafOfModules.siteSheafTensorTmul M N U x y := by
  let := SemilinearSections.abelianSheafify.{c, v, max c v u} J
  let := SemilinearSections.locallyBijective.{c, v, max c v u} J
  refine (congrArg (fun z ↦ ((SheafOfModules.siteSheafTensorRightIso A N).inv.app M).val.app U z)
    (AlgebraicGeometry.ProEtale.SpTowerClasses.TensorCoordinates.siteTensorIso_pure.{c, v, u}
      J A M N U x y)).symm.trans ?_
  exact congrArg (fun φ ↦ φ.val.app U (SheafOfModules.siteSheafTensorTmul M N U x y))
    ((SheafOfModules.siteSheafTensorRightIso A N).hom_inv_id_app M)

end PureTensors

/-- On a K-flat complex `P`, the comparison `mapDerivedCategoryShiftIsoTensor` of the shifted
derived functor of `F ≅ - ⊗ L` with the derived tensor product by `L[n]` is the composite of the
computation on complexes, the localization of `mapHomologicalComplexShiftChainIso`, the
total-tensor model, and the identification of `L[n]`. -/
theorem CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor_hom_app_Q
    [hD : HasDerivedCategory.{w} 𝓜]
    {S : CoefficientClosedStructure (derivedInternalHomOfUniverses.{c, v, u, w} J A)}
    (T : CoefficientTensorModels.{u, c, v, w} J A S) (L : 𝓜) (F : 𝓜 ⥤ 𝓜) [hF : F.Additive]
    [hFl : PreservesFiniteLimits F] [hFc : PreservesFiniteColimits F] (e : F ≅ tensorRight L)
    (n : ℤ) (P : CochainComplex 𝓜 ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{c, v, max c v u} (J := J) (R := A) P)
    (hL : CochainComplex.IsKFlatIndependentCoefficients.{c, v, max c v u} (J := J) (R := A)
      (((HomologicalComplex.single 𝓜 (.up ℤ) 0).obj L)⟦n⟧)) :
    (T.mapDerivedCategoryShiftIsoTensor J A L F e n).hom.app (DerivedCategory.Q.obj P) =
      (mapDerivedCategoryShiftFactors.{u, c, v, w} J A F n).hom.app P ≫
        DerivedCategory.Q.map
          ((mapHomologicalComplexShiftChainIso.{u, c, v} J A L F e n).hom.app P) ≫
        (T.iso J A S _ P hL hP).hom ≫
        S.tensor.map (Prod.mkHom ((DerivedCategory.Q.commShiftIso n).app _ ≪≫
          (shiftFunctor _ n).mapIso
            ((DerivedCategory.singleFunctorIsoCompQ 𝓜 0).app L).symm).hom (𝟙 _)) := by
  let := coefficientKFlatInclusion_comp_Q_isLocalization.{u, c, v, w} J A
  refine Eq.trans (NatTrans.congr_app (Functor.map_preimage (Localization.whiskeringLeftFunctor'
    (coefficientKFlatInclusion.{u, c, v} J A ⋙ DerivedCategory.Q)
    ((HomologicalComplex.quasiIso _ (.up ℤ)).inverseImage
      (coefficientKFlatInclusion.{u, c, v} J A)) (DerivedCategory 𝓜)) _)
    (⟨P, hP⟩ : ObjectProperty.FullSubcategory _)) ?_
  rw [← mapHomologicalComplexShiftIsoTotalTensor_hom_app]
  simp only [Functor.comp_obj, Functor.curry_obj_obj_obj, Localization.whiskeringLeftFunctor'_obj,
    Functor.isoWhiskerLeft_trans, DerivedCategory.Q_obj_single_obj, Functor.mapIso_symm,
    Functor.mapIso_trans, Iso.trans_assoc, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.app_inv,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Functor.curry_obj_map_app, Category.id_comp, Bifunctor.map_comp_id, leftComparison,
    CoefficientTensorModels.iso]
  rfl

end WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open SpTowerClasses WeilConjectures Opposite

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The Tate line of strict systems in degree `-2`. -/
abbrev lineShiftComplex {X : Scheme.{u}} (c : Chern l E X) :
    CochainComplex (SpTowerShriek.S l E X) ℤ :=
  ((HomologicalComplex.single (SpTowerShriek.S l E X) (.up ℤ) 0).obj (lineModule l E c))⟦(2 : ℤ)⟧

/-- The identification of the localization of `lineShiftComplex` with the shifted Tate line. -/
def lineShiftIso {X : Scheme.{u}} (c : Chern l E X) :
    (DerivedCategory.Q.obj (lineShiftComplex l E c) : SpTowerShriek.D l E X) ≅
      (line l E c)⟦(2 : ℤ)⟧ :=
  (DerivedCategory.Q.commShiftIso (2 : ℤ)).app
      ((HomologicalComplex.single (SpTowerShriek.S l E X) (.up ℤ) 0).obj (lineModule l E c)) ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (SpTowerShriek.S l E X) 0).app
        (lineModule l E c)).symm

/-- The termwise twist of a complex of strict systems by the Tate line, followed by the shift by
two, is the total tensor product with `lineShiftComplex`. -/
def twistShiftChainIso {X : Scheme.{u}} {c : Chern l E X} (t : Twisting l E c) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := t.additive
    t.equivalence.functor.mapHomologicalComplex (.up ℤ) ⋙ shiftFunctor _ (2 : ℤ) ≅
      (Functor.curry.obj (SemilinearSections.totalTensor.{u + 1, u, u + 1} _
        (systemRing l E X))).obj (lineShiftComplex l E c) :=
  letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  letI := t.additive
  mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
    (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X) (lineModule l E c)
    t.equivalence.functor
    (eqToIso t.forward ≪≫
      SheafOfModules.siteSheafTensorRightIso (systemRing l E X) (lineModule l E c)) 2

/-- The shifted Tate line of strict systems is K-flat. -/
theorem lineShiftComplex_isKFlat {X : Scheme.{u}} {c : Chern l E X} (t : Twisting l E c) :
    CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology X)) (R := systemRing l E X)
      (lineShiftComplex l E c) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SheafOfModules.isMonoidal_W_independentCoefficients (systemRing l E X)
  let := SheafOfModules.monoidalCategory (systemRing l E X)
  let e := eqToIso t.forward ≪≫
    SheafOfModules.siteSheafTensorRightIso (systemRing l E X) (lineModule l E c)
  let := t.limits
  let := t.colimits
  let : PreservesFiniteLimits (tensorRight (lineModule l E c)) := preservesFiniteLimits_of_natIso e
  let : PreservesFiniteColimits (tensorRight (lineModule l E c)) :=
    preservesFiniteColimits_of_natIso e
  exact isKFlatIndependentCoefficients_shift_single.{u + 1, u + 1, u} _ _ (lineModule l E c) 2

/-- **The twist-shift constraint on K-flat complexes.** On a K-flat complex `P` of strict
systems, `twistShiftIsoTensor` is the localization of the chain isomorphism
`twistShiftChainIso`, read through the total-tensor model of the system tensor product and
`lineShiftIso`. -/
theorem twistShiftIsoTensor_hom_app_Q (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    {c : Chern l E X} (t : Twisting l E c) (P : CochainComplex (SpTowerShriek.S l E X) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology X)) (R := systemRing l E X) P) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := t.additive
    letI := t.limits
    letI := t.colimits
    (twistShiftIsoTensor l E b c t).hom.app (DerivedCategory.Q.obj P) =
      (mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2}
        (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
        t.equivalence.functor 2).hom.app P ≫
        DerivedCategory.Q.map ((twistShiftChainIso l E t).hom.app P) ≫
        (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ (b.calculus X).closed
          (b.calculus X).tensorModels (lineShiftComplex l E c) P (lineShiftComplex_isKFlat l E t)
            hP).hom ≫
        (b.calculus X).closed.tensor.map (Prod.mkHom (lineShiftIso l E c).hom (𝟙 _)) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.hasDerived.{u + 1, u, u + 1} _ (systemRing l E X)
  have e : twistShiftIsoTensor l E b c t =
      CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor.{u + 1, u + 1, u, u + 2}
        (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
        (b.calculus X).tensorModels (lineModule l E c) t.equivalence.functor
        (eqToIso t.forward ≪≫
          SheafOfModules.siteSheafTensorRightIso (systemRing l E X) (lineModule l E c)) 2
        (hF := t.additive) (hFl := t.limits) (hFc := t.colimits) :=
    congrArg (fun T ↦ CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor.{u + 1, u + 1, u,
      u + 2} (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X) T
        (lineModule l E c) t.equivalence.functor
        (eqToIso t.forward ≪≫
          SheafOfModules.siteSheafTensorRightIso (systemRing l E X) (lineModule l E c)) 2
        (hF := t.additive) (hFl := t.limits) (hFc := t.colimits))
      (CanonicalCoefficient.tensorModels_unique _ _ _ _ _)
  rw [e]
  exact CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor_hom_app_Q.{u + 1, u + 1, u,
    u + 2} (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
    (b.calculus X).tensorModels _ _
    (eqToIso t.forward ≪≫
      SheafOfModules.siteSheafTensorRightIso (systemRing l E X) (lineModule l E c)) 2 P hP
    (lineShiftComplex_isKFlat l E t) (hF := t.additive) (hFl := t.limits) (hFc := t.colimits)

/-- The Tate line of strict systems is flat. -/
theorem lineModule_isFlatOnSite {X : Scheme.{u}} {c : Chern l E X} (t : Twisting l E c) :
    SheafOfModules.IsFlatOnSite (J := coefficientSequenceTopology (Scheme.ProEt.topology X))
      (R := systemRing l E X) (lineModule l E c) := by
  let := t.limits
  let := t.colimits
  exact ⟨preservesFiniteLimits_of_natIso (eqToIso t.forward),
    preservesFiniteColimits_of_natIso (eqToIso t.forward)⟩

/-- The shifted Tate line of strict systems has flat terms. -/
theorem lineShiftComplex_flatTerms {X : Scheme.{u}} {c : Chern l E X} (t : Twisting l E c) :
    SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
      (lineShiftComplex l E c) := by
  intro p
  by_cases hp : p + 2 = 0
  · exact SheafOfModules.isFlatOnSite_of_iso _
      ((HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 (lineModule l E c) (p + 2) hp).symm ≪≫
        (CochainComplex.shiftFunctorObjXIso _ 2 p (p + 2) rfl).symm)
      (lineModule_isFlatOnSite l E t)
  · exact SheafOfModules.isFlatOnSite_of_isZero _
      ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ (p + 2) hp).of_iso
        (CochainComplex.shiftFunctorObjXIso _ 2 p (p + 2) rfl))

/-- The inverse of the twist-shift constraint on a K-flat complex `P`, after the identification
of the shifted Tate line and followed by the computation of the shifted twist on complexes, is
the inverse total-tensor model followed by the localization of the inverse of
`twistShiftChainIso`. -/
theorem twistShiftIsoTensor_inv_app_Q (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    {c : Chern l E X} (t : Twisting l E c) (P : CochainComplex (SpTowerShriek.S l E X) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology X)) (R := systemRing l E X) P) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := t.additive
    letI := t.limits
    letI := t.colimits
    (b.calculus X).closed.tensor.map (Prod.mkHom (lineShiftIso l E c).hom (𝟙 _)) ≫
        (twistShiftIsoTensor l E b c t).inv.app (DerivedCategory.Q.obj P) ≫
        (mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2}
          (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
          t.equivalence.functor 2).hom.app P =
      (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ (b.calculus X).closed
          (b.calculus X).tensorModels (lineShiftComplex l E c) P (lineShiftComplex_isKFlat l E t)
            hP).inv ≫
        DerivedCategory.Q.map ((twistShiftChainIso l E t).inv.app P) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := t.additive
  let := t.limits
  let := t.colimits
  rw [← cancel_epi ((mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2}
      (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
      t.equivalence.functor 2).hom.app P ≫
    DerivedCategory.Q.map ((twistShiftChainIso l E t).hom.app P) ≫
    (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ (b.calculus X).closed
      (b.calculus X).tensorModels (lineShiftComplex l E c) P (lineShiftComplex_isKFlat l E t)
        hP).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  rw [← reassoc_of% (twistShiftIsoTensor_hom_app_Q l E b t P hP), Iso.hom_inv_id_app_assoc]
  erw [CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- **Level `n` of the twist-shift constraint on K-flat models.** Let `P` be a K-flat complex of
strict systems with flat terms. At level `n`, through the total-tensor models of the level and
system tensor products, the tensor evaluation, `lineShiftIso` and the computation of the shifted
twist on complexes, the inverse of the twist-shift constraint is the localization of the
evaluation chain map of the tensor comparison followed by the level `n` evaluation of the inverse
of `twistShiftChainIso`. -/
theorem twistShiftIsoTensor_levelChain (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    {c : Chern l E X} (t : Twisting l E c) (n : ℕ) (P : CochainComplex (SpTowerShriek.S l E X) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology X)) (R := systemRing l E X) P)
    (hPf : SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X) P) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := t.additive
    letI := t.limits
    letI := t.colimits
    (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ ((b.calculus X).levelClosed n)
        ((b.calculus X).levelTensorModels n)
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj (lineShiftComplex l E c))
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P)
        (((b.calculus X).tensorEvaluationModel n).kflat _ (lineShiftComplex_isKFlat l E t)
          (lineShiftComplex_flatTerms l E t))
        (((b.calculus X).tensorEvaluationModel n).kflat _ hP hPf)).hom ≫
      ((b.calculus X).levelClosed n).tensor.map (Prod.mkHom
        ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app
          (lineShiftComplex l E c))
        ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app P)) ≫
      ((b.calculus X).tensorEvaluation n).inv.app
        (DerivedCategory.Q.obj (lineShiftComplex l E c), DerivedCategory.Q.obj P) ≫
      (SpTowerShriek.Ev l E X n).map
        ((b.calculus X).closed.tensor.map (Prod.mkHom (lineShiftIso l E c).hom (𝟙 _))) ≫
      (SpTowerShriek.Ev l E X n).map
        ((twistShiftIsoTensor l E b c t).inv.app (DerivedCategory.Q.obj P)) ≫
      (SpTowerShriek.Ev l E X n).map
        ((mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2}
          (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
          t.equivalence.functor 2).hom.app P) ≫
      (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).hom.app
        ((shiftFunctor _ (2 : ℤ)).obj
          ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P)) =
      DerivedCategory.Q.map
        (((b.calculus X).tensorEvaluationModel n).chain (lineShiftComplex l E c) P ≫
          ((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).map
            ((twistShiftChainIso l E t).inv.app P)) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := t.additive
  let := t.limits
  let := t.colimits
  have hK := congrArg (SpTowerShriek.Ev l E X n).map (twistShiftIsoTensor_inv_app_Q l E b t P hP)
  simp only [Functor.map_comp] at hK
  have hnat : (SpTowerShriek.Ev l E X n).map
      (DerivedCategory.Q.map ((twistShiftChainIso l E t).inv.app P)) ≫
        (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).hom.app
          ((shiftFunctor _ (2 : ℤ)).obj
            ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P)) =
      (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).hom.app
          ((SemilinearSections.totalTensor.{u + 1, u, u + 1} _ (systemRing l E X)).obj
            (lineShiftComplex l E c, P)) ≫
        DerivedCategory.Q.map (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).map
          ((twistShiftChainIso l E t).inv.app P)) :=
    (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).hom.naturality _
  rw [reassoc_of% hK, hnat, Functor.map_comp, ← ((b.calculus X).tensorEvaluationModel n).derived
      (lineShiftComplex l E c) P (lineShiftComplex_isKFlat l E t) hP
      (lineShiftComplex_flatTerms l E t) hPf]
  simp only [Category.assoc]

/-- The term of degree `-2` of the shifted Tate line is the Tate line. -/
def lineShiftDegreeIso {X : Scheme.{u}} (c : Chern l E X) :
    (lineShiftComplex l E c).X (-2) ≅ lineModule l E c :=
  CochainComplex.shiftFunctorObjXIso
      ((HomologicalComplex.single (SpTowerShriek.S l E X) (.up ℤ) 0).obj (lineModule l E c))
      2 (-2) 0 (by norm_num) ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 (lineModule l E c)

/-- The inverse of `twistShiftChainIso` sends the pure tensor of a section `x` of the Tate line in
degree `-2` and a section `y` of `P` in degree `k + 2` to the pure tensor `y ⊗ x` of the twist of
`P` in degree `k + 2`. -/
theorem twistShiftChainIso_inv_tensorSection {X : Scheme.{u}} {c : Chern l E X}
    (t : Twisting l E c) (P : CochainComplex (SpTowerShriek.S l E X) ℤ) (k : ℤ)
    (V : (ℕ × X.ProEt)ᵒᵖ) (x : (lineModule l E c).val.obj V) (y : (P.X (k + 2)).val.obj V) :
    (((twistShiftChainIso l E t).inv.app P).f k).val.app V
        ((SemilinearSections.tensorSummand.{u + 1, u, u + 1} _ (systemRing l E X)
          (lineShiftComplex l E c) P (-2) (k + 2) k (by omega)).val.app V
          (SemilinearSections.tensorSection.{u + 1, u, u + 1} _ (systemRing l E X)
            ((lineShiftComplex l E c).X (-2)) (P.X (k + 2)) V
            ((lineShiftDegreeIso l E c).inv.val.app V x) y)) =
      ((eqToIso t.forward).inv.app (P.X (k + 2))).val.app V
        (SpTowerClasses.pure l E c (P.X (k + 2)) V y x) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := t.additive
  refine (mapHomologicalComplexShiftChainIso_inv_tensorSection.{u + 1, u + 1, u}
    (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
    (lineModule l E c) t.equivalence.functor
    (eqToIso t.forward ≪≫
      SheafOfModules.siteSheafTensorRightIso (systemRing l E X) (lineModule l E c)) 2 k P
    V x y).trans ?_
  exact congrArg (fun z ↦ ((eqToIso t.forward).inv.app (P.X (k + 2))).val.app V z)
    (siteSheafTensorRightIso_inv_tensorSection.{u + 1, u + 1, u}
      (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X) _ _ V y x)

/-- **The level `n` twist-shift constraint.** If `ℓ` is invertible on `X`, the derived level `n`
Tate twist followed by the shift by two is the level `n` derived tensor product with the level `n`
Tate line shifted by two. -/
def levelTwistShiftIsoTensor (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) (c : Chern l E X) (n : ℕ) :
    letI := (levelTwist_exact l E hX c n).1
    letI := (levelTwist_exact l E hX c n).2.1
    letI := (levelTwist_exact l E hX c n).2.2
    (levelTwist l E c n).mapDerivedCategory ⋙ shiftFunctor _ (2 : ℤ) ≅
      (Functor.curry.obj ((b.calculus X).levelClosed n).tensor).obj
        (((DerivedCategory.singleFunctor _ 0).obj
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c)))⟦(2 : ℤ)⟧) :=
  letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  ((b.calculus X).levelTensorModels n).mapDerivedCategoryShiftIsoTensor _ _
    ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
    (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
      ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2
    (hF := (levelTwist_exact l E hX c n).1) (hFl := (levelTwist_exact l E hX c n).2.1)
    (hFc := (levelTwist_exact l E hX c n).2.2)

/-- If `ℓ` is invertible on `X`, the level `n` Tate line shifted by two is K-flat. -/
theorem levelLineShift_isKFlat {X : Scheme.{u}} (hX : IsUnit (l : Γ(X, ⊤))) (c : Chern l E X)
    (n : ℕ) :
    CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := Scheme.ProEt.topology X) (R := SpTowerShriek.B l E X n)
      (((HomologicalComplex.single (Scheme.proEtaleRingModules X (SpTowerShriek.B l E X n))
        (.up ℤ) 0).obj ((SpTowerShriek.ev l E X n).obj (lineModule l E c)))⟦(2 : ℤ)⟧) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SheafOfModules.isMonoidal_W_independentCoefficients (SpTowerShriek.B l E X n)
  let := SheafOfModules.monoidalCategory (SpTowerShriek.B l E X n)
  let e := SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
    ((SpTowerShriek.ev l E X n).obj (lineModule l E c))
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  let : PreservesFiniteLimits (tensorRight ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) :=
    preservesFiniteLimits_of_natIso e
  let : PreservesFiniteColimits
      (tensorRight ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) :=
    preservesFiniteColimits_of_natIso e
  exact isKFlatIndependentCoefficients_shift_single.{u + 1, u + 1, u} _ _ _ 2

/-- **The level `n` twist-shift constraint on K-flat complexes.** On a K-flat complex `Q` of level
`n` module sheaves, `levelTwistShiftIsoTensor` is the localization of the chain isomorphism
`mapHomologicalComplexShiftChainIso` for the level `n` twist, read through the total-tensor model
of the level `n` tensor product. -/
theorem levelTwistShiftIsoTensor_hom_app_Q (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) (c : Chern l E X) (n : ℕ)
    (Q : CochainComplex (Scheme.proEtaleRingModules X (SpTowerShriek.B l E X n)) ℤ)
    (hQ : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := Scheme.ProEt.topology X) (R := SpTowerShriek.B l E X n) Q) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := (levelTwist_exact l E hX c n).1
    letI := (levelTwist_exact l E hX c n).2.1
    letI := (levelTwist_exact l E hX c n).2.2
    (levelTwistShiftIsoTensor l E b hX c n).hom.app (DerivedCategory.Q.obj Q) =
      (mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n) (levelTwist l E c n) 2).hom.app Q ≫
        DerivedCategory.Q.map ((mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
          (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
          (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
            ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2).hom.app Q) ≫
        (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ ((b.calculus X).levelClosed n)
          ((b.calculus X).levelTensorModels n) _ Q (levelLineShift_isKFlat l E hX c n) hQ).hom ≫
        ((b.calculus X).levelClosed n).tensor.map (Prod.mkHom
          ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
            (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app
              ((SpTowerShriek.ev l E X n).obj (lineModule l E c))).symm).hom (𝟙 _)) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.hasDerived.{u + 1, u, u + 1} _ (SpTowerShriek.B l E X n)
  exact CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor_hom_app_Q.{u + 1, u + 1, u,
    u + 2} (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
    ((b.calculus X).levelTensorModels n) _ _ _ 2 Q hQ (levelLineShift_isKFlat l E hX c n)
    (hF := (levelTwist_exact l E hX c n).1) (hFl := (levelTwist_exact l E hX c n).2.1)
    (hFc := (levelTwist_exact l E hX c n).2.2)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
