/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistShiftLevels
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistPushLevels
import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorSection
import WeilConjectures.AlgebraicGeometry.System.SystemTensorReductionFormula
import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPureModel
import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelChainIdentity
import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelDerivedSquare
import Mathlib.CategoryTheory.Products.Bifunctor

/-!
# Levels of the twist-shift constraint on all objects

Let `ℓ` be invertible on `X`. We compute the level `n` evaluation of the twist-shift constraint
`twistShiftIsoTensor : T ⋙ [2] ≅ L[2] ⊗ -` of strict systems on every object of the derived
category: through the tensor evaluation, the shift compatibility of the level `n` evaluation, the
evaluation comparison `derivedTwistEvaluationIso` of the twists and the identification
`lineShiftEvaluationIso` of the shifted level `n` Tate line, it is the level `n` twist-shift
constraint `levelTwistShiftIsoTensor`.

On a K-flat complex `P` with flat terms, both sides are localizations of chain maps, read through
total-tensor models; the chain maps agree (`levelTwistShift_chain`), as checked on pure tensors
of level `n` sections. Every object is the localization of such a complex, and both sides are
natural, which gives the formula on all objects.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.lineShiftComplexEvaluationIso`: the level `n`
  evaluation of the shifted Tate line of strict systems is the shifted level `n` Tate line, as
  complexes.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.lineShiftEvaluationIso`: the same identification in
  the derived category.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistShift_chain`: the chain-level identity.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_twistShiftIsoTensor_hom_app_Q`: the level
  `n` formula on K-flat complexes with flat terms.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_twistShiftIsoTensor_hom_app`: the level `n`
  formula on all objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w w' c v r

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory

variable {A B B' E : Type*} [Category* A] [Category* B] [Category* B'] [Category* E] [Abelian A]
  [Abelian B] [Abelian B'] [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory B'] [HasDerivedCategory E]
  {F₁ : A ⥤ B} {F₂ : B ⥤ E} {G₁ : A ⥤ B'} {G₂ : B' ⥤ E}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]

/-- The shift by `n` of the inverse of the isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` induced by
`e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂`, on the localization `Q K` of a complex and read through the
factorizations `Functor.mapDerivedCategoryFactors` and the shift compatibilities, is the
localization of the shift of `e⁻¹` applied termwise. -/
lemma Functor.mapDerivedCategorySquareIso_inv_app_Q_obj_shift (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (n : ℤ)
    (K : CochainComplex A ℤ) :
    (DerivedCategory.Q.commShiftIso n).hom.app
        ((G₂.mapHomologicalComplex (.up ℤ)).obj ((G₁.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      (G₂.mapDerivedCategoryFactors.inv.app ((G₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
        G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.inv.app K) ≫
        (mapDerivedCategorySquareIso e).inv.app (DerivedCategory.Q.obj K))⟦n⟧' ≫
      (F₂.mapDerivedCategory.commShiftIso n).inv.app
        (F₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
      F₂.mapDerivedCategory.map ((F₁.mapDerivedCategoryFactors.hom.app K)⟦n⟧' ≫
        (DerivedCategory.Q.commShiftIso n).inv.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      F₂.mapDerivedCategoryFactors.hom.app (((F₁.mapHomologicalComplex (.up ℤ)).obj K)⟦n⟧) =
    DerivedCategory.Q.map (((NatTrans.mapHomologicalComplex e.inv (.up ℤ)).app K)⟦n⟧' ≫
      ((F₂.mapHomologicalComplex (.up ℤ)).commShiftIso n).inv.app
        ((F₁.mapHomologicalComplex (.up ℤ)).obj K)) := by
  have hsq := Functor.mapDerivedCategorySquareIso_hom_app_Q_obj_comp e K
  have hX : G₂.mapDerivedCategoryFactors.inv.app ((G₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
      G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.inv.app K) ≫
      (mapDerivedCategorySquareIso e).inv.app (DerivedCategory.Q.obj K) =
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.inv (.up ℤ)).app K) ≫
      F₂.mapDerivedCategoryFactors.inv.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.inv.app K) := by
    rw [← cancel_epi ((mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Q.obj K) ≫
      G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.hom.app K) ≫
      G₂.mapDerivedCategoryFactors.hom.app ((G₁.mapHomologicalComplex (.up ℤ)).obj K))]
    conv_lhs => simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]
    conv_rhs => rw [hsq]
    simp only [Category.assoc]
    rw [← DerivedCategory.Q.map_comp_assoc, ← NatTrans.comp_app,
      ← NatTrans.mapHomologicalComplex_comp, Iso.hom_inv_id, NatTrans.mapHomologicalComplex_id]
    simp only [Functor.comp_obj, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    simp
  have hF : (F₂.mapDerivedCategoryFactors.inv.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K))⟦n⟧' ≫
      (F₂.mapDerivedCategory.commShiftIso n).inv.app
        (DerivedCategory.Q.obj ((F₁.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      F₂.mapDerivedCategory.map
        ((DerivedCategory.Q.commShiftIso n).inv.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      F₂.mapDerivedCategoryFactors.hom.app (((F₁.mapHomologicalComplex (.up ℤ)).obj K)⟦n⟧) =
    (DerivedCategory.Q.commShiftIso n).inv.app
        ((F₂.mapHomologicalComplex (.up ℤ)).obj ((F₁.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      DerivedCategory.Q.map (((F₂.mapHomologicalComplex (.up ℤ)).commShiftIso n).inv.app
        ((F₁.mapHomologicalComplex (.up ℤ)).obj K)) := by
    rw [← cancel_epi ((F₂.mapDerivedCategoryFactors.hom.app
      ((F₁.mapHomologicalComplex (.up ℤ)).obj K))⟦n⟧'), ← Functor.map_comp_assoc,
      Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      NatTrans.shift_app F₂.mapDerivedCategoryFactors.hom n]
    simp [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_inv_app]
  rw [hX]
  have hc : F₂.mapDerivedCategory.map ((F₁.mapDerivedCategoryFactors.inv.app K)⟦n⟧') ≫
      F₂.mapDerivedCategory.map ((F₁.mapDerivedCategoryFactors.hom.app K)⟦n⟧') = 𝟙 _ := by
    simp [← Functor.map_comp]
  simp only [Functor.map_comp, Category.assoc]
  erw [Functor.commShiftIso_inv_naturality_assoc]
  rw [reassoc_of% hc, hF]
  erw [← Functor.commShiftIso_hom_naturality_assoc]
  erw [Iso.hom_inv_id_app_assoc]

/-- The comparison of the derived functor of `F` with shifted single complexes, through the
factorization `Functor.mapDerivedCategoryFactors`: for an object `X` and `n : ℤ`, the
identification `D(F)(X[n]) ≅ (F X)[n]` obtained from
`Functor.mapDerivedCategorySingleFunctor` is the localization of the termwise identification. -/
lemma Functor.mapDerivedCategoryFactors_inv_app_single_shift (X : B) (n : ℤ) :
    F₂.mapDerivedCategoryFactors.inv.app (((HomologicalComplex.single B (.up ℤ) 0).obj X)⟦n⟧) ≫
      F₂.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app
          ((HomologicalComplex.single B (.up ℤ) 0).obj X) ≫
        ((DerivedCategory.singleFunctorIsoCompQ B 0).inv.app X)⟦n⟧') ≫
      (F₂.mapDerivedCategory.commShiftIso n).hom.app ((DerivedCategory.singleFunctor B 0).obj X) ≫
      ((F₂.mapDerivedCategorySingleFunctor 0).hom.app X)⟦n⟧' =
    DerivedCategory.Q.map (((F₂.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app
          ((HomologicalComplex.single B (.up ℤ) 0).obj X) ≫
        ((HomologicalComplex.singleMapHomologicalComplex F₂ (.up ℤ) 0).hom.app X)⟦n⟧') ≫
      (DerivedCategory.Q.commShiftIso n).hom.app
        ((HomologicalComplex.single E (.up ℤ) 0).obj (F₂.obj X)) ≫
      ((DerivedCategory.singleFunctorIsoCompQ E 0).inv.app (F₂.obj X))⟦n⟧' := by
  have hF := NatTrans.shift_app_comm F₂.mapDerivedCategoryFactors.inv n
    ((HomologicalComplex.single B (.up ℤ) 0).obj X)
  simp only [Functor.commShiftIso_comp_hom_app] at hF
  have hS : F₂.mapDerivedCategoryFactors.inv.app ((HomologicalComplex.single B (.up ℤ) 0).obj X) ≫
      F₂.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ B 0).inv.app X) ≫
      (F₂.mapDerivedCategorySingleFunctor 0).hom.app X =
    DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex F₂ (.up ℤ) 0).hom.app X) ≫
      (DerivedCategory.singleFunctorIsoCompQ E 0).inv.app (F₂.obj X) := by
    simp [Functor.mapDerivedCategorySingleFunctor_hom_app]
  rw [Functor.map_comp, Category.assoc]
  erw [Functor.commShiftIso_hom_naturality_assoc]
  rw [← reassoc_of% hF]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc, hS]
  simp only [Functor.map_comp, Category.assoc]
  erw [Functor.commShiftIso_hom_naturality_assoc]

/-- Two families of morphisms `F.obj X ⟶ G.obj X` which are natural in `X` and agree on an object
agree on every isomorphic object. -/
theorem eq_of_iso_of_naturality {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (f g : ∀ X, F.obj X ⟶ G.obj X) (hf : ∀ {X Y : C} (u : X ⟶ Y), F.map u ≫ f Y = f X ≫ G.map u)
    (hg : ∀ {X Y : C} (u : X ⟶ Y), F.map u ≫ g Y = g X ≫ G.map u) {X Y : C} (i : X ≅ Y)
    (h : f X = g X) : f Y = g Y := by
  rw [← cancel_epi (F.map i.hom), hf, hg, h]


end CategoryTheory

namespace SheafOfModules

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The inverse of an isomorphism of sheaves of modules undoes it on sections. -/
@[simp]
theorem Iso.inv_val_app_hom_val_app {M N : SheafOfModules.{w'} R} (e : M ≅ N) (U : Cᵒᵖ)
    (x : M.val.obj U) : e.inv.val.app U (e.hom.val.app U x) = x := by
  rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
    Iso.hom_inv_id]
  rfl

/-- An isomorphism of sheaves of modules undoes its inverse on sections. -/
@[simp]
theorem Iso.hom_val_app_inv_val_app {M N : SheafOfModules.{w'} R} (e : M ≅ N) (U : Cᵒᵖ)
    (x : N.val.obj U) : e.hom.val.app U (e.inv.val.app U x) = x :=
  Iso.inv_val_app_hom_val_app e.symm U x

end SheafOfModules

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open SpTowerClasses WeilConjectures

attribute [local instance] SheafOfModules.isMonoidal_W_independentCoefficients
  SheafOfModules.monoidalCategory SheafOfModules.symmetricCategory
  SheafOfModules.preservesZeroMorphisms_curriedTensor_independentCoefficients
  SheafOfModules.preservesZeroMorphisms_curriedTensor_obj_independentCoefficients

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The level `n` Tate line shifted by two, as a complex. -/
abbrev levelLineShiftComplex {X : Scheme.{u}} (c : Chern l E X) (n : ℕ) :
    CochainComplex (Scheme.proEtaleRingModules X (SpTowerShriek.B l E X n)) ℤ :=
  ((HomologicalComplex.single (Scheme.proEtaleRingModules X (SpTowerShriek.B l E X n))
    (.up ℤ) 0).obj ((SpTowerShriek.ev l E X n).obj (lineModule l E c)))⟦(2 : ℤ)⟧

/-- The level `n` evaluation of the shifted Tate line of strict systems is the shifted level `n`
Tate line, as complexes. -/
def lineShiftComplexEvaluationIso {X : Scheme.{u}} (c : Chern l E X) (n : ℕ) :
    ((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj (lineShiftComplex l E c) ≅
      levelLineShiftComplex l E c n :=
  (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).app
      ((HomologicalComplex.single (SpTowerShriek.S l E X) (.up ℤ) 0).obj (lineModule l E c)) ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (SpTowerShriek.ev l E X n) (.up ℤ) 0).app
        (lineModule l E c))

/-- `lineShiftComplexEvaluationIso` in degree `-2`, through the identifications of the terms of
degree `-2` with the Tate lines. -/
theorem lineShiftComplexEvaluationIso_hom_f_comp_singleShiftXIso_hom
    {X : Scheme.{u}} (c : Chern l E X) (n : ℕ) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    (lineShiftComplexEvaluationIso l E c n).hom.f (-2) ≫
        (CochainComplex.singleShiftXIso ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) 2).hom =
      (SpTowerShriek.ev l E X n).map (lineShiftDegreeIso l E c).hom := by
  simp only [Int.reduceNeg, Functor.mapHomologicalComplex_obj_X, CochainComplex.shiftFunctor_obj_X',
    Int.reduceAdd, lineShiftComplexEvaluationIso, Functor.comp_obj, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, CochainComplex.shiftFunctor_map_f',
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id,
    Iso.refl_inv, Category.id_comp, CochainComplex.singleShiftXIso,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, Iso.trans_refl,
    Category.comp_id, lineShiftDegreeIso, Nat.succ_eq_add_one, Iso.refl_trans]
  exact ((SpTowerShriek.ev l E X n).map_id _).symm

/-- A tensor product of morphisms with an identity, followed by a whiskering, is the tensor product
of the composite with the identity. -/
theorem ordinaryTensorHom_id_comp_whiskerRight {C : Type (u + 1)} [Category.{u} C]
    [EssentiallySmall.{u + 1} C] (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{u + 1})
    {M M' M'' N : SemilinearSections.Mod.{u + 1, u, u + 1} J R} (f : M ⟶ M') (g : M' ⟶ M'') :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} J
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} J
    SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} J R f (𝟙 N) ≫ g ▷ N =
      SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} J R (f ≫ g) (𝟙 N) := by
  simp [SemilinearSections.ordinaryTensorHom]

/-- The inverse of `twistEvaluationIso` sends the level pure tensor `y ⊗ x` to the pure tensor
`y ⊗ x` of the twist of systems. -/
theorem twistEvaluationIso_inv_app_siteSheafTensorTmul {X : Scheme.{u}} {c : Chern l E X}
    (t : Twisting l E c) (n : ℕ) (M : SpTowerShriek.S l E X) (U : X.ProEtᵒᵖ)
    (y : M.val.obj (Opposite.op (n, U.unop)))
    (x : (lineModule l E c).val.obj (Opposite.op (n, U.unop))) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    ((twistEvaluationIso l E t n).inv.app M).val.app U
        (SheafOfModules.siteSheafTensorTmul ((SpTowerShriek.ev l E X n).obj M)
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) U y x) =
      ((eqToIso t.forward).inv.app M).val.app (Opposite.op (n, U.unop))
        (SpTowerClasses.pure l E c M (Opposite.op (n, U.unop)) y x) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  have h := SemilinearSections.evaluationSiteTensorIso_hom_tmul.{u + 1, u, u + 1}
    (Scheme.ProEt.topology X) (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) n
    (lineModule l E c) M U y x
  rw [← h]
  simp only [twistEvaluationIso, Iso.trans_inv, NatTrans.comp_app,
    SemilinearSections.evaluationSiteTensorRightIso, NatIso.ofComponents_inv_app,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  erw [SheafOfModules.Iso.inv_val_app_hom_val_app]
  rfl

/-- Level `n` evaluation of a morphism of systems acts on sections as the morphism at level
`n`. -/
theorem evaluation_map_val_app {X : Scheme.{u}} (n : ℕ) {M N : SpTowerShriek.S l E X}
    (g : M ⟶ N) (U : X.ProEtᵒᵖ) (z : M.val.obj (Opposite.op (n, U.unop))) :
    ((SpTowerShriek.ev l E X n).map g).val.app U z = g.val.app (Opposite.op (n, U.unop)) z :=
  rfl

/-- The level `n` map `ev_n A ⊗ ev_n M ⟶ ev_n (M ⊗ L)` given by a morphism `s : A ⟶ L` to the Tate
line, the braiding, the identification of the site tensor product and the inverse twist
evaluation sends the pure tensor `x ⊗ y` to the pure tensor `y ⊗ s x` of the twist of systems. -/
theorem twistEvaluationIso_inv_app_braiding_tensorSection {X : Scheme.{u}}
    {c : Chern l E X} (t : Twisting l E c) (n : ℕ) (A M : SpTowerShriek.S l E X)
    (s : A ⟶ lineModule l E c) (U : X.ProEtᵒᵖ) (x : ((SpTowerShriek.ev l E X n).obj A).val.obj U)
    (y : ((SpTowerShriek.ev l E X n).obj M).val.obj U) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    (SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n) ((SpTowerShriek.ev l E X n).map s)
        (𝟙 ((SpTowerShriek.ev l E X n).obj M)) ≫
      (β_ ((SpTowerShriek.ev l E X n).obj (lineModule l E c))
        ((SpTowerShriek.ev l E X n).obj M)).hom ≫
      (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c))).inv.app
        ((SpTowerShriek.ev l E X n).obj M) ≫
      (twistEvaluationIso l E t n).inv.app M).val.app U
        (SemilinearSections.tensorSection.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
          (SpTowerShriek.B l E X n) ((SpTowerShriek.ev l E X n).obj A)
          ((SpTowerShriek.ev l E X n).obj M) U x y) =
      ((eqToIso t.forward).inv.app M).val.app (Opposite.op (n, U.unop))
        (SpTowerClasses.pure l E c M (Opposite.op (n, U.unop)) y
          (((SpTowerShriek.ev l E X n).map s).val.app U x)) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  rw [SpTowerProjection.ordinaryTensorHom_tensorSection]
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app, ConcreteCategory.id_apply]
  rw [braiding_hom_tensorSection]
  have h := siteSheafTensorRightIso_inv_tensorSection.{u + 1, u + 1, u} (Scheme.ProEt.topology X)
    (SpTowerShriek.B l E X n) ((SpTowerShriek.ev l E X n).obj M)
    ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) U y
    (((SpTowerShriek.ev l E X n).map s).val.app U x)
  erw [h, twistEvaluationIso_inv_app_siteSheafTensorTmul l E t n M U y
    (((SpTowerShriek.ev l E X n).map s).val.app U x)]

/-- The left side of the chain-level twist-shift identity on the summand of degree `(-2, k + 2)`,
as a morphism out of the ordinary tensor product. -/
theorem levelTwistShift_chain_summand_left {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ)
    (P : CochainComplex (SpTowerShriek.S l E X) ℤ) (k : ℤ) (h : -2 + (k + 2) = k) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := t.additive
    letI := (levelTwist_exact l E hX c n).1
    SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n)
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj (lineShiftComplex l E c))
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) (-2) (k + 2) k h ≫
      ((SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n)).map
        (Prod.mkHom (lineShiftComplexEvaluationIso l E c n).hom (𝟙 _)) ≫
      (mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
        (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
        (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2).inv.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((NatTrans.mapHomologicalComplex (twistEvaluationIso l E t n).inv (.up ℤ)).app P)⟦(2 : ℤ)⟧' ≫
      (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).inv.app
        ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P)).f k =
    SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n) ((SpTowerShriek.ev l E X n).map (lineShiftDegreeIso l E c).hom)
        (𝟙 ((SpTowerShriek.ev l E X n).obj (P.X (k + 2)))) ≫
      (β_ ((SpTowerShriek.ev l E X n).obj (lineModule l E c))
        ((SpTowerShriek.ev l E X n).obj (P.X (k + 2)))).hom ≫
      (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c))).inv.app
        ((SpTowerShriek.ev l E X n).obj (P.X (k + 2))) ≫
      (twistEvaluationIso l E t n).inv.app (P.X (k + 2)) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := t.additive
  let := (levelTwist_exact l E hX c n).1
  have hA := SpTowerProjection.tensorSummand_totalTensor_map_f _ _
    (lineShiftComplexEvaluationIso l E c n).hom
    (𝟙 (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P)) (-2) (k + 2) k h
  have hB := ιMapBifunctor_mapHomologicalComplexShiftChainIso_inv_app_f.{u + 1, u + 1, u}
    (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
    ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
    (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
      ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2 k
    (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P)
  simp only [HomologicalComplex.comp_f]
  rw [reassoc_of% hA]
  erw [reassoc_of% hB]
  simp only [HomologicalComplex.id_f, Functor.mapHomologicalComplex_commShiftIso_inv_app_f,
    CochainComplex.shiftFunctor_map_f', NatTrans.mapHomologicalComplex_app_f]
  rw [reassoc_of% ordinaryTensorHom_id_comp_whiskerRight,
    lineShiftComplexEvaluationIso_hom_f_comp_singleShiftXIso_hom]
  erw [Category.comp_id]
  rfl

/-- The chain-level twist-shift identity on the summand of degree `(-2, k + 2)`. -/
theorem levelTwistShift_chain_summand (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ)
    (P : CochainComplex (SpTowerShriek.S l E X) ℤ) (k : ℤ) (h : -2 + (k + 2) = k) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := t.additive
    letI := (levelTwist_exact l E hX c n).1
    SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n)
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj (lineShiftComplex l E c))
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) (-2) (k + 2) k h ≫
      ((SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n)).map
        (Prod.mkHom (lineShiftComplexEvaluationIso l E c n).hom (𝟙 _)) ≫
      (mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
        (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
        (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2).inv.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((NatTrans.mapHomologicalComplex (twistEvaluationIso l E t n).inv (.up ℤ)).app P)⟦(2 : ℤ)⟧' ≫
      (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).inv.app
        ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P)).f k =
    SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n)
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj (lineShiftComplex l E c))
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) (-2) (k + 2) k h ≫
      (((b.calculus X).tensorEvaluationModel n).chain (lineShiftComplex l E c) P ≫
        ((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).map
          ((twistShiftChainIso l E t).inv.app P)).f k := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := t.additive
  let := (levelTwist_exact l E hX c n).1
  refine (levelTwistShift_chain_summand_left l E hX t n P k h).trans
    (SpTowerProjection.ordinaryTensor_hom_ext _ _ _ _ _ (fun U x y ↦ ?_))
  obtain ⟨x, rfl⟩ : ∃ x' : (lineModule l E c).val.obj (Opposite.op (n, U.unop)),
      (lineShiftDegreeIso l E c).inv.val.app _ x' = x :=
    ⟨(lineShiftDegreeIso l E c).hom.val.app _ x, SheafOfModules.Iso.inv_val_app_hom_val_app _ _ _⟩
  conv_rhs => rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  erw [SemilinearSections.TensorComparisonModel.chain_comp_map_tensorSummand_tensorSection
      _ _ _ n ((b.calculus X).tensorEvaluationModel n)
      ((b.calculus X).tensorEvaluationModel_ordinary n) (lineShiftComplex l E c) P _
      ((twistShiftChainIso l E t).inv.app P) (-2) (k + 2) k h U
      ((lineShiftDegreeIso l E c).inv.val.app _ x) y,
    twistShiftChainIso_inv_tensorSection l E t P k _ x y]
  rw [twistEvaluationIso_inv_app_braiding_tensorSection, evaluation_map_val_app]
  have hx := SheafOfModules.Iso.hom_val_app_inv_val_app (lineShiftDegreeIso l E c)
    (Opposite.op (n, U.unop)) x
  rw [hx]

/-- **The chain-level twist-shift identity.** The level `n` evaluation of the inverse of
`twistShiftChainIso` agrees, through the evaluation chain map of the tensor comparison, with the
inverse of the level `n` chain isomorphism `mapHomologicalComplexShiftChainIso` and the termwise
evaluation of the twist. -/
theorem levelTwistShift_chain (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ)
    (P : CochainComplex (SpTowerShriek.S l E X) ℤ) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := t.additive
    letI := (levelTwist_exact l E hX c n).1
    (SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n)).map
        (Prod.mkHom (lineShiftComplexEvaluationIso l E c n).hom (𝟙 _)) ≫
      (mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
        (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
        (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2).inv.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((NatTrans.mapHomologicalComplex (twistEvaluationIso l E t n).inv (.up ℤ)).app P)⟦(2 : ℤ)⟧' ≫
      (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).inv.app
        ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P) =
      ((b.calculus X).tensorEvaluationModel n).chain (lineShiftComplex l E c) P ≫
        ((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).map
          ((twistShiftChainIso l E t).inv.app P) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := t.additive
  let := (levelTwist_exact l E hX c n).1
  ext k : 1
  refine HomologicalComplex.mapBifunctor.hom_ext (fun p q hpq ↦ ?_)
  by_cases hp : p = -2
  · subst hp
    obtain rfl : q = k + 2 := by simp at hpq; omega
    exact levelTwistShift_chain_summand l E b hX t n P k hpq
  · refine IsZero.eq_of_src ?_ _ _
    have hZ : IsZero ((((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj
        (lineShiftComplex l E c)).X p) :=
      Functor.map_isZero (SpTowerShriek.ev l E X n)
        ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (lineModule l E c) (p + 2)
        (by omega)).of_iso (CochainComplex.shiftFunctorObjXIso _ 2 p (p + 2) rfl))
    exact (Functor.map_isZero (MonoidalCategory.curriedTensor _) hZ).obj _

/-- The shift compatibilities of the level `n` evaluation and of the twists, on the localization of
a complex `P` of strict systems: they are the localization of the termwise comparison of the
twists and the evaluation. -/
theorem levelTwistShift_tail {X : Scheme.{u}} (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X}
    (t : Twisting l E c) (n : ℕ) (P : CochainComplex (SpTowerShriek.S l E X) ℤ) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.hasDerived.{u + 1, u, u + 1} _ (systemRing l E X)
    letI := SemilinearSections.hasDerived.{u + 1, u, u + 1} _ (SpTowerShriek.B l E X n)
    letI := t.additive
    letI := t.limits
    letI := t.colimits
    letI := (levelTwist_exact l E hX c n).1
    letI := (levelTwist_exact l E hX c n).2.1
    letI := (levelTwist_exact l E hX c n).2.2
    (mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n) (levelTwist l E c n) 2).inv.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((levelTwist l E c n).mapDerivedCategory.map
          ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app P) ≫
        (derivedTwistEvaluationIso l E hX t n).inv.app (DerivedCategory.Q.obj P))⟦(2 : ℤ)⟧' ≫
      ((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).inv.app
        ((t.T l E).obj (DerivedCategory.Q.obj P)) ≫
      (SpTowerShriek.Ev l E X n).map
        ((mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2}
          (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
          t.equivalence.functor 2).hom.app P) ≫
      (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).hom.app
        ((shiftFunctor _ (2 : ℤ)).obj
          ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P)) =
    DerivedCategory.Q.map
      (((NatTrans.mapHomologicalComplex (twistEvaluationIso l E t n).inv (.up ℤ)).app P)⟦(2 : ℤ)⟧' ≫
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).inv.app
          ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P)) := by
  let := (levelTwist_exact l E hX c n).1
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  have h := Functor.mapDerivedCategorySquareIso_inv_app_Q_obj_shift (twistEvaluationIso l E t n)
    2 P
  simp only [mapDerivedCategoryShiftFactors, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
    Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  exact h

/-- The inverse of the level `n` twist-shift constraint on the level `n` evaluation of a K-flat
complex `P` of strict systems with flat terms, read through the total-tensor model. -/
theorem levelTwistShiftIsoTensor_inv_app_ev_Q (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) (c : Chern l E X) (n : ℕ)
    (P : CochainComplex (SpTowerShriek.S l E X) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology X)) (R := systemRing l E X) P)
    (hPf : SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X) P) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := (levelTwist_exact l E hX c n).1
    letI := (levelTwist_exact l E hX c n).2.1
    letI := (levelTwist_exact l E hX c n).2.2
    (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ ((b.calculus X).levelClosed n)
        ((b.calculus X).levelTensorModels n) _
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P)
        (levelLineShift_isKFlat l E hX c n)
        (((b.calculus X).tensorEvaluationModel n).kflat _ hP hPf)).hom ≫
      ((b.calculus X).levelClosed n).tensor.map (Prod.mkHom
        ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
          (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app
            ((SpTowerShriek.ev l E X n).obj (lineModule l E c))).symm).hom
        ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app P)) ≫
      (levelTwistShiftIsoTensor l E b hX c n).inv.app
        ((SpTowerShriek.Ev l E X n).obj (DerivedCategory.Q.obj P)) =
    DerivedCategory.Q.map ((mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
        (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
        (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2).inv.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P)) ≫
      (mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n) (levelTwist l E c n) 2).inv.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((levelTwist l E c n).mapDerivedCategory.map
        ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app P))⟦(2 : ℤ)⟧' := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := (levelTwist_exact l E hX c n).1
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  have hQ := levelTwistShiftIsoTensor_hom_app_Q l E b hX c n
    (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P)
    (((b.calculus X).tensorEvaluationModel n).kflat _ hP hPf)
  have hn := (levelTwistShiftIsoTensor l E b hX c n).inv.naturality
    ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app P)
  simp only [Functor.curry_obj_obj_map, Functor.comp_map, Functor.comp_obj] at hn
  rw [← Bifunctor.diagonal', Category.assoc, hn]
  rw [← cancel_epi ((mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2}
      (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n) (levelTwist l E c n) 2).hom.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) ≫
      DerivedCategory.Q.map ((mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
        (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
        (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2).hom.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P)))]
  simp only [Category.assoc]
  rw [← reassoc_of% hQ, Iso.hom_inv_id_app_assoc, ← DerivedCategory.Q.map_comp_assoc,
    Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]

/-- The level `n` evaluation of the shifted Tate line is the shifted level `n` Tate line. -/
def lineShiftEvaluationIso {X : Scheme.{u}} (c : Chern l E X) (n : ℕ) :
    ((DerivedCategory.singleFunctor _ 0).obj
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c)))⟦(2 : ℤ)⟧ ≅
      (SpTowerShriek.Ev l E X n).obj ((line l E c)⟦(2 : ℤ)⟧) :=
  (shiftFunctor _ (2 : ℤ)).mapIso
      (((SpTowerShriek.ev l E X n).mapDerivedCategorySingleFunctor 0).app
        (lineModule l E c)).symm ≪≫
    (((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).app (line l E c)).symm

/-- The identifications of the level `n` evaluation of the shifted Tate line: through the
factorization `Functor.mapDerivedCategoryFactors`, `lineShiftIso` and `lineShiftEvaluationIso`
correspond to the localization of `lineShiftComplexEvaluationIso`. -/
theorem mapDerivedCategoryFactors_inv_app_lineShiftComplex {X : Scheme.{u}} (c : Chern l E X)
    (n : ℕ) :
    (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app
        (lineShiftComplex l E c) ≫
      (SpTowerShriek.Ev l E X n).map (lineShiftIso l E c).hom ≫
      (lineShiftEvaluationIso l E c n).inv =
    DerivedCategory.Q.map (lineShiftComplexEvaluationIso l E c n).hom ≫
      ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c))).symm).hom := by
  have h := Functor.mapDerivedCategoryFactors_inv_app_single_shift (F₂ := SpTowerShriek.ev l E X n)
    (lineModule l E c) 2
  simp only [lineShiftIso, lineShiftEvaluationIso, lineShiftComplexEvaluationIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.mapIso_inv] at h ⊢
  exact h

/-- **The level `n` twist-shift identity on K-flat models.** Let `P` be a K-flat complex of
strict systems with flat terms. Through the total-tensor model of the level tensor product, the
tensor evaluation and the computation of the shifted twist on complexes, the composite of the
inverse level `n` twist-shift constraint with the evaluation comparisons of the twists and the
shift is the localization of the chain map of `levelTwistShift_chain`. -/
theorem levelTwistShiftIsoTensor_inv_levelChain (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ)
    (P : CochainComplex (SpTowerShriek.S l E X) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology X)) (R := systemRing l E X) P)
    (hPf : SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X) P) :
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X))
    letI := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
    letI := t.additive
    letI := t.limits
    letI := t.colimits
    letI := (levelTwist_exact l E hX c n).1
    letI := (levelTwist_exact l E hX c n).2.1
    letI := (levelTwist_exact l E hX c n).2.2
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
      ((b.calculus X).tensorEvaluation n).hom.app
        ((line l E c)⟦(2 : ℤ)⟧, DerivedCategory.Q.obj P) ≫
      ((b.calculus X).levelClosed n).tensor.map
        (Prod.mkHom (lineShiftEvaluationIso l E c n).inv (𝟙 _)) ≫
      (levelTwistShiftIsoTensor l E b hX c n).inv.app
        ((SpTowerShriek.Ev l E X n).obj (DerivedCategory.Q.obj P)) ≫
      ((derivedTwistEvaluationIso l E hX t n).inv.app (DerivedCategory.Q.obj P))⟦(2 : ℤ)⟧' ≫
      ((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).inv.app
        ((t.T l E).obj (DerivedCategory.Q.obj P)) ≫
      (SpTowerShriek.Ev l E X n).map
        ((mapDerivedCategoryShiftFactors.{u + 1, u + 1, u, u + 2}
          (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X)
          t.equivalence.functor 2).hom.app P) ≫
      (Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).hom.app
        ((shiftFunctor _ (2 : ℤ)).obj
          ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P)) =
    DerivedCategory.Q.map
      ((SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
        (SpTowerShriek.B l E X n)).map
        (Prod.mkHom (lineShiftComplexEvaluationIso l E c n).hom (𝟙 _)) ≫
      (mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u}
        (Scheme.ProEt.topology X) (SpTowerShriek.B l E X n)
        ((SpTowerShriek.ev l E X n).obj (lineModule l E c)) (levelTwist l E c n)
        (SheafOfModules.siteSheafTensorRightIso (SpTowerShriek.B l E X n)
          ((SpTowerShriek.ev l E X n).obj (lineModule l E c))) 2).inv.app
        (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((NatTrans.mapHomologicalComplex (twistEvaluationIso l E t n).inv (.up ℤ)).app P)⟦(2 : ℤ)⟧' ≫
      (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).inv.app
        ((t.equivalence.functor.mapHomologicalComplex (.up ℤ)).obj P)) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := t.additive
  let := t.limits
  let := t.colimits
  let := (levelTwist_exact l E hX c n).1
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  have hn := ((b.calculus X).tensorEvaluation n).hom.naturality
    (Prod.mkHom (lineShiftIso l E c).hom (𝟙 (DerivedCategory.Q.obj P)))
  simp only [Functor.comp_map, Functor.prod_map] at hn
  have hprod : (Prod.mkHom
        ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app
          (lineShiftComplex l E c))
        ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app P) ≫
      Prod.mkHom ((SpTowerShriek.Ev l E X n).map (lineShiftIso l E c).hom)
        ((SpTowerShriek.Ev l E X n).map (𝟙 (DerivedCategory.Q.obj P)))) ≫
      Prod.mkHom (lineShiftEvaluationIso l E c n).inv
        (𝟙 ((SpTowerShriek.Ev l E X n).obj (DerivedCategory.Q.obj P))) =
    Prod.mkHom (DerivedCategory.Q.map (lineShiftComplexEvaluationIso l E c n).hom)
        (𝟙 (DerivedCategory.Q.obj (((SpTowerShriek.ev l E X n).mapHomologicalComplex
          (.up ℤ)).obj P))) ≫
      Prod.mkHom ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
          (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app
            ((SpTowerShriek.ev l E X n).obj (lineModule l E c))).symm).hom
        ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app P) := by
    refine Prod.ext ?_ ?_
    · simp only [prod_comp, Category.assoc]
      exact mapDerivedCategoryFactors_inv_app_lineShiftComplex l E c n
    · simp
  rw [reassoc_of% hn, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, hprod, Functor.map_comp_assoc]
  have hnat := SemilinearSections.tensorModelIso_naturality _ _ ((b.calculus X).levelClosed n)
    ((b.calculus X).levelTensorModels n) _ _ _ _
    (((b.calculus X).tensorEvaluationModel n).kflat _ (lineShiftComplex_isKFlat l E t)
      (lineShiftComplex_flatTerms l E t)) (levelLineShift_isKFlat l E hX c n)
    (((b.calculus X).tensorEvaluationModel n).kflat _ hP hPf)
    (((b.calculus X).tensorEvaluationModel n).kflat _ hP hPf)
    (lineShiftComplexEvaluationIso l E c n).hom
    (𝟙 (((SpTowerShriek.ev l E X n).mapHomologicalComplex (.up ℤ)).obj P))
  rw [CategoryTheory.Functor.map_id] at hnat
  rw [← reassoc_of% hnat,
    reassoc_of% (levelTwistShiftIsoTensor_inv_app_ev_Q l E b hX c n P hP hPf)]
  rw [← (shiftFunctor _ (2 : ℤ)).map_comp_assoc, levelTwistShift_tail l E hX t n P]
  simp only [Functor.map_comp]

/-- Every object of the derived category of strict systems is the localization of a K-flat
complex with flat terms. -/
theorem exists_isKFlat_flatTerms_iso {X : Scheme.{u}} (N : SpTowerShriek.D l E X) :
    ∃ P : CochainComplex (SpTowerShriek.S l E X) ℤ,
      CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := coefficientSequenceTopology (Scheme.ProEt.topology X)) (R := systemRing l E X) P ∧
      SemilinearSections.flatTerms.{u + 1, u, u + 1}
        (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X) P ∧
      Nonempty (DerivedCategory.Q.obj P ≅ N) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  obtain ⟨K, f, hK, hflat, hf, -⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients (DerivedCategory.Q.objPreimage N)
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := f)).2 hf
  exact ⟨K, hK, fun i ↦ (exactFunctor _ _).prop_of_iso
    (SheafOfModules.siteSheafTensorRightIso _ (K.X i)).symm (hflat i),
    ⟨asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso N⟩⟩

/-- **Level `n` of the twist-shift constraint on K-flat models.** The level `n` formula
`ev_map_twistShiftIsoTensor_hom_app` on the localization of a K-flat complex with flat terms. -/
theorem ev_map_twistShiftIsoTensor_hom_app_Q (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ)
    (P : CochainComplex (SpTowerShriek.S l E X) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology X)) (R := systemRing l E X) P)
    (hPf : SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology X)) (systemRing l E X) P) :
    letI := (levelTwist_exact l E hX c n).1
    letI := (levelTwist_exact l E hX c n).2.1
    letI := (levelTwist_exact l E hX c n).2.2
    (SpTowerShriek.Ev l E X n).map
        ((twistShiftIsoTensor l E b c t).hom.app (DerivedCategory.Q.obj P)) ≫
        ((b.calculus X).tensorEvaluation n).hom.app
          ((line l E c)⟦(2 : ℤ)⟧, DerivedCategory.Q.obj P) =
      ((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).hom.app
          ((t.T l E).obj (DerivedCategory.Q.obj P)) ≫
        ((derivedTwistEvaluationIso l E hX t n).hom.app (DerivedCategory.Q.obj P))⟦(2 : ℤ)⟧' ≫
        (levelTwistShiftIsoTensor l E b hX c n).hom.app
          ((SpTowerShriek.Ev l E X n).obj (DerivedCategory.Q.obj P)) ≫
        ((b.calculus X).levelClosed n).tensor.map
          (Prod.mkHom (lineShiftEvaluationIso l E c n).hom (𝟙 _)) := by
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (coefficientSequenceTopology (Scheme.ProEt.topology X))
  let := SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := SemilinearSections.locallyBijective.{u + 1, u, u + 1} (Scheme.ProEt.topology X)
  let := t.additive
  let := t.limits
  let := t.colimits
  let := (levelTwist_exact l E hX c n).1
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  have h := ((twistShiftIsoTensor_levelChain l E b t n P hP hPf).trans
    (congrArg DerivedCategory.Q.map (levelTwistShift_chain l E b hX t n P).symm)).trans
    (levelTwistShiftIsoTensor_inv_levelChain l E b hX t n P hP hPf).symm
  have : IsIso (Prod.mkHom
      ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app
        (lineShiftComplex l E c))
      ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E X n)).inv.app P)) :=
    (isIso_prod_iff _ _).mpr ⟨inferInstance, inferInstance⟩
  have : IsIso (Prod.mkHom (lineShiftIso l E c).hom (𝟙 (DerivedCategory.Q.obj P))) :=
    (isIso_prod_iff _ _).mpr ⟨inferInstance, inferInstance⟩
  replace h := (cancel_epi _).1 ((cancel_epi _).1 ((cancel_epi _).1 ((cancel_epi _).1 h)))
  simp only [← Category.assoc] at h
  replace h := (cancel_mono _).1 ((cancel_mono _).1 h)
  simp only [Category.assoc] at h
  rw [← cancel_epi ((SpTowerShriek.Ev l E X n).map
    ((twistShiftIsoTensor l E b c t).inv.app (DerivedCategory.Q.obj P))), ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, h]
  simp only [Functor.curry_obj_obj_obj, Functor.comp_obj, Functor.prod_obj, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_map_assoc]
  rw [← Functor.map_comp, prod_comp]
  simp

/-- **Level `n` of the twist-shift constraint.** If `ℓ` is invertible on `X`, the level `n`
evaluation of the twist-shift constraint `twistShiftIsoTensor : T ⋙ [2] ≅ L[2] ⊗ -` of strict
systems is the level `n` constraint `levelTwistShiftIsoTensor`, through the tensor evaluation, the
shift compatibility of the evaluation, the evaluation comparison `derivedTwistEvaluationIso` of the
twists and the identification `lineShiftEvaluationIso` of the level `n` Tate line. -/
theorem ev_map_twistShiftIsoTensor_hom_app (b : SpTowerShriek.Base l E) {X : Scheme.{u}}
    (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ)
    (N : SpTowerShriek.D l E X) :
    letI := (levelTwist_exact l E hX c n).1
    letI := (levelTwist_exact l E hX c n).2.1
    letI := (levelTwist_exact l E hX c n).2.2
    (SpTowerShriek.Ev l E X n).map ((twistShiftIsoTensor l E b c t).hom.app N) ≫
        ((b.calculus X).tensorEvaluation n).hom.app ((line l E c)⟦(2 : ℤ)⟧, N) =
      ((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).hom.app ((t.T l E).obj N) ≫
        ((derivedTwistEvaluationIso l E hX t n).hom.app N)⟦(2 : ℤ)⟧' ≫
        (levelTwistShiftIsoTensor l E b hX c n).hom.app ((SpTowerShriek.Ev l E X n).obj N) ≫
        ((b.calculus X).levelClosed n).tensor.map
          (Prod.mkHom (lineShiftEvaluationIso l E c n).hom (𝟙 _)) := by
  let := (levelTwist_exact l E hX c n).1
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  obtain ⟨P, hP, hPf, ⟨i⟩⟩ := exists_isKFlat_flatTerms_iso l E N
  refine eq_of_iso_of_naturality (F := t.T l E ⋙ shiftFunctor _ (2 : ℤ) ⋙ SpTowerShriek.Ev l E X n)
    (G := SpTowerShriek.Ev l E X n ⋙ (Functor.curry.obj ((b.calculus X).levelClosed n).tensor).obj
      ((SpTowerShriek.Ev l E X n).obj ((line l E c)⟦(2 : ℤ)⟧)))
    (fun N ↦ (SpTowerShriek.Ev l E X n).map ((twistShiftIsoTensor l E b c t).hom.app N) ≫
      ((b.calculus X).tensorEvaluation n).hom.app ((line l E c)⟦(2 : ℤ)⟧, N))
    (fun N ↦ ((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).hom.app ((t.T l E).obj N) ≫
      ((derivedTwistEvaluationIso l E hX t n).hom.app N)⟦(2 : ℤ)⟧' ≫
      (levelTwistShiftIsoTensor l E b hX c n).hom.app ((SpTowerShriek.Ev l E X n).obj N) ≫
      ((b.calculus X).levelClosed n).tensor.map
        (Prod.mkHom (lineShiftEvaluationIso l E c n).hom (𝟙 _)))
    (fun u ↦ ?_) (fun u ↦ ?_) i (ev_map_twistShiftIsoTensor_hom_app_Q l E b hX t n P hP hPf)
  · have h1 := (twistShiftIsoTensor l E b c t).hom.naturality u
    have h2 := ((b.calculus X).tensorEvaluation n).hom.naturality
      (Prod.mkHom (𝟙 ((line l E c)⟦(2 : ℤ)⟧)) u)
    simp only [Functor.comp_map, Functor.curry_obj_obj_map, Functor.prod_map] at h1 h2 ⊢
    rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc]
    erw [h2]
    rw [CategoryTheory.Functor.map_id, Category.assoc]
    rfl
  · have h1 := ((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).hom.naturality ((t.T l E).map u)
    have h2 := congrArg (fun f ↦ f⟦(2 : ℤ)⟧')
      ((derivedTwistEvaluationIso l E hX t n).hom.naturality u)
    have h3 := (levelTwistShiftIsoTensor l E b hX c n).hom.naturality
      ((SpTowerShriek.Ev l E X n).map u)
    simp only [Functor.comp_map, Functor.curry_obj_obj_map, Functor.map_comp] at h1 h2 h3 ⊢
    erw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
    rw [Bifunctor.diagonal, ← Bifunctor.diagonal']
    simp only [Category.assoc]

end AlgebraicGeometry.ProEtale.SpTowerCalculus
