/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerEtaleExtension
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleLowerShriekCompactification
public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.SmoothPurityStrictCompactificationComparisonData
import all WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearOrdinaryExtensionSystem
import all WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearOrdinaryDirectSystem

/-!
# Levels of the étale extension of coefficient towers

For an étale morphism `e : X ⟶ Y`, `isRightAdjoint_etalePullback` obtains an exact left
adjoint of the inverse image of strict systems from the levelwise finite étale extensions.
This file makes that left adjoint and its adjunctions explicit, computes their levels, and
compares them with the weakly étale extension by zero in fixed-scalar coordinates.

## Main definitions and results

* `etaleSystemExtension`, `etaleSystemAdjunction`: the étale extension `e_{!,•}` of strict
  systems and the ordinary adjunction `e_{!,•} ⊣ e^*`, with levels
  `etaleSystemExtensionEvaluationIso` and level formulas for transposes, units and counits
  (`etaleSystemAdjunction_homEquiv_symm_evaluation`, `etaleSystemAdjunction_counit_evaluation`,
  `etaleSystemAdjunction_unit_evaluation`).
* `etaleDerivedAdjunction`: the localized adjunction on derived tower categories, and
  `etaleOperation`, the resulting `EtaleOperation`.
* `etaleDerivedAdjunction_homEquiv_symm_evaluation`: the level-`n` evaluation of a transpose
  under `e_{!,•} ⊣ e^*` is the transpose under the derived finite étale adjunction.
* `finiteEtaleAdjunction_eq`: the finite étale adjunction is the weakly étale adjunction
  `e_! ⊣ e^*` transported along the realization equivalences;
  `finiteEtaleDerivedAdjunction_homEquiv_symm_coordinates` is its derived form against
  `ProEtale.derivedWeaklyEtaleLowerShriekAdjunction`.
* `etaleDerivedAdjunction_homEquiv_symm_coordinates`: the level-`n` evaluation of a transpose
  under `e_{!,•} ⊣ e^*` is the conjugate, by the fixed-scalar realizations, of the transpose under
  `ProEtale.derivedWeaklyEtaleLowerShriekAdjunction`.

The general input is `CategoryTheory.Adjunction.onDerivedCategory_homEquiv_symm_square`:
exact functors intertwining two adjunctions of exact functors compatibly with the counits
intertwine the localized termwise adjunctions.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace CategoryTheory

namespace Functor

variable {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']
  [Abelian A] [Abelian B] [Abelian A'] [Abelian B'] [HasDerivedCategory A]
  [HasDerivedCategory B] [HasDerivedCategory A'] [HasDerivedCategory B']
  {F₁ : A ⥤ B} {F₂ : B ⥤ B'} {G₁ : A ⥤ A'} {G₂ : A' ⥤ B'}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]

/-- The termwise morphism of complexes `F₂ F₁ K ⟶ G₂ G₁ K` of an isomorphism
`F₁ ⋙ F₂ ≅ G₁ ⋙ G₂`. -/
abbrev mapHomologicalComplexSquare (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) :
    F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ F₂.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      G₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G₂.mapHomologicalComplex (ComplexShape.up ℤ) :=
  mapHomologicalComplexCompIso (Iso.refl _) _ ≪≫ NatIso.mapHomologicalComplex e _ ≪≫
    (mapHomologicalComplexCompIso (Iso.refl _) _).symm

/-- On the image of a complex, the isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` induced by
`e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` is the image of the termwise isomorphism. -/
@[reassoc]
lemma mapDerivedCategorySquareIso_hom_app_Q (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
    (K : CochainComplex A ℤ) :
    (mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Q.obj K) ≫
        G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.hom.app K) ≫
        G₂.mapDerivedCategoryFactors.hom.app ((G₁.mapHomologicalComplex _).obj K) =
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.hom.app K) ≫
        F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex _).obj K) ≫
        DerivedCategory.Q.map ((mapHomologicalComplexSquare e).hom.app K) := by
  have hG : (mapDerivedCategoryCompIso G₁ G₂).inv.app (DerivedCategory.Q.obj K) ≫
      G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.hom.app K) ≫
      G₂.mapDerivedCategoryFactors.hom.app ((G₁.mapHomologicalComplex _).obj K) =
      (G₁ ⋙ G₂).mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map
        ((mapHomologicalComplexCompIso (Iso.refl (G₁ ⋙ G₂)) (ComplexShape.up ℤ)).inv.app K) := by
    rw [← mapDerivedCategoryCompIso_fac G₁ G₂ K]
    simp only [Category.assoc, ← DerivedCategory.Q.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [mapDerivedCategorySquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc]
  rw [hG, mapDerivedCategoryNatIso_fac_assoc, mapDerivedCategoryCompIso_hom_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp]
  rfl

/-- The inverse form of `Functor.mapDerivedCategorySquareIso_hom_app_Q`. -/
@[reassoc]
lemma mapDerivedCategorySquareIso_inv_app_Q (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
    (K : CochainComplex A ℤ) :
    (mapDerivedCategorySquareIso e).inv.app (DerivedCategory.Q.obj K) ≫
        F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.hom.app K) ≫
        F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex _).obj K) =
      G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.hom.app K) ≫
        G₂.mapDerivedCategoryFactors.hom.app ((G₁.mapHomologicalComplex _).obj K) ≫
        DerivedCategory.Q.map ((mapHomologicalComplexSquare e).inv.app K) := by
  rw [← cancel_epi ((mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app_assoc, mapDerivedCategorySquareIso_hom_app_Q_assoc,
    ← DerivedCategory.Q.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The isomorphism induced on derived categories by the inverse of an isomorphism of
composites is the inverse of the induced isomorphism. -/
lemma mapDerivedCategorySquareIso_symm (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) :
    mapDerivedCategorySquareIso e.symm = (mapDerivedCategorySquareIso e).symm := by
  ext1
  simp [mapDerivedCategoryNatIso_symm]

end Functor

namespace Adjunction

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {L : B ⥤ A} {R : A ⥤ B}
  [L.Additive] [R.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- On the image of a complex, the counit of the localized termwise adjunction is the image of
the termwise counit. -/
lemma onDerivedCategory_counit_app_Q (adj : L ⊣ R) (K : CochainComplex A ℤ) :
    adj.onDerivedCategory.counit.app (DerivedCategory.Q.obj K) =
      L.mapDerivedCategory.map (R.mapDerivedCategoryFactors.hom.app K) ≫
        L.mapDerivedCategoryFactors.hom.app ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app K) := by
  simp only [onDerivedCategory, localization_counit_app]
  rfl

/-- The unit of the localized termwise adjunction is the termwise descent of the unit. -/
lemma onDerivedCategory_unit_eq (adj : L ⊣ R) :
    adj.onDerivedCategory.unit = (Functor.mapDerivedCategoryIdIso B).inv ≫
      Localization.liftNatTrans DerivedCategory.Q
        (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
        ((𝟭 B).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        ((L ⋙ R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        (𝟭 B).mapDerivedCategory (L ⋙ R).mapDerivedCategory
        (Functor.whiskerRight (NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ))
          DerivedCategory.Q) ≫
      (Functor.mapDerivedCategoryCompIso L R).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) fun K ↦ ?_
  have hu : adj.onDerivedCategory.unit.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K) ≫
        R.mapDerivedCategoryFactors.inv.app ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        R.mapDerivedCategory.map (L.mapDerivedCategoryFactors.inv.app K) := by
    simp only [onDerivedCategory, localization_unit_app]
    rfl
  have hc := Functor.mapDerivedCategoryCompIso_fac L R K
  have hi := Functor.mapDerivedCategoryIdIso_hom_app (C₁ := B) K
  have hc' : (Functor.mapDerivedCategoryCompIso L R).inv.app (DerivedCategory.Q.obj K) ≫
      R.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app K) ≫
      R.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      (L ⋙ R).mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (L ⋙ R)) (ComplexShape.up ℤ)).inv.app
          K) := by
    rw [← hc]
    simp only [Category.assoc, ← DerivedCategory.Q.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hi' : (Functor.mapDerivedCategoryIdIso B).inv.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((Functor.mapHomologicalComplexIdIso B (ComplexShape.up ℤ)).inv.app K) ≫
        (𝟭 B).mapDerivedCategoryFactors.inv.app K := by
    rw [← cancel_epi ((Functor.mapDerivedCategoryIdIso B).hom.app (DerivedCategory.Q.obj K)),
      Iso.hom_inv_id_app, hi, Category.assoc, ← DerivedCategory.Q.map_comp_assoc,
      Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  have h₁ : Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
      ((𝟭 B).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (𝟭 B).mapDerivedCategory = (𝟭 B).mapDerivedCategoryFactors := rfl
  have h₂ : Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
      ((L ⋙ R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (L ⋙ R).mapDerivedCategory = (L ⋙ R).mapDerivedCategoryFactors := rfl
  rw [hu, NatTrans.comp_app, NatTrans.comp_app, Localization.liftNatTrans_app, h₁, h₂, hi',
    ← cancel_mono (R.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app K) ≫
      R.mapDerivedCategoryFactors.hom.app ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))]
  simp only [Category.assoc, hc', Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
  rw [Functor.whiskerRight_app, ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 1
  ext i
  simp

/-- The counit of the localized termwise adjunction is the termwise descent of the counit. -/
lemma onDerivedCategory_counit_eq (adj : L ⊣ R) :
    adj.onDerivedCategory.counit = (Functor.mapDerivedCategoryCompIso R L).hom ≫
      Localization.liftNatTrans DerivedCategory.Q
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        ((R ⋙ L).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        (R ⋙ L).mapDerivedCategory (𝟭 A).mapDerivedCategory
        (Functor.whiskerRight (NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ))
          DerivedCategory.Q) ≫
      (Functor.mapDerivedCategoryIdIso A).hom := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K ↦ ?_
  have h₁ : Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (𝟭 A).mapDerivedCategory = (𝟭 A).mapDerivedCategoryFactors := rfl
  have h₂ : Localization.Lifting.iso DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      ((R ⋙ L).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (R ⋙ L).mapDerivedCategory = (R ⋙ L).mapDerivedCategoryFactors := rfl
  rw [onDerivedCategory_counit_app_Q, NatTrans.comp_app, NatTrans.comp_app,
    Localization.liftNatTrans_app, h₁, h₂, Functor.mapDerivedCategoryCompIso_hom_app_Q_obj,
    Functor.mapDerivedCategoryIdIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [Functor.whiskerRight_app, ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 3
  ext i
  simp

end Adjunction

section Square

open _root_.CategoryTheory.Functor

variable {C₁ D₁ C₂ D₂ : Type*} [Category C₁] [Category D₁] [Category C₂] [Category D₂]
  [Abelian C₁] [Abelian D₁] [Abelian C₂] [Abelian D₂] [HasDerivedCategory C₁]
  [HasDerivedCategory D₁] [HasDerivedCategory C₂] [HasDerivedCategory D₂]
  {f₁ : C₁ ⥤ D₁} {g₁ : D₁ ⥤ C₁} {f₂ : C₂ ⥤ D₂} {g₂ : D₂ ⥤ C₂} {u : C₁ ⥤ C₂} {v : D₁ ⥤ D₂}
  [f₁.Additive] [PreservesFiniteLimits f₁] [PreservesFiniteColimits f₁]
  [g₁.Additive] [PreservesFiniteLimits g₁] [PreservesFiniteColimits g₁]
  [f₂.Additive] [PreservesFiniteLimits f₂] [PreservesFiniteColimits f₂]
  [g₂.Additive] [PreservesFiniteLimits g₂] [PreservesFiniteColimits g₂]
  [u.Additive] [PreservesFiniteLimits u] [PreservesFiniteColimits u]
  [v.Additive] [PreservesFiniteLimits v] [PreservesFiniteColimits v]
  (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) (β : f₁ ⋙ v ≅ u ⋙ f₂) (τ : g₁ ⋙ u ≅ v ⋙ g₂)

/-- **Localized counits of compatible adjunctions.** If exact functors `u`, `v` intertwine the
adjunctions `f₁ ⊣ g₁` and `f₂ ⊣ g₂` through `β` and `τ` compatibly with the counits, then the
induced isomorphisms on derived categories intertwine the localized counits. -/
theorem Adjunction.onDerivedCategory_counit_square
    (h : ∀ M : D₁, β.inv.app (g₁.obj M) ≫ v.map (adj₁.counit.app M) =
      f₂.map (τ.hom.app M) ≫ adj₂.counit.app (v.obj M))
    (M : DerivedCategory D₁) :
    (mapDerivedCategorySquareIso β).inv.app (g₁.mapDerivedCategory.obj M) ≫
        v.mapDerivedCategory.map (adj₁.onDerivedCategory.counit.app M) =
      f₂.mapDerivedCategory.map ((mapDerivedCategorySquareIso τ).hom.app M) ≫
        adj₂.onDerivedCategory.counit.app (v.mapDerivedCategory.obj M) := by
  have hnat : (whiskerLeft g₁.mapDerivedCategory (mapDerivedCategorySquareIso β).inv ≫
      whiskerRight adj₁.onDerivedCategory.counit v.mapDerivedCategory :
        g₁.mapDerivedCategory ⋙ u.mapDerivedCategory ⋙ f₂.mapDerivedCategory ⟶
          𝟭 _ ⋙ v.mapDerivedCategory) =
      whiskerRight (mapDerivedCategorySquareIso τ).hom f₂.mapDerivedCategory ≫
        whiskerLeft v.mapDerivedCategory adj₂.onDerivedCategory.counit := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso D₁ (ComplexShape.up ℤ)) fun K ↦ ?_
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
    rw [← cancel_mono (v.mapDerivedCategoryFactors.hom.app K)]
    have e1 := (mapDerivedCategorySquareIso β).inv.naturality
      (g₁.mapDerivedCategoryFactors.hom.app K)
    have e2 := (adj₂.onDerivedCategory.counit).naturality (v.mapDerivedCategoryFactors.hom.app K)
    simp only [Functor.comp_map, Functor.comp_obj, Functor.id_map] at e1 e2
    have hL : (mapDerivedCategorySquareIso β).inv.app
          (g₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        v.mapDerivedCategory.map (adj₁.onDerivedCategory.counit.app (DerivedCategory.Q.obj K)) ≫
        v.mapDerivedCategoryFactors.hom.app K =
        f₂.mapDerivedCategory.map
          (u.mapDerivedCategory.map (g₁.mapDerivedCategoryFactors.hom.app K)) ≫
        f₂.mapDerivedCategory.map (u.mapDerivedCategoryFactors.hom.app
          ((g₁.mapHomologicalComplex _).obj K)) ≫
        f₂.mapDerivedCategoryFactors.hom.app
          ((u.mapHomologicalComplex _).obj ((g₁.mapHomologicalComplex _).obj K)) ≫
        DerivedCategory.Q.map ((mapHomologicalComplexSquare β).inv.app
          ((g₁.mapHomologicalComplex _).obj K) ≫
          (v.mapHomologicalComplex _).map ((adj₁.mapHomologicalComplex _).counit.app K)) := by
      rw [Adjunction.onDerivedCategory_counit_app_Q, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      erw [mapDerivedCategoryFactors_hom_naturality]
      rw [← reassoc_of% e1, mapDerivedCategorySquareIso_inv_app_Q_assoc, DerivedCategory.Q.map_comp]
    have hR : f₂.mapDerivedCategory.map ((mapDerivedCategorySquareIso τ).hom.app
          (DerivedCategory.Q.obj K)) ≫
        adj₂.onDerivedCategory.counit.app (v.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        v.mapDerivedCategoryFactors.hom.app K =
        f₂.mapDerivedCategory.map
          (u.mapDerivedCategory.map (g₁.mapDerivedCategoryFactors.hom.app K)) ≫
        f₂.mapDerivedCategory.map (u.mapDerivedCategoryFactors.hom.app
          ((g₁.mapHomologicalComplex _).obj K)) ≫
        f₂.mapDerivedCategoryFactors.hom.app
          ((u.mapHomologicalComplex _).obj ((g₁.mapHomologicalComplex _).obj K)) ≫
        DerivedCategory.Q.map ((f₂.mapHomologicalComplex _).map
          ((mapHomologicalComplexSquare τ).hom.app K) ≫
          (adj₂.mapHomologicalComplex _).counit.app ((v.mapHomologicalComplex _).obj K)) := by
      rw [← e2, Adjunction.onDerivedCategory_counit_app_Q, ← Functor.map_comp_assoc,
        ← Functor.map_comp_assoc, Category.assoc, mapDerivedCategorySquareIso_hom_app_Q,
        Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      erw [mapDerivedCategoryFactors_hom_naturality_assoc]
      rw [DerivedCategory.Q.map_comp]
    rw [Category.assoc, hL, Category.assoc, hR]
    congr 4
    ext i
    simpa using h (K.X i)
  exact NatTrans.congr_app hnat M

/-- **Localized transposes of compatible adjunctions.** Under the hypotheses of
`Adjunction.onDerivedCategory_counit_square`, the image under `D(v)` of the inverse transpose of
`f : K ⟶ D(g₁) M` is the inverse transpose of `D(u) f` followed by the comparison of the right
adjoints. -/
theorem Adjunction.onDerivedCategory_homEquiv_symm_square
    (h : ∀ M : D₁, β.inv.app (g₁.obj M) ≫ v.map (adj₁.counit.app M) =
      f₂.map (τ.hom.app M) ≫ adj₂.counit.app (v.obj M))
    {K : DerivedCategory C₁} {M : DerivedCategory D₁} (f : K ⟶ g₁.mapDerivedCategory.obj M) :
    v.mapDerivedCategory.map ((adj₁.onDerivedCategory.homEquiv K M).symm f) =
      (mapDerivedCategorySquareIso β).hom.app K ≫
        (adj₂.onDerivedCategory.homEquiv _ _).symm
          (u.mapDerivedCategory.map f ≫ (mapDerivedCategorySquareIso τ).hom.app M) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    Functor.map_comp, Category.assoc,
    ← Adjunction.onDerivedCategory_counit_square adj₁ adj₂ β τ h M]
  have hn := (mapDerivedCategorySquareIso β).hom.naturality f
  simp only [Functor.comp_map] at hn
  rw [← reassoc_of% hn, Iso.hom_inv_id_app_assoc]

end Square

section Transport

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']

/-- The counit of an adjunction transported along equivalences `Φ` and `Ψ` (with a change
`κ` of right adjoint) is the transported counit, through the comparisons
`Φ.funInvIdAssoc` and `Ψ.funInvIdAssoc`. -/
lemma Adjunction.counit_transport (Φ : C ≌ C') (Ψ : D ≌ D') {F : C ⥤ D} {G : D ⥤ C}
    (a : F ⊣ G) {G' : D' ⥤ C'} (κ : G' ≅ Ψ.inverse ⋙ G ⋙ Φ.functor) (M : D) :
    (Φ.funInvIdAssoc (F ⋙ Ψ.functor)).hom.app (G.obj M) ≫ Ψ.functor.map (a.counit.app M) =
      (Φ.inverse ⋙ F ⋙ Ψ.functor).map
          ((Functor.isoWhiskerLeft Ψ.functor κ ≪≫
            Ψ.funInvIdAssoc (G ⋙ Φ.functor)).inv.app M) ≫
        (((Φ.symm.toAdjunction.comp a).comp Ψ.toAdjunction).ofNatIsoRight κ.symm).counit.app
          (Ψ.functor.obj M) := by
  simp only [Functor.comp_obj, Functor.id_obj, Equivalence.funInvIdAssoc_hom_app,
    Functor.comp_map, Iso.trans_inv, Functor.isoWhiskerLeft_inv, NatTrans.comp_app,
    Equivalence.funInvIdAssoc_inv_app, Functor.whiskerLeft_app, Functor.map_comp,
    Equivalence.inv_fun_map, Category.assoc, Equivalence.symm_functor, Equivalence.symm_inverse,
    Adjunction.ofNatIsoRight_counit, Iso.symm_inv, Functor.whiskerRight_app,
    Adjunction.comp_counit_app, Equivalence.toAdjunction_counit, Equivalence.symm_counit,
    cancelIso]
  congr 1
  simp only [← Functor.map_comp_assoc]
  erw [a.counit_naturality, Functor.map_comp, Category.assoc, Equivalence.functor_unit_comp,
    Category.comp_id]

end Transport

section MapDerivedCategoryAdjunction

open MonoidalCategory Abelian

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  [HasKInjectiveResolutions D]
  {f : C ⥤ D} {g : D ⥤ C} [f.Additive] [g.Additive]
  [PreservesFiniteLimits f] [PreservesFiniteColimits f]
  [PreservesFiniteLimits g] [PreservesFiniteColimits g]

/-- The levelwise derived adjunction of exact functors is the localization of the termwise
adjunction. -/
lemma Adjunction.mapDerivedCategoryAdjunction_eq_onDerivedCategory (adj : f ⊣ g) :
    adj.mapDerivedCategoryAdjunction = adj.onDerivedCategory := by
  apply Adjunction.ext_counit
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) fun K ↦ ?_
  have hn := adj.mapDerivedCategoryAdjunction.counit.naturality
    ((DerivedCategory.quotientCompQhIso D).hom.app K)
  simp only [Functor.comp_map, Functor.id_map] at hn
  rw [← cancel_epi (f.mapDerivedCategory.map (g.mapDerivedCategory.map
    ((DerivedCategory.quotientCompQhIso D).hom.app K))), hn]
  erw [Adjunction.mapDerivedCategoryAdjunction_counit_app_Qh_obj]
  rw [Adjunction.onDerivedCategory_counit_app_Q,
    Adjunction.mapHomotopyCategory_counit_app_quotient,
    Functor.mapDerivedCategoryFactorsh_hom_app]
  erw [Functor.mapDerivedCategoryFactorsh_hom_app]
  simp only [Functor.map_comp, Category.assoc, Functor.mapHomotopyCategoryFactors,
    Quotient.lift.isLift_inv]
  simp only [Functor.comp_obj, Functor.id_obj, Functor.mapHomotopyCategory_obj, Functor.map_id,
    DerivedCategory.quotientCompQhIso_hom_naturality, Category.id_comp]
  congr 2
  erw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]
  rfl

end MapDerivedCategoryAdjunction

/-- Changing the right adjoint twice is changing it by the composite. -/
lemma Adjunction.ofNatIsoRight_ofNatIsoRight
    {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R S T : D ⥤ C}
    (a : L ⊣ R) (e : R ≅ S) (f : S ≅ T) :
    (a.ofNatIsoRight e).ofNatIsoRight f = a.ofNatIsoRight (e ≪≫ f) := by
  ext X
  simp [Adjunction.ofNatIsoRight_unit]

/-- Composing with an adjunction whose right adjoint is changed. -/
lemma Adjunction.comp_ofNatIsoRight
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ S₂ : E ⥤ D}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (e₂ : R₂ ≅ S₂) :
    a₁.comp (a₂.ofNatIsoRight e₂) =
      (a₁.comp a₂).ofNatIsoRight (Functor.isoWhiskerRight e₂ R₁) := by
  ext X
  simp [Adjunction.ofNatIsoRight_unit]

/-- Composing an adjunction whose right adjoint is changed. -/
lemma Adjunction.ofNatIsoRight_comp
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L₁ : C ⥤ D} {R₁ S₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (e₁ : R₁ ≅ S₁) :
    (a₁.ofNatIsoRight e₁).comp a₂ =
      (a₁.comp a₂).ofNatIsoRight (Functor.isoWhiskerLeft R₂ e₁) := by
  ext X
  simp only [Adjunction.comp_unit_app, Adjunction.ofNatIsoRight_unit,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.isoWhiskerLeft_hom, Category.assoc]
  rw [← e₁.hom.naturality]
  rfl

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e]

omit [Etale e] in
/-- The inverse-image transitions along `e` are compatible with the restriction comparisons. -/
theorem etale_isPullTransitionComparison {m n : ℕ} (h : m ≤ n) :
    SemilinearSections.IsPullTransitionComparison.{u + 1, u, u + 1} (ProEt.topology Y)
      (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology X)
      (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) (o.geometry e).pull
      (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) e)
      (o.geometry e).ordinaryPullEvaluation h (SpShriekTransition.restrictionPullbackIso l E e h) :=
  isPullTransitionComparison_restrictionPullbackIso l E b (o.geometry e) h

omit [Etale e] in
/-- The restriction comparisons are the unique compatible ones along `e`. -/
theorem etale_restrictionPullback_unique {m n : ℕ} (h : m ≤ n)
    (θ' : SemilinearSections.res.{u + 1, u, u + 1}
        (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology Y)
          (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h) ⋙
        proEtaleConstantRingPullback (SpTowerShriek.R l E n) e ≅
      proEtaleConstantRingPullback (SpTowerShriek.R l E m) e ⋙
        SemilinearSections.res.{u + 1, u, u + 1}
          (SemilinearSections.coefficientMap.{u + 1, u, u + 1} (ProEt.topology X)
            (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) h))
    (hθ' : SemilinearSections.IsPullTransitionComparison.{u + 1, u, u + 1} (ProEt.topology Y)
      (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology X)
      (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) (o.geometry e).pull
      (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) e)
      (o.geometry e).ordinaryPullEvaluation h θ') :
    θ' = SpShriekTransition.restrictionPullbackIso l E e h :=
  SpShriekTransition.restrictionPullback_eq_of_unitTransition l E e h
    (o.geometry e).pull (o.geometry e).ordinaryPullEvaluation
    (o.geometry e).ordinaryUnitTransition θ' hθ'

/-- The étale extension `e_{!,•}` of strict systems: the levelwise finite étale extensions,
with the transitions transposed from those of the source system. -/
def etaleSystemExtension : SpTowerShriek.S l E X ⥤ SpTowerShriek.S l E Y :=
  SemilinearSections.extension.{u + 1, u, u + 1}
    (ProEt.topology Y) (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology X)
    (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) (o.geometry e).pull
    (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) e)
    (o.geometry e).ordinaryPullEvaluation
    (fun h ↦ SpShriekTransition.restrictionPullbackIso l E e h)
    (fun h ↦ etale_isPullTransitionComparison l E b o e h)
    (fun h θ' hθ' ↦ etale_restrictionPullback_unique l E b o e h θ' hθ')
    (fun k ↦ finiteEtaleExtension e (SpTowerShriek.R l E k))
    (fun k ↦ finiteEtaleAdjunction l E b (finiteCoordinates l E) e k)

/-- The étale extension of systems is left exact. -/
instance etaleSystemExtension_preservesFiniteLimits :
    PreservesFiniteLimits (etaleSystemExtension l E b o e) :=
  (SemilinearSections.extension_exact.{u + 1, u, u + 1} _ _ _ _ _ _ _ _ _ _
    (fun h ↦ etale_isPullTransitionComparison l E b o e h)
    (fun h θ' hθ' ↦ etale_restrictionPullback_unique l E b o e h θ' hθ') _ _).1

/-- The étale extension of systems is right exact. -/
instance etaleSystemExtension_preservesFiniteColimits :
    PreservesFiniteColimits (etaleSystemExtension l E b o e) :=
  (SemilinearSections.extension_exact.{u + 1, u, u + 1} _ _ _ _ _ _ _ _ _ _
    (fun h ↦ etale_isPullTransitionComparison l E b o e h)
    (fun h θ' hθ' ↦ etale_restrictionPullback_unique l E b o e h θ' hθ') _ _).2

/-- The étale extension of systems is additive. -/
instance etaleSystemExtension_additive : (etaleSystemExtension l E b o e).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The levels of the étale extension of systems are the finite étale extensions. -/
@[no_expose]
def etaleSystemExtensionEvaluationIso (n : ℕ) :
    etaleSystemExtension l E b o e ⋙ SpTowerShriek.ev l E Y n ≅
      SpTowerShriek.ev l E X n ⋙ finiteEtaleExtension e (SpTowerShriek.R l E n) :=
  SemilinearSections.extensionEvaluationIso.{u + 1, u, u + 1}
    (ProEt.topology Y) (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology X)
    (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) (o.geometry e).pull
    (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) e)
    (o.geometry e).ordinaryPullEvaluation
    (fun h ↦ SpShriekTransition.restrictionPullbackIso l E e h)
    (fun h ↦ etale_isPullTransitionComparison l E b o e h)
    (fun h θ' hθ' ↦ etale_restrictionPullback_unique l E b o e h θ' hθ')
    (fun k ↦ finiteEtaleExtension e (SpTowerShriek.R l E k))
    (fun k ↦ finiteEtaleAdjunction l E b (finiteCoordinates l E) e k) n

/-- The Hom bijection of the étale adjunction of systems. -/
@[no_expose]
def etaleSystemHomEquiv (M : SpTowerShriek.S l E X) (N : SpTowerShriek.S l E Y) :
    ((etaleSystemExtension l E b o e).obj M ⟶ N) ≃ (M ⟶ (o.geometry e).pull.obj N) :=
  SemilinearSections.extensionHomEquiv.{u + 1, u, u + 1}
    (ProEt.topology Y) (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology X)
    (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) (o.geometry e).pull
    (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) e)
    (o.geometry e).ordinaryPullEvaluation
    (fun h ↦ SpShriekTransition.restrictionPullbackIso l E e h)
    (fun h ↦ etale_isPullTransitionComparison l E b o e h)
    (fun h θ' hθ' ↦ etale_restrictionPullback_unique l E b o e h θ' hθ')
    (fun k ↦ finiteEtaleExtension e (SpTowerShriek.R l E k))
    (fun k ↦ finiteEtaleAdjunction l E b (finiteCoordinates l E) e k) M N

/-- Level formula for the inverse of `etaleSystemHomEquiv`. -/
theorem etaleSystemHomEquiv_symm_evaluation (M : SpTowerShriek.S l E X)
    (N : SpTowerShriek.S l E Y) (g : M ⟶ (o.geometry e).pull.obj N) (n : ℕ) :
    (SpTowerShriek.ev l E Y n).map ((etaleSystemHomEquiv l E b o e M N).symm g) =
      (etaleSystemExtensionEvaluationIso l E b o e n).hom.app M ≫
        ((finiteEtaleAdjunction l E b (finiteCoordinates l E) e n).homEquiv _ _).symm
          ((SpTowerShriek.ev l E X n).map g ≫
            ((o.geometry e).ordinaryPullEvaluation n).hom.app N) :=
  SemilinearSections.extensionHomEquiv_symm_evaluation.{u + 1, u, u + 1}
    (ProEt.topology Y) (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology X)
    (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) (o.geometry e).pull
    (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) e)
    (o.geometry e).ordinaryPullEvaluation
    (fun h ↦ SpShriekTransition.restrictionPullbackIso l E e h)
    (fun h ↦ etale_isPullTransitionComparison l E b o e h)
    (fun h θ' hθ' ↦ etale_restrictionPullback_unique l E b o e h θ' hθ')
    (fun k ↦ finiteEtaleExtension e (SpTowerShriek.R l E k))
    (fun k ↦ finiteEtaleAdjunction l E b (finiteCoordinates l E) e k) M N g n

/-- Level formula for `etaleSystemHomEquiv`. -/
theorem etaleSystemHomEquiv_evaluation (M : SpTowerShriek.S l E X)
    (N : SpTowerShriek.S l E Y) (f : (etaleSystemExtension l E b o e).obj M ⟶ N) (n : ℕ) :
    (SpTowerShriek.ev l E X n).map (etaleSystemHomEquiv l E b o e M N f) =
      (finiteEtaleAdjunction l E b (finiteCoordinates l E) e n).homEquiv _ _
          ((etaleSystemExtensionEvaluationIso l E b o e n).inv.app M ≫
            (SpTowerShriek.ev l E Y n).map f) ≫
        ((o.geometry e).ordinaryPullEvaluation n).inv.app N :=
  SemilinearSections.extensionHomEquiv_evaluation.{u + 1, u, u + 1}
    (ProEt.topology Y) (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) (ProEt.topology X)
    (SpTowerShriek.B l E X) (SpTowerShriek.tau l E X) (o.geometry e).pull
    (fun k ↦ proEtaleConstantRingPullback (SpTowerShriek.R l E k) e)
    (o.geometry e).ordinaryPullEvaluation
    (fun h ↦ SpShriekTransition.restrictionPullbackIso l E e h)
    (fun h ↦ etale_isPullTransitionComparison l E b o e h)
    (fun h θ' hθ' ↦ etale_restrictionPullback_unique l E b o e h θ' hθ')
    (fun k ↦ finiteEtaleExtension e (SpTowerShriek.R l E k))
    (fun k ↦ finiteEtaleAdjunction l E b (finiteCoordinates l E) e k) M N f n

/-- Morphisms of systems agree once they agree at every level. -/
theorem towerSystem_hom_ext {T : Scheme.{u}} {M N : SpTowerShriek.S l E T} {f g : M ⟶ N}
    (h : ∀ n, (SpTowerShriek.ev l E T n).map f = (SpTowerShriek.ev l E T n).map g) : f = g :=
  SemilinearSections.system_hom_ext.{u + 1, u, u + 1} _ _ _ h

/-- The ordinary adjunction `e_{!,•} ⊣ e^*` on strict systems, whose transposes are levelwise
the transposes of the finite étale adjunctions. -/
@[no_expose]
def etaleSystemAdjunction : etaleSystemExtension l E b o e ⊣ (o.geometry e).pull :=
  Adjunction.mkOfHomEquiv
    { homEquiv := etaleSystemHomEquiv l E b o e
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ by
        refine towerSystem_hom_ext l E fun n ↦ ?_
        have hn := (etaleSystemExtensionEvaluationIso l E b o e n).hom.naturality f
        simp only [Functor.comp_map] at hn
        rw [CategoryTheory.Functor.map_comp, etaleSystemHomEquiv_symm_evaluation,
          etaleSystemHomEquiv_symm_evaluation, CategoryTheory.Functor.map_comp,
          Category.assoc, Adjunction.homEquiv_naturality_left_symm, reassoc_of% hn]
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        refine towerSystem_hom_ext l E fun n ↦ ?_
        rw [CategoryTheory.Functor.map_comp, etaleSystemHomEquiv_evaluation,
          etaleSystemHomEquiv_evaluation, CategoryTheory.Functor.map_comp,
          ← Category.assoc, Adjunction.homEquiv_naturality_right, Category.assoc,
          Category.assoc]
        congr 1
        exact ((o.geometry e).ordinaryPullEvaluation n).inv.naturality g }

/-- The Hom bijection of `etaleSystemAdjunction`. -/
theorem etaleSystemAdjunction_homEquiv (M : SpTowerShriek.S l E X)
    (N : SpTowerShriek.S l E Y) :
    (etaleSystemAdjunction l E b o e).homEquiv M N = etaleSystemHomEquiv l E b o e M N := by
  unfold etaleSystemAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]

/-- **Level formula for the inverse transposes of the étale adjunction of systems.** -/
theorem etaleSystemAdjunction_homEquiv_symm_evaluation (M : SpTowerShriek.S l E X)
    (N : SpTowerShriek.S l E Y) (g : M ⟶ (o.geometry e).pull.obj N) (n : ℕ) :
    (SpTowerShriek.ev l E Y n).map (((etaleSystemAdjunction l E b o e).homEquiv M N).symm g) =
      (etaleSystemExtensionEvaluationIso l E b o e n).hom.app M ≫
        ((finiteEtaleAdjunction l E b (finiteCoordinates l E) e n).homEquiv _ _).symm
          ((SpTowerShriek.ev l E X n).map g ≫
            ((o.geometry e).ordinaryPullEvaluation n).hom.app N) := by
  rw [etaleSystemAdjunction_homEquiv, etaleSystemHomEquiv_symm_evaluation]

/-- **Level formula for the transposes of the étale adjunction of systems.** -/
theorem etaleSystemAdjunction_homEquiv_evaluation (M : SpTowerShriek.S l E X)
    (N : SpTowerShriek.S l E Y) (f : (etaleSystemExtension l E b o e).obj M ⟶ N) (n : ℕ) :
    (SpTowerShriek.ev l E X n).map (((etaleSystemAdjunction l E b o e).homEquiv M N) f) =
      (finiteEtaleAdjunction l E b (finiteCoordinates l E) e n).homEquiv _ _
          ((etaleSystemExtensionEvaluationIso l E b o e n).inv.app M ≫
            (SpTowerShriek.ev l E Y n).map f) ≫
        ((o.geometry e).ordinaryPullEvaluation n).inv.app N := by
  rw [etaleSystemAdjunction_homEquiv, etaleSystemHomEquiv_evaluation]

/-- The counit of the étale adjunction of systems is levelwise the finite étale counit. -/
theorem etaleSystemAdjunction_counit_evaluation (n : ℕ) (M : SpTowerShriek.S l E Y) :
    (etaleSystemExtensionEvaluationIso l E b o e n).inv.app ((o.geometry e).pull.obj M) ≫
        (SpTowerShriek.ev l E Y n).map ((etaleSystemAdjunction l E b o e).counit.app M) =
      (finiteEtaleExtension e (SpTowerShriek.R l E n)).map
          (((o.geometry e).ordinaryPullEvaluation n).hom.app M) ≫
        (finiteEtaleAdjunction l E b (finiteCoordinates l E) e n).counit.app
          ((SpTowerShriek.ev l E Y n).obj M) := by
  have h := etaleSystemAdjunction_homEquiv_symm_evaluation l E b o e _ M (𝟙 _) n
  rw [Adjunction.homEquiv_symm_id] at h
  rw [h, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_id, Category.id_comp,
    Adjunction.homEquiv_counit]

/-- The unit of the étale adjunction of systems is levelwise the finite étale unit. -/
theorem etaleSystemAdjunction_unit_evaluation (n : ℕ) (M : SpTowerShriek.S l E X) :
    (SpTowerShriek.ev l E X n).map ((etaleSystemAdjunction l E b o e).unit.app M) ≫
        ((o.geometry e).ordinaryPullEvaluation n).hom.app
          ((etaleSystemExtension l E b o e).obj M) ≫
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) e).map
          ((etaleSystemExtensionEvaluationIso l E b o e n).hom.app M) =
      (finiteEtaleAdjunction l E b (finiteCoordinates l E) e n).unit.app
        ((SpTowerShriek.ev l E X n).obj M) := by
  have h := etaleSystemAdjunction_homEquiv_evaluation l E b o e M _ (𝟙 _) n
  rw [Adjunction.homEquiv_id] at h
  rw [h, Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  erw [← Adjunction.homEquiv_naturality_right, Iso.inv_hom_id_app, Adjunction.homEquiv_unit]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- Transport of the termwise model of derived pull evaluation, with the generic geometry as
free variables. -/
private theorem pullEvaluation_eq_of_generic (b : SpTowerShriek.Base l E) {Z Y : Scheme.{u}}
    {p : Z ⟶ Y} (g : SpTowerShriek.Geometry l E b p) (n : ℕ)
    (Cf : ℕ → Sheaf (ProEt.topology Z) CommRingCat.{u + 1}) (σ : ∀ k, Cf (k + 1) ⟶ Cf k)
    (Lk : SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y)
        (SpTowerShriek.B l E Y n) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (Cf n))
    [Lk.Additive] [PreservesFiniteLimits Lk] [PreservesFiniteColimits Lk]
    (Rt : SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Z) (Cf n) ⥤
      SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology Y) (SpTowerShriek.B l E Y n))
    (adj : Lk ⊣ Rt)
    (pullG : SpTowerShriek.S l E Y ⥤
      SemilinearSections.Systems.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ)
    [pullG.Additive] [PreservesFiniteLimits pullG] [PreservesFiniteColimits pullG]
    (eG : pullG ⋙ SemilinearSections.evaluation.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ n ≅
      SpTowerShriek.ev l E Y n ⋙ Lk)
    (EG : pullG.mapDerivedCategory ⋙
        SemilinearSections.e.{u + 1, u, u + 1} (ProEt.topology Z) Cf σ n ≅
      SpTowerShriek.Ev l E Y n ⋙ SemilinearSections.derivedExact.{u + 1, u, u + 1, u + 1, u}
        (ProEt.topology Y) (ProEt.topology Z) (SpTowerShriek.B l E Y n) (Cf n) Lk)
    (hEG : EG = Functor.mapDerivedCategoryCompIso _ _ ≪≫ Functor.mapDerivedCategoryNatIso eG ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).symm)
    (hC : Cf = SpTowerShriek.B l E Z) (hσ : σ ≍ SpTowerShriek.tau l E Z)
    (hL : HEq
      (⟨Lk, Rt, adj⟩ :
        Σ L' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology Z) (Cf n),
        Σ R' : SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology Z) (Cf n) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n), L' ⊣ R')
      (⟨proEtaleConstantRingPullback (SpTowerShriek.R l E n) p,
        proEtaleConstantRingPushforward (SpTowerShriek.R l E n) p,
        proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p⟩ :
        Σ L' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Z) (SpTowerShriek.B l E Z n),
        Σ R' : SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Z) (SpTowerShriek.B l E Z n) ⥤
          SemilinearSections.Mod.{u + 1, u, u + 1}
            (Scheme.ProEt.topology Y) (SpTowerShriek.B l E Y n), L' ⊣ R'))
    (hpull : g.pull ≍ pullG) (he : g.ordinaryPullEvaluation n ≍ eG)
    (hE : g.pullEvaluation n ≍ EG) :
    g.pullEvaluation n = Functor.mapDerivedCategorySquareIso (g.ordinaryPullEvaluation n) := by
  subst hC
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hpull
  obtain rfl : Lk = proEtaleConstantRingPullback (SpTowerShriek.R l E n) p :=
    congrArg Sigma.fst (eq_of_heq hL)
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hE
  exact hEG

/-- **Derived pull evaluation is termwise.** The recorded derived evaluation of inverse image
is the isomorphism induced on derived categories by its ordinary evaluation. -/
theorem geometry_pullEvaluation_eq (b : SpTowerShriek.Base l E) {Z Y : Scheme.{u}}
    {p : Z ⟶ Y} (g : SpTowerShriek.Geometry l E b p) (n : ℕ) :
    g.pullEvaluation n = Functor.mapDerivedCategorySquareIso (g.ordinaryPullEvaluation n) :=
  pullEvaluation_eq_of_generic l E b g n g.generic.coefficients g.generic.coefficientTransition
    (g.generic.inverseImage n).modules (g.generic.levelPush n) (g.generic.levelAdjunction n)
    g.generic.pull (g.generic.ordinaryPullEvaluation n) (g.generic.pullEvaluation n)
    (g.generic.pullEvaluation_model n) g.coefficients g.transitions (g.levelAdjunction_eq n)
    g.pull_eq (g.ordinaryPullEvaluation_eq n) (g.pullEvaluation_eq n)

/-- Finite étale extension is additive. -/
instance finiteEtaleExtension_additive (A : Type u) [CommRing A] [Finite A] :
    (finiteEtaleExtension e A).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Finite étale extension is right exact: it is the weakly étale extension by zero in
fixed-scalar coordinates. -/
instance finiteEtaleExtension_preservesFiniteColimits (A : Type u) [CommRing A] [Finite A] :
    PreservesFiniteColimits (finiteEtaleExtension e A) :=
  inferInstanceAs (PreservesFiniteColimits ((sfIntrinsicModuleEquivalence X A).inverse ⋙
    weaklyEtaleLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1} A)) e ⋙
      (sfIntrinsicModuleEquivalence Y A).functor))

/-- The derived adjunction `e_{!,•} ⊣ e^*` of towers: the localization of the termwise
adjunction of systems. -/
def etaleDerivedAdjunction :
    (etaleSystemExtension l E b o e).mapDerivedCategory ⊣
      SpTowerShriek.pull l E b (o.geometry e) :=
  (etaleSystemAdjunction l E b o e).onDerivedCategory


/-- **The étale operation on strict systems.** The étale extension of systems, with its
termwise adjunction, its levels and its localized adjunction, satisfies all the requirements
of `EtaleOperation`. -/
def etaleOperation : EtaleOperation l E b o (finiteCoordinates l E) e where
  extension := etaleSystemExtension l E b o e
  ordinaryAdjunction := etaleSystemAdjunction l E b o e
  evaluation := etaleSystemExtensionEvaluationIso l E b o e
  unit_evaluation := etaleSystemAdjunction_unit_evaluation l E b o e
  counit_evaluation := etaleSystemAdjunction_counit_evaluation l E b o e
  derivedAdjunction := etaleDerivedAdjunction l E b o e
  unit_termwise := Adjunction.onDerivedCategory_unit_eq _
  counit_termwise := Adjunction.onDerivedCategory_counit_eq _

/-- The finite derived étale adjunction at level `n`: the localization of the termwise finite
étale adjunction. -/
def finiteEtaleDerivedAdjunction (n : ℕ) :
    (finiteEtaleExtension e (SpTowerShriek.R l E n)).mapDerivedCategory ⊣
      proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e :=
  (finiteEtaleAdjunction l E b (finiteCoordinates l E) e n).onDerivedCategory

/-- The levels of the derived étale extension of towers are the derived finite étale
extensions. -/
def etaleDerivedEvaluationIso (n : ℕ) :
    (etaleSystemExtension l E b o e).mapDerivedCategory ⋙ SpTowerShriek.Ev l E Y n ≅
      SpTowerShriek.Ev l E X n ⋙
        (finiteEtaleExtension e (SpTowerShriek.R l E n)).mapDerivedCategory :=
  Functor.mapDerivedCategorySquareIso (etaleSystemExtensionEvaluationIso l E b o e n)

/-- **Level formula for the transposes of the derived étale adjunction of towers.** -/
theorem etaleDerivedAdjunction_homEquiv_symm_evaluation (n : ℕ) {K : SpTowerShriek.D l E X}
    {M : SpTowerShriek.D l E Y} (f : K ⟶ (SpTowerShriek.pull l E b (o.geometry e)).obj M) :
    (SpTowerShriek.Ev l E Y n).map (((etaleDerivedAdjunction l E b o e).homEquiv K M).symm f) =
      (etaleDerivedEvaluationIso l E b o e n).hom.app K ≫
        ((finiteEtaleDerivedAdjunction l E b e n).homEquiv _ _).symm
          ((SpTowerShriek.Ev l E X n).map f ≫ ((o.geometry e).pullEvaluation n).hom.app M) := by
  rw [geometry_pullEvaluation_eq]
  exact Adjunction.onDerivedCategory_homEquiv_symm_square _ _ _ _
    (etaleSystemAdjunction_counit_evaluation l E b o e n) f


/-! ### Fixed-scalar coordinates -/

/-- Finite étale extension is the weakly étale extension by zero in fixed-scalar
coordinates. -/
theorem finiteEtaleExtension_eq (A : Type u) [CommRing A] [Finite A] :
    finiteEtaleExtension e A = (sfIntrinsicModuleEquivalence X A).inverse ⋙
      weaklyEtaleLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1} A)) e ⋙
        (sfIntrinsicModuleEquivalence Y A).functor :=
  rfl

/-- The pullback coordinate change of the finite étale adjunction is the inverse of the
unit-preserving one, `openSquarePullbackModel`. -/
theorem leftAdjointUniq_finiteCoordinates {Z T : Scheme.{u}} (f : Z ⟶ T) (n : ℕ) :
    (sfIntrinsicConstantModuleAdjunction f (SpTowerShriek.R l E n)).leftAdjointUniq
        ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).ofNatIsoRight
          ((finiteCoordinates l E).direct f n)) =
      (openSquarePullbackModel (SpTowerShriek.R l E n) f).symm := by
  let adj₁ := (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).ofNatIsoRight
    ((finiteCoordinates l E).direct f n)
  let adj₂ := sfIntrinsicConstantModuleAdjunction f (SpTowerShriek.R l E n)
  have key := (openSquarePullbackModel_existsUnique (SpTowerShriek.R l E n) f).unique
    (openSquarePullbackModel_existsUnique (SpTowerShriek.R l E n) f).exists.choose_spec
    (y₂ := adj₁.leftAdjointUniq adj₂) (fun M V s ↦ by
      have h := adj₁.unit_leftAdjointUniq_hom_app adj₂ M
      exact congrArg (fun z ↦ z.val.app (Opposite.op V) s) h)
  have hkey : openSquarePullbackModel (SpTowerShriek.R l E n) f = adj₁.leftAdjointUniq adj₂ :=
    key
  rw [hkey]
  refine Iso.ext (Iso.inv_ext ?_).symm
  rw [Adjunction.leftAdjointUniq_trans, Adjunction.leftAdjointUniq_refl]

/-- **The finite étale adjunction in fixed-scalar coordinates.** The finite étale adjunction
is the weakly étale adjunction `e_! ⊣ e^*` transported along the realization equivalences,
with the unit-preserving change of pullback coordinates. -/
theorem finiteEtaleAdjunction_eq (n : ℕ) :
    finiteEtaleAdjunction l E b (finiteCoordinates l E) e n =
      (((sfIntrinsicModuleEquivalence X (SpTowerShriek.R l E n)).symm.toAdjunction.comp
        (weaklyEtaleLowerShriekAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) e)).comp
        (sfIntrinsicModuleEquivalence Y (SpTowerShriek.R l E n)).toAdjunction).ofNatIsoRight
        (openSquarePullbackModel (SpTowerShriek.R l E n) e).symm := by
  unfold finiteEtaleAdjunction weaklyEtaleLowerShriekAdjunction
  rw [leftAdjointUniq_finiteCoordinates l E b, Adjunction.comp_ofNatIsoRight,
    Adjunction.ofNatIsoRight_comp, Adjunction.ofNatIsoRight_ofNatIsoRight]
  rfl

/-- Weakly étale extension by zero followed by realization is realization followed by finite
étale extension. -/
def finiteEtaleExtensionComparison (n : ℕ) :
    weaklyEtaleLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) e ⋙
        (sfIntrinsicModuleEquivalence Y (SpTowerShriek.R l E n)).functor ≅
      (sfIntrinsicModuleEquivalence X (SpTowerShriek.R l E n)).functor ⋙
        finiteEtaleExtension e (SpTowerShriek.R l E n) :=
  ((sfIntrinsicModuleEquivalence X (SpTowerShriek.R l E n)).funInvIdAssoc _).symm

/-- **Counit of the finite étale adjunction in fixed-scalar coordinates.** Through
`finiteEtaleExtensionComparison` and `comparisonFiniteOrdinaryPull`, the counit of the finite
étale adjunction is the realization of the counit of `e_! ⊣ e^*`. -/
theorem finiteEtaleAdjunction_counit_coordinates (n : ℕ)
    (M : Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))) :
    (finiteEtaleExtensionComparison l E b e n).inv.app
          ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) e).obj M) ≫
        (sfIntrinsicModuleEquivalence Y (SpTowerShriek.R l E n)).functor.map
          ((weaklyEtaleLowerShriekAdjunction
            (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) e).counit.app M) =
      (finiteEtaleExtension e (SpTowerShriek.R l E n)).map
          ((SpTowerShriek.comparisonFiniteOrdinaryPull l E b e n).inv.app M) ≫
        (finiteEtaleAdjunction l E b (finiteCoordinates l E) e n).counit.app
          ((sfIntrinsicModuleEquivalence Y (SpTowerShriek.R l E n)).functor.obj M) := by
  rw [finiteEtaleAdjunction_eq, SpTowerShriek.comparisonFiniteOrdinaryPull]
  exact Adjunction.counit_transport (sfIntrinsicModuleEquivalence X (SpTowerShriek.R l E n))
    (sfIntrinsicModuleEquivalence Y (SpTowerShriek.R l E n))
    (weaklyEtaleLowerShriekAdjunction
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) e)
    (openSquarePullbackModel (SpTowerShriek.R l E n) e) M

/-- The derived comparison of extensions by zero, `D(e_!) ⋙ Ψ_Y ≅ Ψ_X ⋙ D(e_{!,n})`, with
`Ψ` the fixed-scalar realization `comparisonFiniteRealization`. -/
def finiteEtaleDerivedComparison (n : ℕ) :
    (weaklyEtaleLowerShriek
        (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) e).mapDerivedCategory ⋙
        SpTowerShriek.comparisonFiniteRealization l E b Y n ≅
      SpTowerShriek.comparisonFiniteRealization l E b X n ⋙
        (finiteEtaleExtension e (SpTowerShriek.R l E n)).mapDerivedCategory :=
  Functor.mapDerivedCategorySquareIso (finiteEtaleExtensionComparison l E b e n)

/-- The derived weakly étale adjunction is the localization of the termwise adjunction. -/
theorem derivedWeaklyEtaleLowerShriekAdjunction_eq (Λ : Type (u + 1)) [CommRing Λ] :
    derivedWeaklyEtaleLowerShriekAdjunction Λ e =
      (weaklyEtaleLowerShriekAdjunction (ModuleCat.{u + 1} Λ) e).onDerivedCategory.ofNatIsoRight
        (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) e).symm := by
  rw [derivedWeaklyEtaleLowerShriekAdjunction,
    Adjunction.mapDerivedCategoryAdjunction_eq_onDerivedCategory]

set_option maxHeartbeats 1000000 in
-- The instance arguments of the two pro-étale worlds (with and without small-site
-- sheafification) only agree after unfolding, which is expensive.
/-- **Transposes of the derived finite étale adjunction in fixed-scalar coordinates.** The
realization of a transpose under `De_! ⊣ Le^*` is, through `finiteEtaleDerivedComparison`
and `comparisonFinitePull`, the transpose under the derived finite étale adjunction. -/
theorem finiteEtaleDerivedAdjunction_homEquiv_symm_coordinates (n : ℕ)
    {K : DerivedCategory (Sheaf (ProEt.topology X)
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))))}
    {M : DerivedCategory (Sheaf (ProEt.topology Y)
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))))}
    (f : K ⟶ (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      e).leftDerivedFunctor.obj M) :
    (SpTowerShriek.comparisonFiniteRealization l E b Y n).map
        (((derivedWeaklyEtaleLowerShriekAdjunction (ULift.{u + 1} (SpTowerShriek.R l E n))
          e).homEquiv K M).symm f) =
      (finiteEtaleDerivedComparison l E b e n).hom.app K ≫
        ((finiteEtaleDerivedAdjunction l E b e n).homEquiv _ _).symm
          ((SpTowerShriek.comparisonFiniteRealization l E b X n).map f ≫
            (SpTowerShriek.comparisonFinitePull l E b e n).hom.app M) := by
  have h := Adjunction.onDerivedCategory_homEquiv_symm_square
    (weaklyEtaleLowerShriekAdjunction
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) e)
    (finiteEtaleAdjunction l E b (finiteCoordinates l E) e n)
    (finiteEtaleExtensionComparison l E b e n)
    (SpTowerShriek.comparisonFiniteOrdinaryPull l E b e n).symm
    (finiteEtaleAdjunction_counit_coordinates l E b e n)
    (f ≫ (leftDerivedUpperStarIsoMapDerivedCategory _ e).hom.app M)
  rw [derivedWeaklyEtaleLowerShriekAdjunction_eq]
  have h2 := Adjunction.homEquiv_ofNatIsoRight_symm_apply
    (weaklyEtaleLowerShriekAdjunction
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) e).onDerivedCategory
    (leftDerivedUpperStarIsoMapDerivedCategory _ e).symm f
  refine ((SpTowerShriek.comparisonFiniteRealization l E b Y n).congr_map h2).trans
    (h.trans ?_)
  congr 2
  rw [Functor.map_comp, Category.assoc, Functor.mapDerivedCategorySquareIso_symm,
    SpTowerShriek.comparisonFinitePull]
  rfl

/-- **Levels of the transposes of the derived étale adjunction of towers, in fixed-scalar
coordinates.** Let `f : K ⟶ e^* M` be a map of towers and let `f' : K' ⟶ Le^* M'` be a map of
fixed-scalar complexes corresponding to `Ev_n f` through coordinate isomorphisms
`a : Ψ_X K' ≅ Ev_n K` and `c : Ψ_Y M' ≅ Ev_n M` (the pullback coordinates being
`comparisonFinitePull` and the recorded `pullEvaluation`). Then `Ev_n` of the transpose of `f`
under `e_{!,•} ⊣ e^*` is the `Ψ`-conjugate of the transpose of `f'` under `De_! ⊣ Le^*`. -/
theorem etaleDerivedAdjunction_homEquiv_symm_coordinates (n : ℕ) {K : SpTowerShriek.D l E X}
    {M : SpTowerShriek.D l E Y} (f : K ⟶ (SpTowerShriek.pull l E b (o.geometry e)).obj M)
    {K' : DerivedCategory (Sheaf (ProEt.topology X)
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))))}
    {M' : DerivedCategory (Sheaf (ProEt.topology Y)
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))))}
    (a : (SpTowerShriek.comparisonFiniteRealization l E b X n).obj K' ≅
      (SpTowerShriek.Ev l E X n).obj K)
    (c : (SpTowerShriek.comparisonFiniteRealization l E b Y n).obj M' ≅
      (SpTowerShriek.Ev l E Y n).obj M)
    (f' : K' ⟶ (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      e).leftDerivedFunctor.obj M')
    (hf : (SpTowerShriek.comparisonFiniteRealization l E b X n).map f' ≫
        (SpTowerShriek.comparisonFinitePull l E b e n).hom.app M' ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map c.hom =
      a.hom ≫ (SpTowerShriek.Ev l E X n).map f ≫ ((o.geometry e).pullEvaluation n).hom.app M) :
    (SpTowerShriek.Ev l E Y n).map (((etaleDerivedAdjunction l E b o e).homEquiv K M).symm f) =
      (etaleDerivedEvaluationIso l E b o e n).hom.app K ≫
        (finiteEtaleExtension e (SpTowerShriek.R l E n)).mapDerivedCategory.map a.inv ≫
        (finiteEtaleDerivedComparison l E b e n).inv.app K' ≫
        (SpTowerShriek.comparisonFiniteRealization l E b Y n).map
          (((derivedWeaklyEtaleLowerShriekAdjunction (ULift.{u + 1} (SpTowerShriek.R l E n))
            e).homEquiv K' M').symm f') ≫ c.hom := by
  rw [etaleDerivedAdjunction_homEquiv_symm_evaluation,
    finiteEtaleDerivedAdjunction_homEquiv_symm_coordinates, Category.assoc,
    Iso.inv_hom_id_app_assoc, ← Adjunction.homEquiv_naturality_right_symm,
    ← Adjunction.homEquiv_naturality_left_symm,
    Category.assoc, hf, Iso.inv_hom_id_assoc]

end AlgebraicGeometry.ProEtale.SpTowerCalculus
