/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportLevelRealization
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import WeilConjectures.CategoryTheory.Derived.DerivedMateComparison
import all WeilConjectures.Algebra.Homology.Coefficient.CoefficientSystemUnboundedComparison

/-!
# The level open comparison on cochain representatives

The level open comparison `s.comparison.levelOpenComparison n` is the derived mate of the
derived level inverse-image square of `s.comparison.openSquare`; on the image of a cochain
complex it is the ordinary mate of the level inverse-image square
(`OpenSquare.levelOpenComparison_inv_app_Q`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

namespace OpenSquare

/-- The level open comparison on the image of a cochain complex. -/
theorem levelOpenComparison_inv_app_Q (s : Systems l E c) (n : ℕ)
    (P : CochainComplex (strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) ℤ) :
    (s.comparison.levelOpenComparison n).inv.app (DerivedCategory.Q.obj P) ≫
        (s.siteZ.image.level n).inverse.map ((s.ordinary.val.levelOpenFactors n).hom.app P) ≫
        (s.siteZ.image.level n).inverseFactors.hom.app
          (((s.ordinary.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj P) =
      (s.properOpen.val.levelDerivedOpen n).map
          ((s.siteX.image.level n).inverseFactors.hom.app P) ≫
        (s.properOpen.val.levelOpenFactors n).hom.app
          (((s.siteX.ordinary.lift n).modules.mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          ((mateEquiv (s.ordinary.val.levelOpenAdjunction n)
            (s.properOpen.val.levelOpenAdjunction n)).symm
            (.mk _ _ _ _ (s.comparison.openSquare.level n).inv)) (.up ℤ)).app P) := by
  let α := (mateEquiv (s.ordinary.val.levelOpenAdjunction n)
    (s.properOpen.val.levelOpenAdjunction n)).symm
    (.mk _ _ _ _ (s.comparison.openSquare.level n).inv)
  have hm : mateEquiv (s.ordinary.val.levelOpenAdjunction n)
      (s.properOpen.val.levelOpenAdjunction n) α =
        .mk _ _ _ _ (s.comparison.openSquare.level n).inv :=
    (mateEquiv _ _).apply_symm_apply _
  have hLOC : (mateEquiv (s.ordinary.levelDerivedOpenAdjunction n)
      (s.properOpen.val.levelDerivedOpenAdjunction n)).symm
      (.mk _ _ _ _ (s.comparison.openSquare.derivedLevel n).inv) =
      (s.comparison.levelOpenComparison n).inv :=
    (mateEquiv _ _).symm_apply_eq.mpr (s.comparison.property.2.1 n).symm
  rw [← hLOC]
  refine derivedMate_comparison
    ((s.ordinary.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ))
    ((s.properOpen.val.levelOpenAdjunction n).mapHomologicalComplex (.up ℤ))
    (s.ordinary.levelDerivedOpenAdjunction n) (s.properOpen.val.levelDerivedOpenAdjunction n)
    (s.ordinary.val.levelOpenFactors n).hom (s.properOpen.val.levelOpenFactors n).hom
    (s.ordinary.openDerived.level n).inverseFactors
    (s.properOpen.val.openDerived.level n).inverseFactors
    (s.siteX.image.level n).inverseFactors (s.siteZ.image.level n).inverseFactors
    (s.ordinary.property.2.2.2.1 n) (s.properOpen.property.2.2.2.1 n)
    (.mk _ _ _ _ (NatTrans.mapHomologicalComplex (s.comparison.openSquare.level n).inv (.up ℤ)))
    (.mk _ _ _ _ (s.comparison.openSquare.derivedLevel n).inv) ?_
    (NatTrans.mapHomologicalComplex α (.up ℤ)) ?_ P
  · exact derivedSquare_symm_rep (s.siteZ.ordinary.lift n).modules
      (s.ordinary.openImage.lift n).modules (s.properOpen.val.openImage.lift n).modules
      (s.siteX.ordinary.lift n).modules (s.siteZ.image.level n).inverse
      (s.ordinary.openDerived.level n).inverse (s.properOpen.val.openDerived.level n).inverse
      (s.siteX.image.level n).inverse (s.siteZ.image.level n).inverseFactors
      (s.ordinary.openDerived.level n).inverseFactors
      (s.properOpen.val.openDerived.level n).inverseFactors
      (s.siteX.image.level n).inverseFactors
      (s.comparison.openSquare.level n) (s.comparison.openSquare.derivedLevel n)
      (s.comparison.openSquare.property.2.2.1 n)
  · intro Q
    rw [Adjunction.homEquiv_unit]
    apply HomologicalComplex.hom_ext
    intro i
    have hu := unit_mateEquiv (s.ordinary.val.levelOpenAdjunction n)
      (s.properOpen.val.levelOpenAdjunction n) α (Q.X i)
    rw [hm] at hu
    exact hu.symm

end OpenSquare

end WeilConjectures.ExceptionalIntegralReconstruction

namespace WeilConjectures.ExceptionalIntegralReconstruction.OpenSquare

section Extension

variable {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]

/-- The comparison of complexes of a composite functor with itself is the identity. -/
theorem mapHomologicalComplexCompIso_refl_hom_app (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₄)
    [F.Additive] [G.Additive] (K : CochainComplex C₁ ℤ) :
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).hom.app K =
      𝟙 _ := by
  ext i
  simp [Functor.mapHomologicalComplexCompIso]

variable [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
  [HasDerivedCategory C₄]

/-- An isomorphism of composites of exact functors, on the image of a cochain complex, through
the composition isomorphisms of the induced functors on derived categories. -/
theorem extension_fac (F₁ : C₁ ⥤ C₂) (G₁ : C₂ ⥤ C₄) (F₂ : C₁ ⥤ C₃) (G₂ : C₃ ⥤ C₄)
    [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
    (e : F₁ ⋙ G₁ ≅ F₂ ⋙ G₂) (K : CochainComplex C₁ ℤ) :
    (F₁.mapDerivedCategoryCompIso G₁).hom.app (DerivedCategory.Q.obj K) ≫
        (Functor.mapDerivedCategoryNatIso e).hom.app (DerivedCategory.Q.obj K) ≫
        (F₂.mapDerivedCategoryCompIso G₂).inv.app (DerivedCategory.Q.obj K) ≫
        G₂.mapDerivedCategory.map (F₂.mapDerivedCategoryFactors.hom.app K) ≫
        G₂.mapDerivedCategoryFactors.hom.app ((F₂.mapHomologicalComplex (.up ℤ)).obj K) =
      G₁.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.hom.app K) ≫
        G₁.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K) := by
  have h₂ := Functor.mapDerivedCategoryCompIso_fac F₂ G₂ K
  simp only [mapHomologicalComplexCompIso_refl_hom_app] at h₂
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h₂
  rw [h₂, Functor.mapDerivedCategoryNatIso_fac, Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  simp [mapHomologicalComplexCompIso_refl_hom_app]

/-- The inverse composition isomorphism on bounded below derived categories is the restriction
of the composition isomorphism on unbounded derived categories. -/
theorem ι_map_mapDerivedCategoryPlusCompIso_inv_app (F₁ : C₁ ⥤ C₂) (G₁ : C₂ ⥤ C₄)
    [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    (K : DerivedCategory.Plus C₁) :
    DerivedCategory.Plus.ι.map ((F₁.mapDerivedCategoryPlusCompIso G₁).inv.app K) =
      (F₁.mapDerivedCategoryCompIso G₁).hom.app (DerivedCategory.Plus.ι.obj K) := by
  rw [← cancel_epi (DerivedCategory.Plus.ι.map ((F₁.mapDerivedCategoryPlusCompIso G₁).hom.app K)),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Functor.ι_map_mapDerivedCategoryPlusCompIso_hom_app, Iso.inv_hom_id_app]
  rfl

end Extension

end WeilConjectures.ExceptionalIntegralReconstruction.OpenSquare
