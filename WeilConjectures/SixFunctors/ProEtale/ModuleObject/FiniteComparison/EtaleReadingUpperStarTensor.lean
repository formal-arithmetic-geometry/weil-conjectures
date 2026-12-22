/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

import WeilConjectures.AlgebraicGeometry.CanonicalFiniteCoefficientPullTensor
import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginProjectionComparison
public import WeilConjectures.CategoryTheory.Adjunction.ComparisonCompatibleComp
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.TensorIsoOfMonoidal
public import WeilConjectures.PoincareDuality.Biduality.TensorTransposeComp
import WeilConjectures.SixFunctors.ProEtale.Adic.AdicProjectionFormulaAux
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerStarProjComparison
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.MonoidalLeftDerived
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ModEquivalenceMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarDerived
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarTensor

/-!
# The pullback comparison of the étale reading is monoidal

The étale reading `ρ = Rν_* ∘ Φ` of condensed `𝒪_E ⧸ ℓⁿ`-module objects
(`ProEtale.CondensedRing.ambientEtaleReading`) has a pullback comparison
`Lf^* ρ_Y A ⟶ ρ_X Lf^* A` (`ProEtale.CondensedRing.ambientEtaleReadingUpperStarMap`), the base
change morphism of `Rν_*` followed by the commutation of `Φ` with the pullbacks. It intertwines the
lax tensor structure of `ρ` (`ProEtale.CondensedRing.ambientEtaleReadingTensorMap`) with the
tensor comparisons of the pullbacks
(`ProEtale.CondensedRing.ambientEtaleReadingTensorMap_upperStar`).

## Main results

- `CategoryTheory.Adjunction.map_tensorTranspose_comp_mateEquiv_app_comp_map`: for adjunctions
  `N ⊣ R` with tensor isomorphisms of the left adjoints, the base change morphism `F R ⟶ R' F'`
  mate to a commutation `N ⋙ F' ≅ F ⋙ N'` compatible with the tensor comparisons of `F` and `F'`
  intertwines the transposed tensor maps of the right adjoints with these comparisons.
- `ProEtale.comparisonCompatible_derivedComparisonUpperStarUpperStarIso`: the commutation of
  `D(ν^*)` with the derived pullbacks is compatible with the tensor comparisons.
- `ProEtale.comparisonCompatible_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso`: the
  commutation of `D(Φ)` with the derived pullbacks is compatible with the tensor comparisons.

## Implementation details

The tensor map of `ρ` is the transposed tensor map of `ν^* ⊣ Rν_*`, followed by the tensor
isomorphism of `D(Φ)` (`CategoryTheory.Adjunction.tensorTranspose_comp_symm_toAdjunction`); the
statement then follows from the two compatibilities above. The second one is stated again at
`𝒪_E ⧸ ℓⁿ` in the terms of the main statement (`ProEtale.CondensedRing.`
`comparisonCompatible_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso'`): comparing
directly the general statement with the main statement makes the unifier unfold the derived
categories, whose instances are found along different paths.
-/

@[expose] public section

universe u' u u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

open MonoidalCategory _root_.CategoryTheory.Functor

section TensorTranspose

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) (δ : L.TensorIso)

/-- `tensorTranspose` is natural in both variables. -/
@[reassoc]
lemma tensorTranspose_naturality {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B') :
    (G.map f ⊗ₘ G.map g) ≫ adj.tensorTranspose δ A' B' =
      adj.tensorTranspose δ A B ≫ G.map (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, tensorTranspose_natural_right,
    tensorTranspose_natural_left_assoc, ← G.map_comp, ← MonoidalCategory.tensorHom_def]

end TensorTranspose

section ComparisonCompatible

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
  {F : D ⥤ C} {F' : D' ⥤ C'} {N_D : D ⥤ D'} {N_C : C ⥤ C'} {R_D : D' ⥤ D} {R_C : C' ⥤ C}
  (adj_D : N_D ⊣ R_D) (adj_C : N_C ⊣ R_C) {α : N_D ⋙ F' ≅ F ⋙ N_C}
  {φ : (postcompose₂.obj F).obj (curriedTensor D) ⟶
    (((whiskeringLeft₂ C).obj F).obj F).obj (curriedTensor C)}
  {φ' : (postcompose₂.obj F').obj (curriedTensor D') ⟶
    (((whiskeringLeft₂ C').obj F').obj F').obj (curriedTensor C')}
  {m_C : N_C.TensorIso} {m_D : N_D.TensorIso}

/-- The compatibility `ComparisonCompatible α φ φ' m_C m_D`, written with the inverses of the
tensor isomorphisms: `F' (m_D⁻¹) ≫ α ≫ N_C φ = φ' ≫ (α ⊗ α) ≫ m_C⁻¹`. -/
lemma ComparisonCompatible.map_inv_comp_hom_app_comp_map
    (H : ComparisonCompatible α φ φ' m_C m_D) (a b : D) :
    F'.map (m_D.iso a b).inv ≫ α.hom.app (a ⊗ b) ≫ N_C.map ((φ.app a).app b) =
      (φ'.app (N_D.obj a)).app (N_D.obj b) ≫ (α.hom.app a ⊗ₘ α.hom.app b) ≫
        (m_C.iso (F.obj a) (F.obj b)).inv := by
  have h := H a b
  dsimp at h
  rw [← cancel_mono (m_C.iso (F.obj a) (F.obj b)).hom, Category.assoc, Category.assoc]
  erw [h, Iso.hom_inv_id_app_assoc, ← F'.map_comp_assoc, Iso.inv_hom_id]
  rw [F'.map_id, Category.id_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, MonoidalCategory.tensorHom_def]
  rfl

/-- **The base change morphism of monoidal adjunctions is monoidal.** Let `N_D ⊣ R_D` and
`N_C ⊣ R_C` be adjunctions with tensor isomorphisms `m_D`, `m_C` of the left adjoints, and let
`α : N_D ⋙ F' ≅ F ⋙ N_C` be compatible with the tensor comparisons `φ`, `φ'` of `F`, `F'`
(`CategoryTheory.Adjunction.ComparisonCompatible`). Then the base change morphism
`β : F R_D ⟶ R_C F'`, the mate of `α⁻¹`, intertwines the transposed tensor maps of the right
adjoints (`CategoryTheory.Adjunction.tensorTranspose`) with `φ` and `φ'`. -/
lemma map_tensorTranspose_comp_mateEquiv_app_comp_map
    (H : ComparisonCompatible α φ φ' m_C m_D) (A B : D') :
    F.map (adj_D.tensorTranspose m_D A B) ≫ (mateEquiv adj_D adj_C α.inv).app (A ⊗ B) ≫
        R_C.map ((φ'.app A).app B) =
      (φ.app (R_D.obj A)).app (R_D.obj B) ≫
        ((mateEquiv adj_D adj_C α.inv).app A ⊗ₘ (mateEquiv adj_D adj_C α.inv).app B) ≫
        adj_C.tensorTranspose m_C (F'.obj A) (F'.obj B) := by
  apply (adj_C.homEquiv _ _).symm.injective
  have hβ (X : D') : N_C.map ((mateEquiv adj_D adj_C α.inv).app X) ≫
      adj_C.counit.app (F'.obj X) = α.inv.app (R_D.obj X) ≫ F'.map (adj_D.counit.app X) :=
    mateEquiv_counit adj_D adj_C α.inv X
  have hα := α.inv.naturality (adj_D.tensorTranspose m_D A B)
  have hD := adj_D.homEquiv_symm_tensorTranspose m_D A B
  have hC := adj_C.homEquiv_symm_tensorTranspose m_C (F'.obj A) (F'.obj B)
  have hφ₁ := NatTrans.congr_app (φ'.naturality (adj_D.counit.app A)) (N_D.obj (R_D.obj B))
  have hφ₂ := (φ'.app A).naturality (adj_D.counit.app B)
  have hH := H (R_D.obj A) (R_D.obj B)
  rw [homEquiv_counit] at hD hC
  dsimp at hα hφ₁ hφ₂ hH
  rw [homEquiv_counit, homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc, counit_naturality]
  rw [reassoc_of% (hβ (A ⊗ B)), reassoc_of% hα, ← F'.map_comp_assoc, hD, F'.map_comp_assoc,
    MonoidalCategory.tensorHom_def, F'.map_comp_assoc]
  dsimp only [Functor.id_obj]
  rw [hφ₂, reassoc_of% hφ₁]
  erw [hC, m_C.iso_hom_naturality_assoc]
  rw [tensorHom_comp_tensorHom, hβ, hβ]
  erw [reassoc_of% hH]
  rw [← MonoidalCategory.tensorHom_def_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app_assoc, MonoidalCategory.tensorHom_def]
  rfl

end ComparisonCompatible

end CategoryTheory.Adjunction

namespace CategoryTheory.Functor

open Limits Abelian MonoidalCategory

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesFlat] [F.IsLeftAdjoint] [F.Monoidal]

/-- The tensor comparison of `LF`, transported along `LF ≅ D(F)`
(`CategoryTheory.Adjunction.tensorIsoOfIso`), is the tensor comparison of `D(F)`. -/
lemma tensorIsoOfIso_leftDerivedTensorComparison :
    Adjunction.tensorIsoOfIso (asIso F.leftDerivedTensorComparison)
        F.leftDerivedFunctorIsoMapDerivedCategory =
      asIso F.mapDerivedCategoryTensorComparison := by
  ext K M
  rw [Adjunction.tensorIsoOfIso_hom_app_app, asIso_hom, asIso_hom,
    mapDerivedCategoryTensorComparison_app_app, MonoidalCategory.tensorHom_def]
  rfl

/-- For an equivalence `F` whose comonoidal structure is `τ`, the tensor isomorphism of `D(F)`
deduced from `τ` is the tensor comparison of `D(F)`. -/
lemma mapDerivedCategoryTensorIsoOfTensorIso_eq_asIso [F.IsEquivalence] (τ : F.TensorIso)
    (hτ : ∀ X Y : C, (τ.iso X Y).hom = OplaxMonoidal.δ F X Y) :
    F.mapDerivedCategoryTensorIsoOfTensorIso τ = asIso F.mapDerivedCategoryTensorComparison := by
  ext K M
  exact mapDerivedCategoryTensorIsoOfTensorIso_iso_hom F τ hτ K M

section Square

variable {E : Type u₃} [Category.{u + 1} E] [Abelian E] [IsGrothendieckAbelian.{u + 1} E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalClosed E] [BraidedCategory E]
  [HasFunctorialFlatResolution E]
  {D' : Type u₄} [Category.{u + 1} D'] [Abelian D'] [IsGrothendieckAbelian.{u + 1} D']
  [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalClosed D'] [BraidedCategory D']
  [HasFunctorialFlatResolution D']
  (F₁ : C ⥤ D) [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₁.PreservesFlat] [F₁.IsLeftAdjoint] [F₁.Monoidal]
  (F₂ : D ⥤ E) [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [F₂.PreservesFlat] [F₂.IsLeftAdjoint] [F₂.Monoidal]
  (G₁ : C ⥤ D') [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₁.PreservesFlat] [G₁.IsLeftAdjoint] [G₁.Monoidal]
  (G₂ : D' ⥤ E) [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]
  [G₂.PreservesFlat] [G₂.IsLeftAdjoint] [G₂.Monoidal]

omit [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalClosed E] [BraidedCategory E]
  [HasFunctorialFlatResolution E] [F₁.PreservesFlat] [F₁.IsLeftAdjoint] [F₁.Monoidal]
  [F₂.PreservesFlat] [F₂.IsLeftAdjoint] [F₂.Monoidal] [G₁.PreservesFlat] [G₁.IsLeftAdjoint]
  [G₁.Monoidal] [G₂.PreservesFlat] [G₂.IsLeftAdjoint] [G₂.Monoidal] in
/-- The isomorphism `LG₁ ⋙ LG₂ ≅ LF₁ ⋙ LF₂` induced by `τ : G₁ ⋙ G₂ ≅ F₁ ⋙ F₂`
(`CategoryTheory.Functor.leftDerivedFunctorCompNatIso`), transported to
`LG₁ ⋙ D(G₂) ≅ D(F₁) ⋙ LF₂` along `LF ≅ D(F)`, is induced by `D(τ)`. -/
lemma leftDerivedFunctorCompNatIso_transport (τ : G₁ ⋙ G₂ ≅ F₁ ⋙ F₂) :
    isoWhiskerLeft G₁.leftDerivedFunctor G₂.leftDerivedFunctorIsoMapDerivedCategory.symm ≪≫
        leftDerivedFunctorCompNatIso F₁ F₂ G₁ G₂ τ ≪≫
        isoWhiskerRight F₁.leftDerivedFunctorIsoMapDerivedCategory F₂.leftDerivedFunctor =
      isoWhiskerRight G₁.leftDerivedFunctorIsoMapDerivedCategory G₂.mapDerivedCategory ≪≫
        mapDerivedCategoryCompIso G₁ G₂ ≪≫ mapDerivedCategoryNatIso τ ≪≫
        (mapDerivedCategoryCompIso F₁ F₂).symm ≪≫
        isoWhiskerLeft F₁.mapDerivedCategory F₂.leftDerivedFunctorIsoMapDerivedCategory.symm := by
  ext K
  simp only [leftDerivedFunctorCompNatIso, leftDerivedFunctorCompIso, leftDerivedFunctorNatIso,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, isoWhiskerLeft_inv, isoWhiskerRight_inv,
    whiskerLeft_app, whiskerRight_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← F₂.leftDerivedFunctorIsoMapDerivedCategory.inv.naturality, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]

end Square

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open CategoryTheory

open scoped CategoryTheory.Obj

section Comparison

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] [Etale.UpperStarPreservesFlat A]
  [ProEtale.UpperStarPreservesFlat A] [∀ X : Scheme.{u}, (ν^*(X)[A]).PreservesFlat]
  {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The commutation `D(ν^*) ⋙ Lg^* ≅ Lg^* ⋙ D(ν^*)` of the comparison with the derived pullbacks
(`ProEtale.derivedComparisonUpperStarUpperStarIso`) is compatible with the tensor comparisons of
the derived pullbacks of étale and pro-étale sheaves and of `D(ν^*)`. -/
lemma comparisonCompatible_derivedComparisonUpperStarUpperStarIso :
    Adjunction.ComparisonCompatible (derivedComparisonUpperStarUpperStarIso A g)
      (Etale.leftDerivedUpperStarTensorComparison A g)
      (ProEtale.leftDerivedUpperStarTensorComparison A g)
      (asIso (ν^*(Z)[A]).mapDerivedCategoryTensorComparison)
      (asIso (ν^*(Y)[A]).mapDerivedCategoryTensorComparison) := by
  have H := (comparisonCompatible_leftDerivedComparisonUpperStarCompUpperStarIso A g).transport
    (ν^*(Z)[A]).leftDerivedFunctorIsoMapDerivedCategory
    (ν^*(Y)[A]).leftDerivedFunctorIsoMapDerivedCategory
  rwa [leftDerivedComparisonUpperStarCompUpperStarIso_transport,
    Functor.tensorIsoOfIso_leftDerivedTensorComparison,
    Functor.tensorIsoOfIso_leftDerivedTensorComparison] at H

end Comparison

section FiniteCoefficient

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (T : Type) [TopologicalSpace T] [CommRing T]
  [IsTopologicalRing T] [DiscreteTopology T] [Finite T]

/-- For a section-normalized monoidal structure on the finite-coefficient comparison `Φ`, the
comonoidal structure of `Φ` is the tensor isomorphism `finiteCoefficientModEquivalenceTensorIso`. -/
lemma finiteCoefficientModEquivalenceTensorIso_iso_hom_eq_δ (Z : Scheme.{u})
    (m : (finiteCoefficientModEquivalence Z T).functor.Monoidal)
    (hm : CanonicalFiniteTensorNormalized T Z m)
    (A B : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Z)) :
    letI := m
    (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso Z T) A B).hom =
      Functor.OplaxMonoidal.δ (finiteCoefficientModEquivalence Z T).functor A B := by
  let := m
  rw [← cancel_epi (Functor.LaxMonoidal.μ (finiteCoefficientModEquivalence Z T).functor A B),
    Functor.Monoidal.μ_δ,
    μ_eq_finiteCoefficientModEquivalenceTensorIso_inv T Z m hm]
  exact (Functor.TensorIso.iso (finiteCoefficientModEquivalenceTensorIso Z T) A B).inv_hom_id

/-- The commutation `Lf^* ⋙ D(Φ_X) ≅ D(Φ_Y) ⋙ Lf^*` of the derived comparison of the two
finite-coefficient models with the derived pullbacks
(`ProEtale.leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso`) is compatible with the
tensor comparisons of the derived pullbacks of module objects and of pro-étale sheaves, through
the tensor isomorphisms of `D(Φ)`. -/
lemma comparisonCompatible_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso :
    Adjunction.ComparisonCompatible
      (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).symm
      (CondensedRing.leftDerivedUpperStarTensor (Profinite.continuousMapRingObj T) f)
      (ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)
      ((finiteCoefficientModEquivalence X T).functor.mapDerivedCategoryTensorIsoOfTensorIso
        (finiteCoefficientModEquivalenceTensorIso X T))
      ((finiteCoefficientModEquivalence Y T).functor.mapDerivedCategoryTensorIsoOfTensorIso
        (finiteCoefficientModEquivalenceTensorIso Y T)) := by
  obtain ⟨mX, hX, -⟩ := canonicalFiniteCoefficientTensor T X
  obtain ⟨mY, hY, -⟩ := canonicalFiniteCoefficientTensor T Y
  have hτ := canonicalFiniteCoefficientPullTensor T f mX mY hX hY
  let := mX
  let := mY
  have := Functor.preservesFlat_of_isEquivalence_of_tensorIso _
    (finiteCoefficientModEquivalenceTensorIso X T)
  have := Functor.preservesFlat_of_isEquivalence_of_tensorIso _
    (finiteCoefficientModEquivalenceTensorIso Y T)
  have H := (Functor.comparisonCompatible_leftDerivedTensorComparison
    (finiteCoefficientModEquivalence Y T).functor
    (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)
    (CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)
    (finiteCoefficientModEquivalence X T).functor
    (upperStarFiniteCoefficientModEquivalenceIso f T)).transport
    (finiteCoefficientModEquivalence X T).functor.leftDerivedFunctorIsoMapDerivedCategory
    (finiteCoefficientModEquivalence Y T).functor.leftDerivedFunctorIsoMapDerivedCategory
  have he : Functor.isoWhiskerRight
        (finiteCoefficientModEquivalence Y T).functor.leftDerivedFunctorIsoMapDerivedCategory.symm
        _ ≪≫
      (Functor.leftDerivedFunctorCompNatIso _ _ _ _
        (upperStarFiniteCoefficientModEquivalenceIso f T)).symm ≪≫
      Functor.isoWhiskerLeft _
        (finiteCoefficientModEquivalence X T).functor.leftDerivedFunctorIsoMapDerivedCategory =
      (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).symm := by
    have h := NatTrans.congr_app (congrArg Iso.inv (Functor.leftDerivedFunctorCompNatIso_transport
      (finiteCoefficientModEquivalence Y T).functor
      (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)
      (CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)
      (finiteCoefficientModEquivalence X T).functor
      (upperStarFiniteCoefficientModEquivalenceIso f T)))
    ext K
    have hK := h K
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.assoc] at hK
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.assoc, leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso, Iso.trans_inv,
      Iso.symm_inv, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
      CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory,
      ProEtale.leftDerivedUpperStarIsoMapDerivedCategory]
    exact hK
  rw [he, Functor.tensorIsoOfIso_leftDerivedTensorComparison,
    Functor.tensorIsoOfIso_leftDerivedTensorComparison,
    ← CondensedRing.leftDerivedUpperStarTensor_eq_leftDerivedTensorComparison,
    ← ProEtale.leftDerivedUpperStarTensorComparison_eq_leftDerivedTensorComparison,
    ← Functor.mapDerivedCategoryTensorIsoOfTensorIso_eq_asIso _ _
      (finiteCoefficientModEquivalenceTensorIso_iso_hom_eq_δ T X mX hX),
    ← Functor.mapDerivedCategoryTensorIsoOfTensorIso_eq_asIso _ _
      (finiteCoefficientModEquivalenceTensorIso_iso_hom_eq_δ T Y mY hY)] at H
  exact H

end FiniteCoefficient

end AlgebraicGeometry.ProEtale

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

section Reading

variable (f : X ⟶ Y)

/-- The pullback comparison `Lf^* ρ_Y A ⟶ ρ_X Lf^* A` of the étale reading
`ρ = Rν_* ∘ Φ` (`ambientEtaleReading`): the base change morphism of `Rν_*` followed by the
commutation of `Φ` with the pullbacks. -/
noncomputable def ambientEtaleReadingUpperStarMap
    (A : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) Y.left))) :
    (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).obj
        ((ambientEtaleReading ℓ E n Y).obj A) ⟶
      (ambientEtaleReading ℓ E n X).obj
        ((L((f.left)^*⟦Profinite.integersModPowRingObj ℓ E n⟧)).obj A) :=
  (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
      f.left).app _ ≫
    (R(ν_*(X.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).map
      ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f.left
        (PadicAlgCl.integersModPow ℓ E n)).inv.app A)

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] in
/-- The case `T = 𝒪_E ⧸ ℓⁿ` of
`ProEtale.comparisonCompatible_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso`, stated
with the coefficients `integersModPowCoeff` and the derived pullback of module objects over
`(𝒪_E ⧸ ℓⁿ)̲` of the étale reading. -/
lemma comparisonCompatible_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso' :
    Adjunction.ComparisonCompatible
      (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f.left
        (PadicAlgCl.integersModPow ℓ E n)).symm
      (leftDerivedUpperStarTensor (Profinite.integersModPowRingObj ℓ E n) f.left)
      (ProEtale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)
      ((finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategoryTensorIsoOfTensorIso
          (finiteCoefficientModEquivalenceTensorIso X.left (PadicAlgCl.integersModPow ℓ E n)))
      ((finiteCoefficientModEquivalence Y.left
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategoryTensorIsoOfTensorIso
          (finiteCoefficientModEquivalenceTensorIso Y.left (PadicAlgCl.integersModPow ℓ E n))) :=
  comparisonCompatible_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f.left _

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] in
/-- **The pullback comparison of the étale reading is monoidal**: it intertwines the lax tensor
structure `ρ A ⊗ ρ B ⟶ ρ (A ⊗ B)` of the étale reading (`ambientEtaleReadingTensorMap`) with
the tensor comparisons of the derived pullbacks of étale sheaves and of module objects. -/
theorem ambientEtaleReadingTensorMap_upperStar
    (A B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) Y.left))) :
    (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)).map
        (ambientEtaleReadingTensorMap ℓ E n Y A B) ≫
      ambientEtaleReadingUpperStarMap ℓ E n f (A ⊗ B) ≫
      (ambientEtaleReading ℓ E n X).map
        (((leftDerivedUpperStarTensor (Profinite.integersModPowRingObj ℓ E n) f.left).app A).app
          B) =
    ((Etale.leftDerivedUpperStarTensorComparison
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left).app _).app _ ≫
      (ambientEtaleReadingUpperStarMap ℓ E n f A ⊗ₘ ambientEtaleReadingUpperStarMap ℓ E n f B) ≫
      ambientEtaleReadingTensorMap ℓ E n X _ _ := by
  have hA := Adjunction.map_tensorTranspose_comp_mateEquiv_app_comp_map
    (derivedComparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) Y.left)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) X.left)
    (comparisonCompatible_derivedComparisonUpperStarUpperStarIso _ f.left)
    ((finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor.obj A)
    ((finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor.obj B)
  have hB := (comparisonCompatible_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso'
    ℓ E n f).map_inv_comp_hom_app_comp_map A B
  rw [ambientEtaleReadingTensorMap, ambientEtaleReadingTensorMap, ambientEtaleReadingAdjunction,
    ambientEtaleReadingAdjunction, ambientEtaleReadingLeftAdjointTensorIso,
    ambientEtaleReadingLeftAdjointTensorIso, Adjunction.tensorTranspose_comp_symm_toAdjunction,
    Adjunction.tensorTranspose_comp_symm_toAdjunction, ambientEtaleReadingUpperStarMap,
    ambientEtaleReadingUpperStarMap, ambientEtaleReadingUpperStarMap, Functor.map_comp,
    Category.assoc, Category.assoc]
  erw [(rightDerivedComparisonBaseChange _ _).naturality_assoc]
  rw [← tensorHom_comp_tensorHom_assoc, Adjunction.tensorTranspose_naturality_assoc]
  erw [← reassoc_of% hA]
  refine congrArg (_ ≫ _ ≫ ·) ?_
  dsimp only [ambientEtaleReading, Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ hB

end Reading

end AlgebraicGeometry.ProEtale.CondensedRing
