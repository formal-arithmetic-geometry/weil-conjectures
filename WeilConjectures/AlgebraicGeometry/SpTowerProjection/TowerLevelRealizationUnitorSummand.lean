/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensorSections
public import WeilConjectures.AlgebraicGeometry.RingedTopoiCanonicalTensorPullbackLeftUnitor
public import WeilConjectures.Tactic.TransportExact

/-!
# The realization of the left unitor of complexes on a total summand
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace CategoryTheory

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [MonoidalCategory 𝒜]
  {ℬ : Type*} [Category* ℬ] [Abelian ℬ] [MonoidalCategory ℬ]
  [MonoidalPreadditive 𝒜] [MonoidalPreadditive ℬ]
  [HasCoproducts.{0} 𝒜] [HasCoproducts.{0} ℬ]
  (L : 𝒜 ⥤ ℬ) [L.Additive]
  (e : ∀ X Y : 𝒜, L.obj (X ⊗ Y) ≅ L.obj X ⊗ L.obj Y)
  [∀ (X₁ X₂ : GradedObject ℤ 𝒜), GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} 𝒜) ((curriedTensor 𝒜).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ 𝒜), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ 𝒜), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- `ιMapBifunctor_tensorPullbackTotal_map_leftUnitor_hom_f` for a total tensor comparison `α`,
written as an isomorphism of bifunctors, whose component at `(𝟙_, P)` is
`tensorPullbackTotal`. -/
theorem ιMapBifunctor_totalTensorIso_hom_app_map_leftUnitor_hom_f
    (he : ∀ {X X' Y Y' : 𝒜} (f : X ⟶ X') (g : Y ⟶ Y'),
      L.map (f ⊗ₘ g) ≫ (e X' Y').hom = (e X Y).hom ≫ (L.map f ⊗ₘ L.map g))
    [∀ K₁ K₂ : CochainComplex 𝒜 ℤ, K₁.HasMapBifunctor K₂ (curriedTensor 𝒜)]
    [∀ K₁ K₂ : CochainComplex ℬ ℤ, K₁.HasMapBifunctor K₂ (curriedTensor ℬ)]
    (α : (L.mapHomologicalComplex (.up ℤ)).prod (L.mapHomologicalComplex (.up ℤ)) ⋙
        Functor.uncurry.obj ((curriedTensor ℬ).map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ)) ≅
      Functor.uncurry.obj ((curriedTensor 𝒜).map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ)) ⋙
        L.mapHomologicalComplex (.up ℤ))
    (P : CochainComplex 𝒜 ℤ)
    (hα : α.hom.app (𝟙_ _, P) = tensorPullbackTotal L e he (𝟙_ _) P) (k : ℤ) (hk : 0 + k = k) :
    CochainComplex.ιMapBifunctor ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj (𝟙_ _))
        ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) (curriedTensor ℬ) 0 k k hk ≫
      (α.hom.app (𝟙_ _, P) ≫ (L.mapHomologicalComplex (ComplexShape.up ℤ)).map (λ_ P).hom).f k =
    (e _ (P.X k)).inv ≫
      L.map (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ 𝒜)).hom ▷ P.X k) ≫
        (λ_ (P.X k)).hom) := by
  rw [hα]
  exact ιMapBifunctor_tensorPullbackTotal_map_leftUnitor_hom_f L e he P k hk

end CategoryTheory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

attribute [local instance] SheafOfModules.isMonoidal_W_independentCoefficients
  SheafOfModules.monoidalCategory

/-- On the summand of degree `(0, k)`, the total tensor comparison of the realization followed by
the realization of the left unitor of complexes is the inverse realization tensor comparison
followed by the realization of the left unitor of `P.X k`. -/
theorem ιMapBifunctor_realizationTotalTensorIso_hom_app_leftUnitor_f
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (k : ℤ) (hk : 0 + k = k) :
    CochainComplex.ιMapBifunctor (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex
          (.up ℤ)).obj (𝟙_ (HomologicalComplex _ (.up ℤ))))
        (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)
        (curriedTensor _) 0 k k hk ≫
      ((realizationTotalTensorIso T A).hom.app (𝟙_ _, P) ≫
        ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
          (λ_ P).hom).f k =
    (realizationTensorComponent T A
          (((HomologicalComplex.single _ (.up ℤ) 0).obj (𝟙_ _)).X 0) (P.X k)).inv ≫
        (finiteCoefficientIntrinsicRealization T A).map
          (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ _)).hom ▷ P.X k) ≫
            (λ_ (P.X k)).hom) := by
  have h := ιMapBifunctor_totalTensorIso_hom_app_map_leftUnitor_hom_f
    (finiteCoefficientIntrinsicRealization T A) (realizationTensorComponent T A)
    (fun f g ↦ (realizationTensorIso T A).hom.naturality (Prod.mkHom f g))
    (realizationTotalTensorIso T A) P (realizationTotalTensorIso_hom_app T A _ P) k hk
  transport_exact h


/-- On the summand of degree `(0, k)`, the chain map `Y₀ ⊗ F P ⟶ F P` induced by the left unitor
of complexes through an identification `c` of the realization of the unit complex with `Y₀` is
`c⁻¹ ⊗ 1`, followed by the inverse realization tensor comparison and the realization of the left
unitor of `P.X k`. -/
theorem tensorSummand_realizationUnitorChain
    (Y₀ : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology T) (proEtaleConstantRing T A)) ℤ)
    (c : ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj
      (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)) ≅ Y₀)
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (k : ℤ) (hk : 0 + k = k) :
    WeilConjectures.SemilinearSections.tensorSummand.{u + 1, u, u + 1} (ProEt.topology T)
        (proEtaleConstantRing T A) Y₀
        (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)
        0 k k hk ≫
      ((WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
        (proEtaleConstantRing T A)).map (Prod.mkHom c.inv (𝟙 _))).f k ≫
      ((realizationTotalTensorIso T A).hom.app (𝟙_ _, P) ≫
        ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
          (λ_ P).hom).f k =
    WeilConjectures.SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} (ProEt.topology T)
          (proEtaleConstantRing T A) (c.inv.f 0) (𝟙 _) ≫
        (realizationTensorComponent T A
          (((HomologicalComplex.single _ (.up ℤ) 0).obj (𝟙_ _)).X 0) (P.X k)).inv ≫
        (finiteCoefficientIntrinsicRealization T A).map
          (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ _)).hom ▷ P.X k) ≫
            (λ_ (P.X k)).hom) := by
  have h₁ : WeilConjectures.SemilinearSections.tensorSummand.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) Y₀
        (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex
          (.up ℤ)).obj P) 0 k k hk ≫
        ((WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
          (proEtaleConstantRing T A)).map (Prod.mkHom c.inv (𝟙 _))).f k =
      WeilConjectures.SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} (ProEt.topology T)
          (proEtaleConstantRing T A) (c.inv.f 0) (𝟙 _) ≫
        CochainComplex.ιMapBifunctor
          (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex
            (.up ℤ)).obj (𝟙_ (HomologicalComplex _ (.up ℤ))))
          (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex
            (.up ℤ)).obj P) (curriedTensor _) 0 k k hk := by
    simp only [WeilConjectures.SemilinearSections.tensorSummand,
      WeilConjectures.SemilinearSections.totalTensor,
      WeilConjectures.coefficientTotalTensor, WeilConjectures.SemilinearSections.ordinaryTensorHom,
      Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
    simp only [Functor.map₂HomologicalComplex]
    erw [HomologicalComplex.ι_mapBifunctorMap]
    simp [MonoidalCategory.tensorHom_id]
  rw [reassoc_of% h₁, ιMapBifunctor_realizationTotalTensorIso_hom_app_leftUnitor_f]
  rfl

end AlgebraicGeometry.ProEtale
