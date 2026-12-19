/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.RingedTopoiCanonicalTensorPullback
public import WeilConjectures.Algebra.Homology.MonoidalLeftUnitor

/-!
# The total tensor comparison of an additive functor and the left unitor

For an additive functor `L` with an ordinary tensor comparison `e : L(X ⊗ Y) ≅ L X ⊗ L Y`, the
chain map `L 𝟙 ⊗ L P ⟶ L(𝟙 ⊗ P) ⟶ L P` given by the total tensor comparison
`CategoryTheory.tensorPullbackTotal` and `L` of the left unitor of complexes is, on the summand
of degree `(0, k)`, the inverse of `e` followed by `L` of the left unitor of `P.X k`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [MonoidalCategory 𝒜]
  {ℬ : Type*} [Category* ℬ] [Abelian ℬ] [MonoidalCategory ℬ]
  [MonoidalPreadditive 𝒜] [MonoidalPreadditive ℬ]
  [HasCoproducts.{0} 𝒜] [HasCoproducts.{0} ℬ]
  (L : 𝒜 ⥤ ℬ) [L.Additive]
  (e : ∀ X Y : 𝒜, L.obj (X ⊗ Y) ≅ L.obj X ⊗ L.obj Y)

/-- On a total summand, `tensorPullbackTotal` is the inverse ordinary comparison followed by `L`
of the summand inclusion. -/
@[reassoc]
theorem ιMapBifunctor_tensorPullbackTotal_f
    (he : ∀ {X X' Y Y' : 𝒜} (f : X ⟶ X') (g : Y ⟶ Y'),
      L.map (f ⊗ₘ g) ≫ (e X' Y').hom = (e X Y).hom ≫ (L.map f ⊗ₘ L.map g))
    (P Q : CochainComplex 𝒜 ℤ) (p q k : ℤ) (h : p + q = k) :
    CochainComplex.ιMapBifunctor ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
        ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) (curriedTensor ℬ) p q k h ≫
      (tensorPullbackTotal L e he P Q).f k =
    (e (P.X p) (Q.X q)).inv ≫
      L.map (CochainComplex.ιMapBifunctor P Q (curriedTensor 𝒜) p q k h) := by
  dsimp only [tensorPullbackTotal, tensorPullbackTotalComponent]
  exact HomologicalComplex.ι_mapBifunctorDesc _ p q h

variable [∀ (X₁ X₂ : GradedObject ℤ 𝒜), GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} 𝒜) ((curriedTensor 𝒜).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ 𝒜), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ 𝒜), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- On the summand of degree `(0, k)`, the total tensor comparison of `L` followed by `L` of the
left unitor of complexes is the inverse ordinary comparison followed by `L` of the left unitor of
`P.X k`. -/
theorem ιMapBifunctor_tensorPullbackTotal_map_leftUnitor_hom_f
    (he : ∀ {X X' Y Y' : 𝒜} (f : X ⟶ X') (g : Y ⟶ Y'),
      L.map (f ⊗ₘ g) ≫ (e X' Y').hom = (e X Y).hom ≫ (L.map f ⊗ₘ L.map g))
    (P : CochainComplex 𝒜 ℤ) (k : ℤ) (hk : 0 + k = k) :
    CochainComplex.ιMapBifunctor ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj (𝟙_ _))
        ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) (curriedTensor ℬ) 0 k k hk ≫
      (tensorPullbackTotal L e he (𝟙_ _) P ≫
        (L.mapHomologicalComplex (ComplexShape.up ℤ)).map (λ_ P).hom).f k =
    (e _ (P.X k)).inv ≫
      L.map (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ 𝒜)).hom ▷ P.X k) ≫
        (λ_ (P.X k)).hom) := by
  rw [HomologicalComplex.comp_f, ιMapBifunctor_tensorPullbackTotal_f_assoc,
    Functor.mapHomologicalComplex_map_f, ← L.map_comp]
  congr 2
  exact HomologicalComplex.ιTensorObj_leftUnitor_hom_f P k

end CategoryTheory
