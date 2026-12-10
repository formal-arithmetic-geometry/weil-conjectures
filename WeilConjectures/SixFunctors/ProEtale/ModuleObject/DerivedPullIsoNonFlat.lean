/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsPullCounit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedPullIsoCompNatIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullCube

/-!
# The two derived (Pull) isomorphisms agree for flat coefficient changes

Let `a : Λ ⟶ Λ'` be a morphism of commutative condensed rings such that every coefficient change
`a_X : Λ_X ⟶ Λ'_X` is flat, and `f : X ⟶ Y` a morphism of schemes. The isomorphism
`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso a f`, defined for every `a` by left
deriving the underived (Pull) isomorphism, is the derived (Pull) isomorphism
`ProEtale.CondensedRing.derivedPullIso a f`, defined as a conjugate along the derived adjunctions
(`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso_eq_derivedPullIso`). Consequently the
two derived (Push) comparisons agree
(`ProEtale.CondensedRing.derivedUpperStarExtendScalarsPushHom_eq_derivedPushHom`).

Both isomorphisms are characterised by their composites with the counits of the left derived
functors on the image of the homotopy category; a morphism into `LF₁ ⋙ LF₂`, for exact `F₁`, `F₂`,
is determined by these composites (`Functor.leftDerivedFunctor_comp_hom_ext`).
-/

@[expose] public section

universe u wC wD wE vC vD vE uC uD uE

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Obj

namespace CategoryTheory.Functor

open Abelian

variable {C : Type uC} {D : Type uD} {E : Type uE} [Category.{vC} C] [Category.{vD} D]
  [Category.{vE} E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wE} E]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCountableCoproducts C]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [HasFunctorialFlatResolution C]
  [MonoidalCategory D] [MonoidalPreadditive D] [HasCountableCoproducts D]
  [HasColimitsOfShape ℤ D] [HasExactColimitsOfShape ℤ D]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : D), PreservesColimitsOfShape ℤ ((curriedTensor D).obj X)]
  [∀ (X : D), PreservesColimitsOfShape ℤ ((curriedTensor D).flip.obj X)]
  [HasFunctorialFlatResolution D]
  (F₁ : C ⥤ D) [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  (F₂ : D ⥤ E) [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- For exact functors `F₁` and `F₂`, a natural transformation into `LF₁ ⋙ LF₂` is determined by
its composites with the composite counit `LF₂ (LF₁ (Qh K)) ⟶ LF₂ (Qh (F₁ K)) ⟶ Qh (F₂ (F₁ K))`. -/
lemma leftDerivedFunctor_comp_hom_ext {H : DerivedCategory C ⥤ DerivedCategory E}
    {α β : H ⟶ F₁.leftDerivedFunctor ⋙ F₂.leftDerivedFunctor}
    (h : ∀ K : HomotopyCategory C (.up ℤ),
      α.app (DerivedCategory.Qh.obj K) ≫
          F₂.leftDerivedFunctor.map (F₁.leftDerivedFunctorCounit.app K) ≫
          F₂.leftDerivedFunctorCounit.app ((F₁.mapHomotopyCategory (.up ℤ)).obj K) =
        β.app (DerivedCategory.Qh.obj K) ≫
          F₂.leftDerivedFunctor.map (F₁.leftDerivedFunctorCounit.app K) ≫
          F₂.leftDerivedFunctorCounit.app ((F₁.mapHomotopyCategory (.up ℤ)).obj K)) :
    α = β := by
  rw [← cancel_mono (F₁.leftDerivedFunctorCompIso F₂).inv]
  refine leftDerived_ext _ (F₁ ⋙ F₂).leftDerivedFunctorCounit
    (HomotopyCategory.quasiIso C (.up ℤ)) _ _ _ (NatTrans.ext (funext fun K ↦ ?_))
  have k : (F₁.leftDerivedFunctorCompIso F₂).inv.app (DerivedCategory.Qh.obj K) ≫
      (F₁ ⋙ F₂).leftDerivedFunctorCounit.app K =
        F₂.leftDerivedFunctor.map (F₁.leftDerivedFunctorCounit.app K) ≫
          F₂.leftDerivedFunctorCounit.app ((F₁.mapHomotopyCategory _).obj K) := by
    rw [← leftDerivedFunctorCompIso_hom_app_comp_counit, Iso.inv_hom_id_app_assoc]
  simpa [k] using h K

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  [∀ X : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a X))]
  {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For a flat coefficient change `a`, the (Pull) isomorphism obtained by left deriving the
underived (Pull) is the derived (Pull) isomorphism defined as a conjugate. -/
theorem derivedUpperStarExtendScalarsIso_eq_derivedPullIso :
    derivedUpperStarExtendScalarsIso a f = derivedPullIso a f := by
  -- Reuse the tensor instances when specializing the generic lemmas.
  have (T : Scheme.{u}) (R : Sheaf (ProEt.topology T) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
      (M : Mod (Sheaf (ProEt.topology T) Ab.{u + 1}) R) :
      PreservesColimitsOfShape ℤ ((curriedTensor _).obj M) := inferInstance
  have (T : Scheme.{u}) (R : Sheaf (ProEt.topology T) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
      (M : Mod (Sheaf (ProEt.topology T) Ab.{u + 1}) R) :
      PreservesColimitsOfShape ℤ ((curriedTensor _).flip.obj M) := inferInstance
  have (T : Scheme.{u}) (R : Sheaf (ProEt.topology T) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
      (P Q S U : GradedObject ℤ (Mod (Sheaf (ProEt.topology T) Ab.{u + 1}) R)) :
      GradedObject.HasTensor₄ObjExt P Q S U := inferInstance
  have (T : Scheme.{u}) (R : Sheaf (ProEt.topology T) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
      (P Q S : GradedObject ℤ (Mod (Sheaf (ProEt.topology T) Ab.{u + 1}) R)) :
      GradedObject.HasGoodTensor₁₂Tensor P Q S := inferInstance
  have (T : Scheme.{u}) (R : Sheaf (ProEt.topology T) Ab.{u + 1}) [MonObj R] [IsCommMonObj R]
      (P Q S : GradedObject ℤ (Mod (Sheaf (ProEt.topology T) Ab.{u + 1}) R)) :
      GradedObject.HasGoodTensorTensor₂₃ P Q S := inferInstance
  refine Iso.ext (Functor.leftDerivedFunctor_comp_hom_ext
    (Mod.extendScalars (coefficientMap a Y)) (f)^*⟦Λ'⟧ fun K ↦ ?_)
  rw [derivedPullIso_eq_leftDerivedFunctorCompNatIso,
    Functor.leftDerivedFunctorCompNatIso_hom_app_comp_counit]
  have h := derivedUpperStarExtendScalarsIso_hom_app_comp_counit a f K
  refine (cancel_mono (DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
    (Iso.refl (Mod.extendScalars (coefficientMap a Y) ⋙ (f)^*⟦Λ'⟧)) (.up ℤ)).hom.app K))).1 ?_
  simp only [Category.assoc]
  rw [h]
  simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- For a flat coefficient change `a`, the (Push) comparison obtained as the mate of the left
derived (Pull) is the derived (Push) comparison `derivedPushHom a f`. -/
theorem derivedUpperStarExtendScalarsPushHom_eq_derivedPushHom :
    derivedUpperStarExtendScalarsPushHom a f = derivedPushHom a f := by
  rw [derivedPushHom_eq_mateEquiv, derivedUpperStarExtendScalarsPushHom,
    derivedUpperStarExtendScalarsIso_eq_derivedPullIso]

end AlgebraicGeometry.ProEtale.CondensedRing
