module

public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.TwistPullback

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)] {X Y : Scheme.{u}}
  [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (f : X ⟶ Y)

/-- The identifications `Λ(m) ≅ (μₙ ⊗ Λ)^{⊗ m}[0]` are compatible with the derived pullbacks. -/
lemma leftDerivedUpperStar_map_tateTwistObjectIsoSingleFunctor (m : ℤ) :
    (L((f)^*[ModuleCat.{u + 1} Λ])).map (tateTwistObjectIsoSingleFunctor Λ Y m).hom ≫
        (singleFunctorCompLeftDerivedUpperStarIso _ f).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map
            ((upperStarComp _ f _ _ (comp_toInvertibleExponentBase (Λ := Λ) f).symm).inv.app
              ((tateSheafTensorInverse Λ).zpow m)) =
      (leftDerivedUpperStarTateTwistObjectIso Λ f m).hom ≫
        (tateTwistObjectIsoSingleFunctor Λ X m).hom := by
  have hπ := (comp_toInvertibleExponentBase (Λ := Λ) f).symm
  have hσ : (upperStarComp _ f _ _ hπ).hom.app ((tateSheafTensorInverse Λ).zpow m) ≫
      (f)^*[ModuleCat.{u + 1} Λ].map (𝟙 _) ≫
        (upperStarComp _ f _ _ hπ).inv.app ((tateSheafTensorInverse Λ).zpow m) = 𝟙 _ := by
    simp
  have hG := leftDerivedUpperStar_map_singleFunctor_comp (ModuleCat.{u + 1} Λ) f _ _ hπ _
    (𝟙 _) (𝟙 _) _ hσ
  have n := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f _ _ hπ).inv.naturality
    ((tateSheafTensorInverse Λ).zpowSingleFunctorIso m).hom
  simp only [tateTwistObjectIsoSingleFunctor, leftDerivedUpperStarTateTwistObjectIso,
    pullbackIntTensorFamilyCopyIso, pullbackIntTensorFamilyIso, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.comp_map,
    CategoryTheory.Functor.map_id] at hG n ⊢
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hG
  erw [hG, reassoc_of% n]
  rfl

end AlgebraicGeometry.Etale
