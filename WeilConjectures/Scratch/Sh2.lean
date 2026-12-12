module

public import WeilConjectures.Scratch.Sh
public import WeilConjectures.Scratch.G1
public import WeilConjectures.SixFunctors.Etale.ScalarExtension.Monoidal
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.CompUnit

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ') [NeZero (ringChar Λ)]
  [NeZero (ringChar Λ')]

/-- The identifications `Λ' ⊗_Λ Λ_X(d) ≅ Λ'_X(d)` are compatible with the pullbacks. -/
lemma sheafExtendScalarsTateTwistSheafIso_hom_pullback {X Y : Scheme.{u}} (g : X ⟶ Y)
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X] [HasInvertibleExponent Λ Y]
    [HasInvertibleExponent Λ' Y] (d : ℕ) :
    (sheafExtendScalarsCompUpperStarIso ρ g).hom.app (tateTwistSheaf Λ Y d) ≫
      (Sheaf.extendScalars X.smallEtaleTopology ρ).map
        ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app
          ((tateSheafTensorInverse Λ).zpow d)) ≫
      (sheafExtendScalarsTateTwistSheafIso ρ X d).hom =
    (g)^*[ModuleCat.{u + 1} Λ'].map (sheafExtendScalarsTateTwistSheafIso ρ Y d).hom ≫
      (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app
        ((tateSheafTensorInverse Λ').zpow d) := by
  let β : ((toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ] ⋙
      Sheaf.extendScalars Y.smallEtaleTopology ρ) ⋙ (g)^*[ModuleCat.{u + 1} Λ'] ⟶
      (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ] ⋙
        Sheaf.extendScalars X.smallEtaleTopology ρ :=
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (sheafExtendScalarsCompUpperStarIso ρ g).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv _
  have h1 : NatTrans.IsMonoidal (sheafExtendScalarsCompUpperStarIso ρ g).hom := inferInstance
  have h2 : NatTrans.IsMonoidal
    (upperStarComp (ModuleCat.{u + 1} Λ) g _ _ (comp_toInvertibleExponentBase (Λ := Λ) g).symm).inv :=
    inferInstance
  have h3 : NatTrans.IsMonoidal (Functor.whiskerLeft
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (sheafExtendScalarsCompUpperStarIso ρ g).hom) := inferInstance
  have h4 : NatTrans.IsMonoidal (Functor.whiskerRight
    (upperStarComp (ModuleCat.{u + 1} Λ) g _ _ (comp_toInvertibleExponentBase (Λ := Λ) g).symm).inv
    (sheafExtendScalars ρ X)) := inferInstance
  have h5 : NatTrans.IsMonoidal (Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (Sheaf.extendScalars Y.smallEtaleTopology ρ) (g)^*[ModuleCat.{u + 1} Λ']).hom := inferInstance
  have h6 : NatTrans.IsMonoidal (Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (g)^*[ModuleCat.{u + 1} Λ] (sheafExtendScalars ρ X)).inv := inferInstance
  have h7 : NatTrans.IsMonoidal ((Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (g)^*[ModuleCat.{u + 1} Λ] (sheafExtendScalars ρ X)).inv ≫ Functor.whiskerRight
    (upperStarComp (ModuleCat.{u + 1} Λ) g _ _ (comp_toInvertibleExponentBase (Λ := Λ) g).symm).inv
    (sheafExtendScalars ρ X)) := inferInstance
  have h8 : NatTrans.IsMonoidal (Functor.whiskerLeft
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (sheafExtendScalarsCompUpperStarIso ρ g).hom ≫ (Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (g)^*[ModuleCat.{u + 1} Λ] (sheafExtendScalars ρ X)).inv) := inferInstance
  have h9 : NatTrans.IsMonoidal (Functor.whiskerLeft
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (sheafExtendScalarsCompUpperStarIso ρ g).hom ≫ (Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (g)^*[ModuleCat.{u + 1} Λ] (sheafExtendScalars ρ X)).inv ≫ Functor.whiskerRight
    (upperStarComp (ModuleCat.{u + 1} Λ) g _ _ (comp_toInvertibleExponentBase (Λ := Λ) g).symm).inv
    (sheafExtendScalars ρ X)) := NatTrans.IsMonoidal.comp _ _
  have hβ : NatTrans.IsMonoidal ((Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (sheafExtendScalars ρ Y) (g)^*[ModuleCat.{u + 1} Λ']).hom ≫ Functor.whiskerLeft
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (sheafExtendScalarsCompUpperStarIso ρ g).hom ≫ (Functor.associator
    (toInvertibleExponentBase (Λ := Λ) Y)^*[ModuleCat.{u + 1} Λ]
    (g)^*[ModuleCat.{u + 1} Λ] (sheafExtendScalars ρ X)).inv ≫ Functor.whiskerRight
    (upperStarComp (ModuleCat.{u + 1} Λ) g _ _ (comp_toInvertibleExponentBase (Λ := Λ) g).symm).inv
    (sheafExtendScalars ρ X)) := NatTrans.IsMonoidal.comp _ _
  have hk : β.app (tateSheaf Λ (invertibleExponentBase.{u} Λ)) ≫
      (sheafExtendScalarsUpperStarTateSheafIso ρ X).hom =
      (g)^*[ModuleCat.{u + 1} Λ'].map (sheafExtendScalarsUpperStarTateSheafIso ρ Y).hom ≫
      ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).symm.app _).hom := by
    simp only [β, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.assoc,
      Iso.symm_hom, Iso.app_hom]
    exact sheafExtendScalarsUpperStarTateSheafIso_hom_pullback ρ g
  have G := TensorInverse.app_comp_tensorPowNatMapIso_hom _ _ _ β (hβ := hβ)
    (sheafExtendScalarsUpperStarTateSheafIso ρ Y) (sheafExtendScalarsUpperStarTateSheafIso ρ X)
    _ hk d
  have G' := TensorInverse.app_comp_tensorPowNatMapIso_hom
    (toInvertibleExponentBase (Λ := Λ') Y)^*[ModuleCat.{u + 1} Λ'] (g)^*[ModuleCat.{u + 1} Λ']
    (toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ']
    (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv
    (L := tateSheaf Λ' (invertibleExponentBase.{u} Λ')) (Iso.refl _) (Iso.refl _)
    ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).symm.app _) (by simp) d
  simp only [β, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.assoc] at G
  have G'' : (TensorInverse.tensorPowNatMapIso (g)^*[ModuleCat.{u + 1} Λ']
      ((upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).symm.app
        (tateSheaf Λ' (invertibleExponentBase.{u} Λ'))) d).hom ≫
      (TensorInverse.tensorPowNatMapIso (toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ']
        (Iso.refl ((toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ'].obj
          (tateSheaf Λ' (invertibleExponentBase.{u} Λ')))) d).inv =
      (g)^*[ModuleCat.{u + 1} Λ'].map
        (TensorInverse.tensorPowNatMapIso (toInvertibleExponentBase (Λ := Λ') Y)^*[ModuleCat.{u + 1} Λ']
          (Iso.refl ((toInvertibleExponentBase (Λ := Λ') Y)^*[ModuleCat.{u + 1} Λ'].obj
            (tateSheaf Λ' (invertibleExponentBase.{u} Λ')))) d).inv ≫
      (upperStarComp _ g _ _ (comp_toInvertibleExponentBase g).symm).inv.app _ := by
    rw [← cancel_epi ((g)^*[ModuleCat.{u + 1} Λ'].map
      (TensorInverse.tensorPowNatMapIso (toInvertibleExponentBase (Λ := Λ') Y)^*[ModuleCat.{u + 1} Λ']
        (Iso.refl _) d).hom), ← reassoc_of% G']
    simp [← Functor.map_comp_assoc]
  show _ ≫ _ ≫ ((TensorInverse.tensorPowNatMapIso _
      (sheafExtendScalarsUpperStarTateSheafIso ρ X) d).hom ≫
      (TensorInverse.tensorPowNatMapIso _ (Iso.refl _) d).inv) =
    (g)^*[ModuleCat.{u + 1} Λ'].map ((TensorInverse.tensorPowNatMapIso _
      (sheafExtendScalarsUpperStarTateSheafIso ρ Y) d).hom ≫
      (TensorInverse.tensorPowNatMapIso _ (Iso.refl _) d).inv) ≫ _
  have G₂ := G =≫ (TensorInverse.tensorPowNatMapIso
    (toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ']
    (Iso.refl ((toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ'].obj
      (tateSheaf Λ' (invertibleExponentBase.{u} Λ')))) d).inv
  simp only [Category.assoc] at G₂
  erw [G₂, G'', Functor.map_comp_assoc]
  rfl

end AlgebraicGeometry.Etale
