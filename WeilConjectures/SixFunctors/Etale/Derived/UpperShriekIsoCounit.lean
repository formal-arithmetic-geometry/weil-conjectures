/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryLeftAdjointUniq
public import WeilConjectures.Mathlib.CategoryTheory.Equivalence
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIso

/-!
# The counit of `Re_! ⊣ Re^!` for an isomorphism `e`

For an isomorphism of schemes `e : X ≅ Y`, we relate the identifications `Re_* ≅ L(e⁻¹)^*` for
`e` and `e⁻¹` with the unit of `Le^* ⊣ Re_*` and the counit of `L(e⁻¹)^* ⊣ R(e⁻¹)_*`, the
ingredient for the compatibility of `Re^! ≅ Le^*` with the counit of `Re_! ⊣ Re^!`.

## Main definitions

- `AlgebraicGeometry.Etale.rightDerivedLowerStarAdjunctionOfIso`: the adjunction
  `Re_* ⊣ R(e⁻¹)_*` induced by the equivalence `e_* : Sh(X_ét) ≌ Sh(Y_ét)`.

## Main statements

- `AlgebraicGeometry.Etale.leftAdjointUniq_rightDerivedLowerStarAdjunctionOfIso`: the
  identification `Re_* ≅ L(e⁻¹)^*`
  (`AlgebraicGeometry.Etale.rightDerivedLowerStarIsoLeftDerivedUpperStarInv`)
  is the isomorphism of left adjoints of `R(e⁻¹)_*`.
- `rightDerivedLowerStarIsoLeftDerivedUpperStarInv_hom_app_comp_counit_comp_unit`:
  `Re_* Le^* ≅ L(e⁻¹)^* Le^* ≅ L(e⁻¹)^* R(e⁻¹)_* ⟶ 𝟭` is inverse to the unit of `Le^* ⊣ Re_*`.
-/

@[expose] public section

universe u' u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

section LowerStar

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [HasSmallSiteSheafify A]

omit [Abelian A] [IsGrothendieckAbelian.{u + 1} A] [HasSmallSiteSheafify A] in
/-- The unit of the equivalence `(e⁻¹)_*` of étale sheaves along the inverse of an isomorphism
`e` of schemes is inverse to the counit of the equivalence `e_*`. -/
lemma lowerStarEquivalenceOfIso_symm_unit_comp_counit {X Y : Scheme.{u}} (e : X ≅ Y) :
    (lowerStarEquivalenceOfIso A e.symm).unit ≫ (lowerStarEquivalenceOfIso A e).counit = 𝟙 _ := by
  have h := Equivalence.adjointifyη_eq ((lowerStarId A Y).symm ≪≫
    (lowerStarComp A e.inv e.hom (𝟙 Y) (by simp)).symm)
    (lowerStarComp A e.hom e.inv (𝟙 X) (by simp) ≪≫ lowerStarId A X) (fun M ↦ by
      have := NatTrans.congr_app (lowerStarComp_assoc' A e.inv e.hom e.inv (𝟙 Y) (𝟙 X) e.inv
        (by simp) (by simp) (by simp)) M
      rw [lowerStarComp_id_left, lowerStarComp_id_right] at this
      simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerRight_app,
        Functor.isoWhiskerRight_hom, Functor.leftUnitor_hom_app, Functor.whiskerLeft_app,
        Functor.isoWhiskerLeft_hom, Functor.rightUnitor_hom_app] at this ⊢
      erw [Category.comp_id, Category.comp_id] at this
      rw [← this, ← Functor.map_comp, ← Functor.map_comp]
      simp)
  have hu : (lowerStarEquivalenceOfIso A e.symm).unit = ((lowerStarId A Y).symm ≪≫
      (lowerStarComp A e.inv e.hom (𝟙 Y) (by simp)).symm).hom :=
    congrArg Iso.hom h
  have hc : (lowerStarEquivalenceOfIso A e).counit =
      (lowerStarComp A e.inv e.hom (𝟙 Y) (by simp) ≪≫ lowerStarId A Y).hom :=
    rfl
  rw [hu, hc]
  simp

end LowerStar

section Derived

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]
  {FA : A → A → Type (u + 1)} {CA : A → Type (u + 1)}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u + 1} A FA]

/-- For an isomorphism of schemes `e : X ≅ Y`, the adjunction `Re_* ⊣ R(e⁻¹)_*` of derived
pushforwards induced by the equivalence `e_*` of étale sheaves (`Etale.lowerStarEquivalenceOfIso`)
through `Re_* ≅ D(e_*)` and `R(e⁻¹)_* ≅ D((e⁻¹)_*)`. -/
noncomputable def rightDerivedLowerStarAdjunctionOfIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    R((e.hom)_*[A]) ⊣ R((e.inv)_*[A]) :=
  ((Adjunction.mapDerivedCategoryAdjunction (f := (e.hom)_*[A]) (g := (e.inv)_*[A])
    (lowerStarEquivalenceOfIso A e).toAdjunction).ofNatIsoRight
      ((e.inv)_*[A]).rightDerivedFunctorIsoMapDerivedCategory.symm).ofNatIsoLeft
    ((e.hom)_*[A]).rightDerivedFunctorIsoMapDerivedCategory.symm

/-- The unit of `Re_* ⊣ R(e⁻¹)_*` is an isomorphism. -/
instance isIso_rightDerivedLowerStarAdjunctionOfIso_unit {X Y : Scheme.{u}} (e : X ≅ Y) :
    IsIso (rightDerivedLowerStarAdjunctionOfIso A e).unit := by
  have : IsIso (Adjunction.mapDerivedCategoryAdjunction (f := (e.hom)_*[A]) (g := (e.inv)_*[A])
      (lowerStarEquivalenceOfIso A e).toAdjunction).unit :=
    have : IsIso (lowerStarEquivalenceOfIso A e).toAdjunction.unit :=
      inferInstanceAs (IsIso (lowerStarEquivalenceOfIso A e).unitIso.hom)
    inferInstance
  dsimp only [rightDerivedLowerStarAdjunctionOfIso, Adjunction.ofNatIsoLeft_unit,
    Adjunction.ofNatIsoRight_unit]
  infer_instance

/-- The identification `Re_* ≅ L(e⁻¹)^*` of
`AlgebraicGeometry.Etale.rightDerivedLowerStarIsoLeftDerivedUpperStarInv` is the isomorphism of
left adjoints of `R(e⁻¹)_*` given by `L(e⁻¹)^* ⊣ R(e⁻¹)_*` and `Re_* ⊣ R(e⁻¹)_*`. -/
lemma leftAdjointUniq_rightDerivedLowerStarAdjunctionOfIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    Adjunction.leftAdjointUniq (derivedUpperStarLowerStarAdjunction A e.inv)
        (rightDerivedLowerStarAdjunctionOfIso A e) =
      (rightDerivedLowerStarIsoLeftDerivedUpperStarInv A e).symm := by
  have key := Adjunction.mapDerivedCategoryNatIso_leftAdjointUniq
    (upperStarLowerStarAdjunction A e.inv) (lowerStarEquivalenceOfIso A e).toAdjunction
  have hb : (upperStarLowerStarAdjunction A e.inv).mapDerivedCategoryAdjunction =
      ((derivedUpperStarLowerStarAdjunction A e.inv).ofNatIsoLeft
        (leftDerivedUpperStarIsoMapDerivedCategory A e.inv)).ofNatIsoRight
          ((e.inv)_*[A]).rightDerivedFunctorIsoMapDerivedCategory :=
    rfl
  rw [hb, Adjunction.leftAdjointUniq_ofNatIsoRight_left,
    Adjunction.leftAdjointUniq_ofNatIsoLeft_left] at key
  have h : Adjunction.leftAdjointUniq (derivedUpperStarLowerStarAdjunction A e.inv)
      ((lowerStarEquivalenceOfIso A e).toAdjunction.mapDerivedCategoryAdjunction.ofNatIsoRight
        ((e.inv)_*[A]).rightDerivedFunctorIsoMapDerivedCategory.symm) =
      leftDerivedUpperStarIsoMapDerivedCategory A e.inv ≪≫
        Functor.mapDerivedCategoryNatIso (upperStarInvIsoLowerStarHom A e) := by
    rw [upperStarInvIsoLowerStarHom, key, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  have hs : Functor.mapDerivedCategoryNatIso (upperStarInvIsoLowerStarHom A e).symm =
      (Functor.mapDerivedCategoryNatIso (upperStarInvIsoLowerStarHom A e)).symm :=
    Iso.ext (Functor.mapDerivedCategoryNatIso_symm _)
  rw [rightDerivedLowerStarAdjunctionOfIso, Adjunction.leftAdjointUniq_ofNatIsoLeft_right, h]
  simp only [rightDerivedLowerStarIsoLeftDerivedUpperStarInv]
  rw [hs]
  ext X
  simp

/-- The unit of `R(e⁻¹)_* ⊣ Re_*` is inverse to the counit of `Re_* ⊣ R(e⁻¹)_*`. -/
lemma rightDerivedLowerStarAdjunctionOfIso_symm_unit_comp_counit {X Y : Scheme.{u}}
    (e : X ≅ Y) :
    (rightDerivedLowerStarAdjunctionOfIso A e.symm).unit ≫
      (rightDerivedLowerStarAdjunctionOfIso A e).counit = 𝟙 _ := by
  have h := Adjunction.mapDerivedCategoryAdjunction_unit_comp_counit
    (f := (e.hom)_*[A]) (g := (e.inv)_*[A]) (lowerStarEquivalenceOfIso A e).toAdjunction
    (lowerStarEquivalenceOfIso A e.symm).toAdjunction
    (lowerStarEquivalenceOfIso_symm_unit_comp_counit A e)
  ext B
  have hB := NatTrans.congr_app h B
  simp only [rightDerivedLowerStarAdjunctionOfIso, Adjunction.ofNatIsoLeft_unit,
    Adjunction.ofNatIsoRight_unit, Adjunction.ofNatIsoLeft_counit, Adjunction.ofNatIsoRight_counit,
    NatTrans.comp_app] at hB ⊢
  simp only [Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  rw [NatTrans.naturality_assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact hB

/-- For an isomorphism of schemes `e : X ≅ Y`, the composite
`Re_* Le^* ≅ L(e⁻¹)^* Le^* ≅ L(e⁻¹)^* R(e⁻¹)_* ⟶ 𝟭`, built from
`AlgebraicGeometry.Etale.rightDerivedLowerStarIsoLeftDerivedUpperStarInv` for `e` and `e⁻¹` and the
counit of `L(e⁻¹)^* ⊣ R(e⁻¹)_*`, is a left inverse of the unit of `Le^* ⊣ Re_*`. -/
lemma rightDerivedLowerStarIsoLeftDerivedUpperStarInv_hom_app_comp_counit_comp_unit
    {X Y : Scheme.{u}} (e : X ≅ Y) (B : DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    (rightDerivedLowerStarIsoLeftDerivedUpperStarInv A e).hom.app ((L((e.hom)^*[A])).obj B) ≫
        (L((e.inv)^*[A])).map
          ((rightDerivedLowerStarIsoLeftDerivedUpperStarInv A e.symm).inv.app B) ≫
          (derivedUpperStarLowerStarAdjunction A e.inv).counit.app B ≫
            (derivedUpperStarLowerStarAdjunction A e.hom).unit.app B = 𝟙 _ := by
  have h := Adjunction.leftAdjointUniq_inv_app_comp_map_comp_counit_comp_unit
    (derivedUpperStarLowerStarAdjunction A e.symm.inv) (derivedUpperStarLowerStarAdjunction A e.inv)
    (rightDerivedLowerStarAdjunctionOfIso A e) (rightDerivedLowerStarAdjunctionOfIso A e.symm)
    (rightDerivedLowerStarAdjunctionOfIso_symm_unit_comp_counit A e) B
  rw [leftAdjointUniq_rightDerivedLowerStarAdjunctionOfIso,
    leftAdjointUniq_rightDerivedLowerStarAdjunctionOfIso] at h
  exact h

end Derived

end Etale

end AlgebraicGeometry
