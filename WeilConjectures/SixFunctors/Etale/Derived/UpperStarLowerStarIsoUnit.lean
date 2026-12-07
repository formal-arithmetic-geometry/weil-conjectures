/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Shriek
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Coherence
public import WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction
public import WeilConjectures.CategoryTheory.DerivedCategory.Adjunction
public import WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The unit of `Le^* ⊣ Re_*` along an isomorphism of schemes

For an isomorphism of schemes `i : X ≅ S`, the unit `K ⟶ Ri_* Li^* K` of the derived adjunction
`Li^* ⊣ Ri_*` (`AlgebraicGeometry.Etale.derivedUpperStarLowerStarAdjunction`) is inverse to the
identification
`Ri_* Li^* K ≅ L(i⁻¹)^* Li^* K ≅ L(i⁻¹ ≫ i)^* K = L(𝟙)^* K ≅ K`
built from `Ri_* ≅ L(i⁻¹)^*`
(`AlgebraicGeometry.Etale.rightDerivedLowerStarIsoLeftDerivedUpperStarInv`)
(`AlgebraicGeometry.Etale.derivedUpperStarLowerStarAdjunction_unit_app_comp_of_iso`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

/-- On the homotopy category, the unit of `a.mapHomotopyCategory` followed by the levelwise
inverse `g⁻¹ : R ≅ V` and `c : L ⋙ V ≅ 𝟭` is the identity, as soon as this holds levelwise. -/
theorem mapHomotopyCategory_unit_app_comp_of_comp_eq_id
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [(HomotopyCategory.quotient C (.up ℤ)).IsLocalization
      (HomologicalComplex.homotopyEquivalences C (.up ℤ))]
    [(HomotopyCategory.quotient D (.up ℤ)).IsLocalization
      (HomologicalComplex.homotopyEquivalences D (.up ℤ))]
    {L : C ⥤ D} {R V : D ⥤ C} [L.Additive] [R.Additive] [V.Additive]
    (a : L ⊣ R) (g : V ≅ R) (c : L ⋙ V ≅ 𝟭 C)
    (h : ∀ M, a.unit.app M ≫ g.inv.app (L.obj M) ≫ c.hom.app M = 𝟙 M)
    (M : HomotopyCategory C (.up ℤ)) :
    (a.mapHomotopyCategory (.up ℤ)).unit.app M ≫
      (NatTrans.mapHomotopyCategory g.inv (.up ℤ)).app
        ((L.mapHomotopyCategory (.up ℤ)).obj M) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (L ⋙ V)) (.up ℤ)).hom.app M ≫
      (NatTrans.mapHomotopyCategory c.hom (.up ℤ)).app M ≫
      (Functor.mapHomotopyCategoryIdIso _ (.up ℤ)).hom.app M = 𝟙 M := by
  obtain ⟨E, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  rw [Functor.mapHomotopyCategoryCompIso_refl_hom_app,
    Functor.mapHomotopyCategoryIdIso_hom_app_eq_id]
  erw [Category.id_comp, Category.comp_id]
  rw [Adjunction.mapHomotopyCategory_unit_app_quotient]
  change (HomotopyCategory.quotient _ (.up ℤ)).map _ ≫
    (HomotopyCategory.quotient _ (.up ℤ)).map _ ≫
    (HomotopyCategory.quotient _ (.up ℤ)).map _ = _
  rw [← Functor.map_comp, ← Functor.map_comp,
    ← (HomotopyCategory.quotient _ (.up ℤ)).map_id]
  congr 1
  ext n : 1
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    Adjunction.mapHomologicalComplex_unit_app_f, NatTrans.mapHomologicalComplex_app_f]
  exact h (E.X n)

/-- For an isomorphism `i : X ≅ S` of schemes, the unit of `i^* ⊣ i_*` followed by
`i_* ≅ (i⁻¹)^*` and `(i⁻¹)^* i^* ≅ (i⁻¹ ≫ i)^* = 𝟙^* ≅ 𝟭` is the identity. -/
theorem upperStarLowerStarAdjunction_unit_app_comp_of_iso
    (Λ : Type (u + 1)) [CommRing Λ] {S X : Scheme.{u}} (i : X ≅ S)
    (M : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i.hom).unit.app M ≫
      (upperStarInvIsoLowerStarHom (ModuleCat.{u + 1} Λ) i).inv.app
        ((upperStar (ModuleCat.{u + 1} Λ) i.hom).obj M) ≫
      (upperStarComp (ModuleCat.{u + 1} Λ) i.inv i.hom (𝟙 S) (by simp)).inv.app M ≫
      (upperStarId (ModuleCat.{u + 1} Λ) S).hom.app M = 𝟙 M := by
  let B := ModuleCat.{u + 1} Λ
  let L := upperStar B i.hom
  let R := lowerStar B i.hom
  let V := upperStar B i.inv
  let U := lowerStar B i.inv
  let a := upperStarLowerStarAdjunction B i.hom
  let b := upperStarLowerStarAdjunction B i.inv
  let e := (lowerStarEquivalenceOfIso B i).toAdjunction
  let c := (upperStarComp B i.inv i.hom (𝟙 S) (by simp)).symm ≪≫ upperStarId B S
  let p := lowerStarComp B i.inv i.hom (𝟙 S) (by simp)
  have hg : (upperStarInvIsoLowerStarHom B i).inv.app (L.obj M) =
      R.map (b.unit.app (L.obj M)) ≫ e.counit.app (V.obj (L.obj M)) := by
    have h := Adjunction.homEquiv_leftAdjointUniq_hom_app e b (L.obj M)
    change e.homEquiv _ _ ((upperStarInvIsoLowerStarHom B i).inv.app (L.obj M)) = _ at h
    exact (e.homEquiv _ _).eq_symm_apply.mpr h
  change a.unit.app M ≫ (upperStarInvIsoLowerStarHom B i).inv.app (L.obj M) ≫
    c.hom.app M = 𝟙 M
  rw [hg]
  have hn := e.counit.naturality (c.hom.app M)
  change (U ⋙ R).map (c.hom.app M) ≫ e.counit.app M =
    e.counit.app (V.obj (L.obj M)) ≫ c.hom.app M at hn
  rw [Category.assoc, ← hn]
  change a.unit.app M ≫ (R.map (b.unit.app (L.obj M)) ≫
    (U ⋙ R).map (c.hom.app M) ≫ p.hom.app M ≫ (lowerStarId B S).hom.app M) = _
  have hp := p.hom.naturality (c.hom.app M)
  change (U ⋙ R).map (c.hom.app M) ≫ p.hom.app M =
    p.hom.app (V.obj (L.obj M)) ≫ (lowerStar B (𝟙 S)).map (c.hom.app M) at hp
  simp only [Functor.comp_map]
  rw [reassoc_of% hp]
  have hc := upperStarComp_hom_app_unit_app B i.inv i.hom M (𝟙 S) (by simp)
  change (upperStarLowerStarAdjunction B (𝟙 S)).unit.app M ≫
    (lowerStar B (𝟙 S)).map _ =
      (a.unit.app M ≫ R.map (b.unit.app (L.obj M))) ≫ p.hom.app _ at hc
  rw [← Category.assoc, ← Category.assoc, ← hc]
  simp only [c, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc, upperStarId_hom_app_unit_app, Iso.inv_hom_id_app]
  rfl

/-- On the derived category, a unit `η` of exact functors `D(L) ⊣ D(R)` compatible with a unit
`ηh` on the homotopy category, followed by `D(g⁻¹) : D(R) ≅ D(V)`, `D(L) D(V) ≅ D(L ⋙ V)` and
`D(c) : D(L ⋙ V) ≅ D(𝟭) ≅ 𝟭`, is the identity as soon as this holds on the homotopy category. -/
theorem mapDerivedCategory_unit_app_comp_of_comp_eq_id
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {L : C ⥤ D} {R V : D ⥤ C} [L.Additive] [R.Additive] [V.Additive]
    [Limits.PreservesFiniteLimits L] [Limits.PreservesFiniteColimits L]
    [Limits.PreservesFiniteLimits R] [Limits.PreservesFiniteColimits R]
    [Limits.PreservesFiniteLimits V] [Limits.PreservesFiniteColimits V]
    (ηh : 𝟭 (HomotopyCategory C (.up ℤ)) ⟶
      L.mapHomotopyCategory (.up ℤ) ⋙ R.mapHomotopyCategory (.up ℤ))
    (η : 𝟭 (DerivedCategory C) ⟶ L.mapDerivedCategory ⋙ R.mapDerivedCategory)
    (g : V ≅ R) (c : L ⋙ V ≅ 𝟭 C)
    (hη : ∀ M, η.app (DerivedCategory.Qh.obj M) ≫
      R.mapDerivedCategory.map (L.mapDerivedCategoryFactorsh.hom.app M) ≫
      R.mapDerivedCategoryFactorsh.hom.app ((L.mapHomotopyCategory (.up ℤ)).obj M) =
        DerivedCategory.Qh.map (ηh.app M))
    (hh : ∀ M, ηh.app M ≫
      (NatTrans.mapHomotopyCategory g.inv (.up ℤ)).app
        ((L.mapHomotopyCategory (.up ℤ)).obj M) ≫
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (L ⋙ V)) (.up ℤ)).hom.app M ≫
      (NatTrans.mapHomotopyCategory c.hom (.up ℤ)).app M ≫
      (Functor.mapHomotopyCategoryIdIso _ (.up ℤ)).hom.app M = 𝟙 M)
    (K : DerivedCategory C) :
    η.app K ≫ (Functor.mapDerivedCategoryNatIso g.symm).hom.app
        (L.mapDerivedCategory.obj K) ≫
      (Functor.mapDerivedCategoryCompIso L V).hom.app K ≫
      (Functor.mapDerivedCategoryNatIso c).hom.app K ≫
      (Functor.mapDerivedCategoryIdIso C).hom.app K = 𝟙 K := by
  have h : η ≫
      Functor.whiskerLeft L.mapDerivedCategory (Functor.mapDerivedCategoryNatIso g.symm).hom ≫
      (Functor.mapDerivedCategoryCompIso L V).hom ≫
      (Functor.mapDerivedCategoryNatIso c).hom ≫
      (Functor.mapDerivedCategoryIdIso _).hom = 𝟙 _ := by
    apply Localization.natTrans_ext DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (.up ℤ))
    intro M
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app]
    have hid := NatTrans.congr_app
      (congrArg Iso.hom (Functor.mapDerivedCategoryIdIso_factorsh
        C)) M
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app] at hid
    erw [Category.comp_id, Category.comp_id] at hid
    rw [hid, Functor.mapDerivedCategoryNatIso_fach_assoc]
    have hc := Functor.mapDerivedCategoryCompIso_fach L V M
    have hc' : (Functor.mapDerivedCategoryCompIso L V).hom.app
        (DerivedCategory.Qh.obj M) ≫ (L ⋙ V).mapDerivedCategoryFactorsh.hom.app M =
      V.mapDerivedCategory.map (L.mapDerivedCategoryFactorsh.hom.app M) ≫
        V.mapDerivedCategoryFactorsh.hom.app ((L.mapHomotopyCategory (.up ℤ)).obj M) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
          (Iso.refl (L ⋙ V)) (.up ℤ)).hom.app M) := by
      rw [← hc, Iso.hom_inv_id_app_assoc]
    rw [reassoc_of% hc', ← (Functor.mapDerivedCategoryNatIso g.symm).hom.naturality_assoc,
      Functor.mapDerivedCategoryNatIso_fach_assoc,
      reassoc_of% (hη M)]
    simp only [← Functor.map_comp]
    calc
      _ = DerivedCategory.Qh.map (𝟙 M) := by
        simpa only [Iso.symm_hom] using congrArg DerivedCategory.Qh.map (hh M)
      _ = 𝟙 _ := DerivedCategory.Qh.map_id M
  exact NatTrans.congr_app h K

/-- For an isomorphism `i : X ≅ S` of schemes, the unit of the derived adjunction
`D(i^*) ⊣ D(i_*)` of the exact functors, followed by `D(i_*) ≅ D((i⁻¹)^*)` and
`D((i⁻¹)^*) D(i^*) ≅ D((i⁻¹ ≫ i)^*) ≅ D(𝟙^*) ≅ 𝟭`, is the identity. -/
theorem mapDerivedCategoryAdjunction_unit_app_comp_of_iso
    (Λ : Type (u + 1)) [CommRing Λ] {S X : Scheme.{u}} (i : X ≅ S)
    [Limits.PreservesFiniteColimits (lowerStar (ModuleCat.{u + 1} Λ) i.hom)]
    (K : DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i.hom).mapDerivedCategoryAdjunction.unit.app
        K ≫
      (Functor.mapDerivedCategoryNatIso
        (upperStarInvIsoLowerStarHom (ModuleCat.{u + 1} Λ) i).symm).hom.app
          ((upperStar (ModuleCat.{u + 1} Λ) i.hom).mapDerivedCategory.obj K) ≫
      (Functor.mapDerivedCategoryCompIso (upperStar (ModuleCat.{u + 1} Λ) i.hom)
        (upperStar (ModuleCat.{u + 1} Λ) i.inv)).hom.app K ≫
      (Functor.mapDerivedCategoryNatIso
        ((upperStarComp (ModuleCat.{u + 1} Λ) i.inv i.hom (𝟙 S) (by simp)).symm ≪≫
          upperStarId (ModuleCat.{u + 1} Λ) S)).hom.app K ≫
      (Functor.mapDerivedCategoryIdIso _).hom.app K = 𝟙 K := by
  let B := ModuleCat.{u + 1} Λ
  let a := upperStarLowerStarAdjunction B i.hom
  let g := upperStarInvIsoLowerStarHom B i
  let c := (upperStarComp B i.inv i.hom (𝟙 S) (by simp)).symm ≪≫ upperStarId B S
  refine mapDerivedCategory_unit_app_comp_of_comp_eq_id (a.mapHomotopyCategory (.up ℤ)).unit
    a.mapDerivedCategoryAdjunction.unit g c ?_ ?_ K
  · exact fun M ↦ a.mapDerivedCategoryAdjunction_unit_app_fac M
  · intro M
    apply mapHomotopyCategory_unit_app_comp_of_comp_eq_id a g c
    intro N
    simpa only [c, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc] using
      upperStarLowerStarAdjunction_unit_app_comp_of_iso Λ i N

/-- **The unit of `Li^* ⊣ Ri_*` along an isomorphism `i` of schemes**: it is inverse to
`Ri_* Li^* ≅ L(i⁻¹)^* Li^* ≅ L(i⁻¹ ≫ i)^* = L(𝟙)^* ≅ 𝟭`. -/
theorem derivedUpperStarLowerStarAdjunction_unit_app_comp_of_iso
    (Λ : Type (u + 1)) [CommRing Λ] {S X : Scheme.{u}} (i : X ≅ S)
    (K : DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i.hom).unit.app K ≫
      (rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) i).hom.app
        ((L((i.hom)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) i.inv i.hom (𝟙 S) (by simp)).inv.app K ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app K = 𝟙 K := by
  let B := ModuleCat.{u + 1} Λ
  let : Limits.PreservesFiniteColimits (lowerStar B i.hom) :=
    Limits.preservesFiniteColimits_of_natIso (upperStarInvIsoLowerStarHom B i)
  have h := mapDerivedCategoryAdjunction_unit_app_comp_of_iso Λ i K
  simp only [Adjunction.mapDerivedCategoryAdjunction, Adjunction.ofNatIsoRight_unit,
    Adjunction.ofNatIsoLeft_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.assoc] at h
  rw [(lowerStar B i.hom).rightDerivedFunctorIsoMapDerivedCategory.hom.naturality_assoc,
    (Functor.mapDerivedCategoryNatIso (upperStarInvIsoLowerStarHom B i).symm).hom.naturality_assoc]
    at h
  simp only [Functor.mapDerivedCategoryNatIso_trans, Functor.mapDerivedCategoryNatIso_symm,
    NatTrans.comp_app, Category.assoc] at h
  simp only [rightDerivedLowerStarIsoLeftDerivedUpperStarInv, leftDerivedUpperStarComp,
    leftDerivedUpperStarIsoMapDerivedCategory, leftDerivedUpperStarId,
    Functor.leftDerivedFunctorNatIso, Functor.leftDerivedFunctorCompIso,
    Functor.mapDerivedCategoryNatIso_symm,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  exact h

end AlgebraicGeometry.Etale
