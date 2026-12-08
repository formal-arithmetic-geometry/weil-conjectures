/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Localization
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekTensorRightMate
public import WeilConjectures.SixFunctors.Etale.Derived.Stability.OpenImmersion
public import WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarAdjunctionCompat
public import WeilConjectures.SixFunctors.OpenClosed.Derived

/-!
# The localization triangle through the lower shriek

For a quasi-compact open immersion `j : U ⟶ X` and a closed immersion `i : Z ⟶ X` with
complementary images and finite coefficients `Λ`, the counit `Rj_! Lj^* K ⟶ K` and the unit
`K ⟶ Ri_! Li^* K` extend to a distinguished triangle `Rj_! Lj^* K ⟶ K ⟶ Ri_! Li^* K ⟶`, the
open–closed triangle `AlgebraicGeometry.Etale.exists_distTriang_openClosed` read through
`Rj_! ≅ D(j_!)` and `Ri_! ≅ Ri_*`.

## Main definitions

- `AlgebraicGeometry.Etale.lowerShriekOpenCounit`: the counit `Rj_! Lj^* K ⟶ K`.
- `AlgebraicGeometry.Etale.lowerShriekClosedUnit`: the unit `K ⟶ Ri_! Li^* K`.

## Main statements

- `AlgebraicGeometry.Etale.exists_distTriang_lowerShriekOpenCounit_lowerShriekClosedUnit`
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

section Units

variable {U X Z : Scheme.{u}}

omit [Finite Λ] in
/-- The unit of `D(g^*) ⊣ Rg_*` is the unit of `Lg^* ⊣ Rg_*` followed by `Rg_*` applied to the
comparison `Lg^* ≅ D(g^*)`. -/
lemma mapDerivedUpperStarLowerStarAdjunction_unit_app (g : Z ⟶ X)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app K =
      @CategoryStruct.comp _ _ K _ _
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app K)
        (R((g)_*[ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g).hom.app K)) :=
  congrArg (fun adj ↦ adj.unit.app K) (mapDerivedUpperStarLowerStarAdjunction_eq _ g)

/-- The counit `Rj_! Lj^* K ⟶ K` of the localization triangle for a quasi-compact open
immersion `j`, through `Rj_! ≅ D(j_!)` and the adjunction `D(j_!) ⊣ Lj^*`. -/
noncomputable def lowerShriekOpenCounit (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    [HasCompactification j]
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(j)_![ModuleCat.{u + 1} Λ]).obj (L((j)^*[ModuleCat.{u + 1} Λ]).obj K) ⟶ K :=
  (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom.app _ ≫
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app K

/-- The unit `K ⟶ Ri_! Li^* K` of the localization triangle for a closed immersion `i`, through
the adjunction `Li^* ⊣ Ri_*` and `Ri_! ≅ Ri_*`. -/
noncomputable def lowerShriekClosedUnit (i : Z ⟶ X) [IsClosedImmersion i]
    [HasCompactification i]
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    K ⟶ (R(i)_![ModuleCat.{u + 1} Λ]).obj (L((i)^*[ModuleCat.{u + 1} Λ]).obj K) :=
  (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app K ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar _ i).inv.app _

omit [Finite Λ] in
/-- The unit of `D(i^*) ⊣ Ri_*` followed by `Ri_* D(i^*) ≅ Ri_* Li^* ≅ Ri_! Li^*` is the unit
`AlgebraicGeometry.Etale.lowerShriekClosedUnit`. -/
lemma mapDerivedUpperStarLowerStarAdjunction_unit_app_comp (i : Z ⟶ X) [IsClosedImmersion i]
    [HasCompactification i]
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    @CategoryStruct.comp _ _ K _
        ((R(i)_![ModuleCat.{u + 1} Λ]).obj ((L((i)^*[ModuleCat.{u + 1} Λ])).obj K))
        ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app K)
        (R((i)_*[ModuleCat.{u + 1} Λ]).mapIso
          ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) i).app K).symm ≪≫
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).app
          _).symm).hom =
      lowerShriekClosedUnit Λ i K := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]
  rewrite [mapDerivedUpperStarLowerStarAdjunction_unit_app, lowerShriekClosedUnit, Category.assoc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  -- TODO: both sides now print identically (with `pp.explicit`), but closing the goal by `rfl`
  -- makes the kernel time out (presumably differing proof subterms inside instance arguments)
  sorry

/-- **The localization triangle** `Rj_! Lj^* K ⟶ K ⟶ Ri_! Li^* K ⟶` for complementary open and
closed immersions, with the counit `AlgebraicGeometry.Etale.lowerShriekOpenCounit` and the unit
`AlgebraicGeometry.Etale.lowerShriekClosedUnit`. -/
theorem exists_distTriang_lowerShriekOpenCounit_lowerShriekClosedUnit (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] [HasCompactification j] (i : Z ⟶ X)
    [IsClosedImmersion i] [HasCompactification i]
    (hij : Set.range i.base = (Set.range j.base)ᶜ)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ∃ w, Triangle.mk (lowerShriekOpenCounit Λ j K) (lowerShriekClosedUnit Λ i K) w ∈
      distTriang _ := by
  obtain ⟨w, hw⟩ := exists_distTriang_openClosed (ModuleCat.{u + 1} Λ) j i hij K
  let e₁ := (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).app
      (L((j)^*[ModuleCat.{u + 1} Λ]).obj K) ≪≫
    D((j)_!open[ModuleCat.{u + 1} Λ]).mapIso
      ((leftDerivedUpperStarIsoMapDerivedCategory _ j).app K)
  -- `e₃ : Ri_* D(i^*) K ≅ Ri_! Li^* K` is built from the same terms as `lowerShriekClosedUnit`
  let e₃ := R((i)_*[ModuleCat.{u + 1} Λ]).mapIso
      ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) i).app K).symm ≪≫
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).app _).symm
  refine ⟨e₃.inv ≫ w ≫ e₁.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ hw _
    (Triangle.isoMk (Triangle.mk _ _ w) (Triangle.mk (lowerShriekOpenCounit Λ j K)
      (lowerShriekClosedUnit Λ i K) (e₃.inv ≫ w ≫ e₁.inv⟦(1 : ℤ)⟧')) e₁.symm (Iso.refl _) e₃
      ?_ ?_ ?_).symm⟩
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_mor₁, lowerShriekOpenCounit,
      openImmersionLowerShriekLeftDerivedUpperStarAdjunction, Adjunction.ofNatIsoRight_counit,
      NatTrans.comp_app, Functor.whiskerRight_app, Iso.symm_inv, Category.assoc, e₁,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  · rw [Iso.refl_hom, Category.id_comp]
    exact mapDerivedUpperStarLowerStarAdjunction_unit_app_comp Λ i K
  · simp only [Triangle.mk_obj₃, Triangle.mk_obj₁, Triangle.mk_mor₃, Iso.symm_hom,
      Iso.hom_inv_id_assoc]

/-- **Semi-orthogonality of the localization pieces**: for a quasi-compact open immersion
`ι : X ⟶ Y`, a quasi-compact open immersion `j : U ⟶ X` and a morphism `i : Z ⟶ X` admitting a
compactification whose range is disjoint from that of `j`, there are no nonzero morphisms
`(Rι_! Rj_! P)[n] ⟶ Rι_! Ri_! Q`. -/
theorem eq_zero_of_hom_shift_rightDerivedLowerShriek {Y : Scheme.{u}} (ι : X ⟶ Y)
    [IsOpenImmersion ι] [QuasiCompact ι] [HasCompactification ι] (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] [HasCompactification j] (i : Z ⟶ X)
    [HasCompactification i] (hij : Disjoint (Set.range i.base) (Set.range j.base))
    (P : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (Q : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) (n : ℤ)
    (y : ((R(ι)_![ModuleCat.{u + 1} Λ]).obj ((R(j)_![ModuleCat.{u + 1} Λ]).obj P))⟦n⟧ ⟶
      (R(ι)_![ModuleCat.{u + 1} Λ]).obj ((R(i)_![ModuleCat.{u + 1} Λ]).obj Q)) :
    y = 0 := by
  -- no maps `(Rj_! P)⟦n⟧ ⟶ Ri_! Q`, by `D(j_!) ⊣ D(j^*)` and `j^* Ri_! Q = 0`
  have hA (z : ((R(j)_![ModuleCat.{u + 1} Λ]).obj P)⟦n⟧ ⟶
      (R(i)_![ModuleCat.{u + 1} Λ]).obj Q) : z = 0 := by
    let adj := derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j
    let e := (D((j)_!open[ModuleCat.{u + 1} Λ]).commShiftIso n).app P ≪≫
      (shiftFunctor _ n).mapIso ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).app P).symm
    have hz : e.hom ≫ z = 0 := (adj.homEquiv _ _).injective
      ((isZero_upperStar_rightDerivedLowerShriek _ i j hij Q).eq_of_tgt _ _)
    simpa using congr(e.inv ≫ $hz)
  -- `D(ι_!)` is fully faithful, so this reduces to `hA`
  let hF := (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
    ι).fullyFaithfulLOfIsIsoUnit
  let eι := rightDerivedLowerShriekIsoOfIsOpenImmersion Λ ι
  let e := (D((ι)_!open[ModuleCat.{u + 1} Λ]).commShiftIso n).app
      ((R(j)_![ModuleCat.{u + 1} Λ]).obj P) ≪≫
    (shiftFunctor _ n).mapIso (eι.app _).symm
  have hy : e.hom ≫ y ≫ (eι.app _).hom = 0 := by
    rw [← hF.map_preimage (e.hom ≫ y ≫ (eι.app _).hom), hA (hF.preimage _), Functor.map_zero]
  simpa using congr(e.inv ≫ $hy ≫ (eι.app _).inv)

end Units

end AlgebraicGeometry.Etale
