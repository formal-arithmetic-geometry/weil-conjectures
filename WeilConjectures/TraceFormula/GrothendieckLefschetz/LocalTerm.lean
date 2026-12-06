/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SectionIntegral
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategoryNatIso
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.CompactificationRefinementLowerStar
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekLowerStarExchange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekTensorRightMate
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.CompUnit
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass

/-!
# Local terms of Borel–Moore sections with finite coefficients

Let `Ω` be a separably closed field, `Λ` a finite ring and `F` a scheme proper over
`s = Spec Ω`. This file proves that the integral `∫_F α` of a Borel–Moore section
`α : Λ_F ⟶ ω_F` over a finite disjoint union `F = ∐_β B_β` of open and closed subschemes is the
sum of the local terms `LT_{B_β}(α)`.

For an open and closed subscheme `j : B ⟶ F`, the *idempotent* `e_B` of `B` is the natural
endomorphism `K ⟶ Rj_* Lj^* K ≅ Rj_* Rj^! K ≅ Rj_! Rj^! K ⟶ K` of the identity of `D(F_ét, Λ)`,
the unit of `Lj^* ⊣ Rj_*` followed by the counit of `Rj_! ⊣ Rj^!`
(`CategoryTheory.Adjunction.clopenSection`).

## Main statements

- `AlgebraicGeometry.Etale.BorelMooreSection.integral_sectionPushforward`: the integral is
  invariant under proper pushforward.
- `AlgebraicGeometry.Etale.BorelMooreSection.localTerm_eq_integral`: `LT_B(α) = ∫_F α ∘ e_B`.
- `AlgebraicGeometry.Etale.sum_clopenSection_comp_counit`: the idempotents of a decomposition
  into open and closed pieces sum to the identity.
- `AlgebraicGeometry.Etale.BorelMooreSection.integral_eq_sum_localTerm`:
  `∫_F α = ∑_β LT_{B_β}(α)`.

## Implementation details

The invariance of the integral under proper pushforward is the abstract statement
`CategoryTheory.Adjunction.sectionIntegral_sectionPushforward` applied to the composition
isomorphisms of `Lf^*`, `Rf_*`, `Rf_!` and to the dualizing isomorphism `Rj^! ω_F ≅ ω_B`. For an
open and closed immersion `j`, the identification `Rj_! ≅ Rj_*` of the proper `j`, composed with
`Rj_! ≅ j_!`, is the canonical map `j_! ⟶ Rj_*` (independence of the forget-supports maps of the
compactification), so that the counit of `Rj_! ⊣ Rj^!` has the section
`CategoryTheory.Adjunction.clopenSection`.

The statements are phrased with the generic constructions of
`WeilConjectures.CategoryTheory.Adjunction.SectionIntegral` instead of auxiliary definitions:
comparing unfolded definitions over `Spec Ω` with restated terms makes the kernel unfold the
derived categories.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace BorelMooreSection

section Base

variable {F B S : Scheme.{u}} {aF : F ⟶ S}

/-- The integrand is additive. -/
lemma integrand_add [IsProper aF] (α β : BorelMooreSection Λ aF) :
    (α + β).integrand = α.integrand + β.integrand := by
  simp only [integrand, Adjunction.sectionIntegral, Adjunction.homEquiv_counit, Functor.map_add,
    Preadditive.add_comp, Preadditive.comp_add]

/-- **Invariance of the integrand under proper pushforward**: for a proper morphism `j : B ⟶ F`
of schemes proper over `S`, the integrand of the pushforward
`Λ_F ⟶ Rj_* Lj^* Λ_F ≅ Rj_* Λ_B --β--> Rj_* ω_B ≅ Rj_! ω_B ≅ Rj_! Rj^! ω_F ⟶ ω_F` of `β` is the
integrand of `β`. -/
theorem integrand_sectionPushforward [IsProper aF] (j : B ⟶ F) [IsProper j]
    (β : BorelMooreSection Λ (j ≫ aF)) :
    BorelMooreSection.integrand (aF := aF)
      (Adjunction.sectionPushforward (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j)
      (rightDerivedUpperShriekAdjunction Λ j)
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j)
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j)
      (rightDerivedUpperShriekDualizingComplexIso Λ j aF (rightDerivedLowerShriekCompIso Λ j aF))
      β) = β.integrand := by
  have hε := leftDerivedUpperStarComp_hom_app_unit (ModuleCat.{u + 1} Λ) j aF (j ≫ aF) rfl
  simp only [← leftDerivedUpperStarUnitIso_hom_eq_η] at hε
  exact Adjunction.sectionIntegral_sectionPushforward
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j)
    (rightDerivedUpperShriekAdjunction Λ j)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) aF)
    (rightDerivedUpperShriekAdjunction Λ aF)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) aF)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (j ≫ aF))
    (rightDerivedUpperShriekAdjunction Λ (j ≫ aF))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (j ≫ aF))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) j aF (j ≫ aF) rfl)
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) j aF (j ≫ aF) rfl) rfl
    (rightDerivedLowerShriekCompIso Λ j aF)
    (fun K ↦ rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar Λ j aF K)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) aF)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (j ≫ aF)) hε
    (rightDerivedUpperShriekDualizingComplexIso Λ j aF (rightDerivedLowerShriekCompIso Λ j aF))
    (by simp only [rightDerivedUpperShriekDualizingComplexIso, Iso.app_inv, Iso.symm_inv,
      Adjunction.rightAdjointUniq_ofNatIsoLeft]) β

end Base

variable {F B : Scheme.{u}} {aF : F ⟶ Spec (.of Ω)}

/-- The integral is additive. -/
lemma integral_add [IsSepClosed Ω] [IsProper aF] (α β : BorelMooreSection Λ aF) :
    (α + β).integral = α.integral + β.integral := by
  simp only [integral, integrand_add, Functor.map_add, Preadditive.add_comp,
    Preadditive.comp_add]

variable (Λ aF) in
/-- The integral `∫_F`, as an additive map. -/
noncomputable def integralAddMonoidHom [IsSepClosed Ω] [IsProper aF] :
    BorelMooreSection Λ aF →+
      (𝟙_ (DerivedCategory (ModuleCat.{u + 1} Λ)) ⟶ 𝟙_ (DerivedCategory (ModuleCat.{u + 1} Λ))) :=
  AddMonoidHom.mk' integral integral_add

/-- The integral commutes with finite sums. -/
lemma integral_sum [IsSepClosed Ω] [IsProper aF] {ι : Type*} (s : Finset ι)
    (α : ι → BorelMooreSection Λ aF) :
    (∑ i ∈ s, α i).integral = ∑ i ∈ s, (α i).integral :=
  map_sum (integralAddMonoidHom Λ aF) α s

/-- **Invariance of the integral under proper pushforward**: for a proper morphism `j : B ⟶ F`
of schemes proper over `s`, the integral over `F` of the pushforward
`Λ_F ⟶ Rj_* Lj^* Λ_F ≅ Rj_* Λ_B --β--> Rj_* ω_B ≅ Rj_! ω_B ≅ Rj_! Rj^! ω_F ⟶ ω_F` of `β` is
`∫_B β`. -/
theorem integral_sectionPushforward [IsSepClosed Ω] [IsProper aF] (j : B ⟶ F) [IsProper j]
    (β : BorelMooreSection Λ (j ≫ aF)) :
    BorelMooreSection.integral (aF := aF)
      (Adjunction.sectionPushforward (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j)
      (rightDerivedUpperShriekAdjunction Λ j)
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j)
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j)
      (rightDerivedUpperShriekDualizingComplexIso Λ j aF (rightDerivedLowerShriekCompIso Λ j aF))
      β) = β.integral := by
  rw [integral, integral, integrand_sectionPushforward]

end BorelMooreSection

/-! ### The idempotent of an open and closed subscheme -/

section Clopen

variable {F B : Scheme.{u}} (j : B ⟶ F) [IsOpenImmersion j] [IsClosedImmersion j]

instance : IsIso
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).unit := by
  have : IsIso (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).unit :=
    inferInstance
  rw [NatTrans.isIso_iff_isIso_app] at this ⊢
  intro K
  simp only [openImmersionLowerShriekLeftDerivedUpperStarAdjunction, Adjunction.ofNatIsoRight_unit,
    NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

/-- The conjugate `Lj^* ⟶ Rj^!` of `Rj_! ≅ j_!` is `Lj^* ≅ D(j^*) ≅ Rj^!`. -/
lemma conjugateEquiv_rightDerivedLowerShriekIsoOfIsOpenImmersion :
    conjugateEquiv (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j)
      (rightDerivedUpperShriekAdjunction Λ j)
      (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom =
      (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) j ≪≫
        (rightDerivedUpperShriekOpenImmersionIso Λ j).symm).hom := by
  ext K
  apply ((rightDerivedUpperShriekAdjunction Λ j).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    rightDerivedUpperShriekOpenImmersionIso, Adjunction.rightAdjointUniq_inv_app,
    Adjunction.rightAdjointUniq_hom_app_counit]
  simp only [openImmersionLowerShriekLeftDerivedUpperStarAdjunction,
    rightDerivedLowerShriekOpenImmersionAdjunction, Adjunction.ofNatIsoRight_counit,
    Adjunction.ofNatIsoLeft_counit, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.symm_inv, NatTrans.comp_app]
  exact ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom.naturality_assoc _ _).symm

omit [Finite Λ] in
/-- The identity isomorphism `R(𝟙)_* ≅ 𝟭` is the identification of `R(𝟙)_*` with `D(𝟙_*)`, followed
by `D(𝟙_*) ≅ D(𝟭) ≅ 𝟭`. -/
lemma rightDerivedLowerStarIdNatIso_eq (X : Scheme.{u}) :
    rightDerivedLowerStarIdNatIso Λ X =
      (lowerStar (ModuleCat.{u + 1} Λ) (𝟙 X)).rightDerivedFunctorIsoMapDerivedCategory ≪≫
        Functor.mapDerivedCategoryNatIso (lowerStarId (ModuleCat.{u + 1} Λ) X) ≪≫
        Functor.mapDerivedCategoryIdIso _ := by
  ext1
  simp only [rightDerivedLowerStarIdNatIso, Iso.trans_hom, ← Category.assoc,
    Functor.rightDerivedFunctorNatIso_hom_comp_rightDerivedFunctorIsoMapDerivedCategory_hom]

omit [Finite Λ] [IsOpenImmersion j] [IsClosedImmersion j] in
/-- The composition map `Rj_* ⋙ R(𝟙)_* ⟶ Rj_*` is the identity isomorphism of `R(𝟙)_*`. -/
lemma rightDerivedLowerStarIdNatIso_inv_app_comp_rightDerivedLowerStarCompHom_app
    (M : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerStarIdNatIso Λ F).inv.app ((R((j)_*[ModuleCat.{u + 1} Λ])).obj M) ≫
      (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ) j (𝟙 F) j
        (Category.comp_id j).symm).app M = 𝟙 _ := by
  apply Adjunction.ext_of_comp_counit
    (adj := derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j)
  rw [Functor.map_comp, Category.assoc, map_rightDerivedLowerStarCompHom_app_counit,
    derivedUpperStarLowerStarAdjunction_id_counit_app]
  simp only [Functor.map_comp, Category.assoc, leftDerivedUpperStarComp_id_right_hom_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]

/-- For an open and closed immersion `j`, the identification `Rj_! ≅ Rj_*` of the proper `j`,
composed with the inverse of `Rj_! ≅ j_!`, is the canonical map `j_! ⟶ Rj_*`. -/
lemma rightDerivedLowerShriekIsoOfIsOpenImmersion_inv_app_comp_isoRightDerivedLowerStar
    (M : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).inv.app M ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j).hom.app M =
      (derivedOpenImmersionLowerShriekToLowerStar _ j).app M := by
  have hind := rightDerivedLowerShriekOfCompactificationIso_hom_app_comp_toLowerStar Λ
    (Compactification.ofIsOpenImmersion j) (HasCompactification.compactification j) M
  rw [rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_app_eq]
  simp only [rightDerivedLowerShriekIsoOfIsOpenImmersion, rightDerivedLowerShriekIso,
    Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Category.id_comp, Category.assoc]
  rw [hind]
  change _ ≫ _ ≫ _ ≫ R((𝟙 F)_*[ModuleCat.{u + 1} Λ]).map
    ((derivedOpenImmersionLowerShriekToLowerStar _ j).app M) ≫
      (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ) j (𝟙 F) j
        (Category.comp_id j).symm).app M = _
  have e := congrArg (fun φ ↦ φ.inv.app (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M))
    (rightDerivedLowerStarIdNatIso_eq (Λ := Λ) F)
  simp only [Iso.trans_inv, NatTrans.comp_app, Category.assoc] at e
  rw [← reassoc_of% e, ← (rightDerivedLowerStarIdNatIso Λ F).inv.naturality_assoc,
    rightDerivedLowerStarIdNatIso_inv_app_comp_rightDerivedLowerStarCompHom_app]
  exact Category.comp_id _

/-- The canonical map `j_! ⟶ Rj_*` of an open and closed immersion, read through `Rj_! ≅ j_!`
and `Rj_! ≅ Rj_*`, is adjoint to the inverse of the unit of `j_! ⊣ Lj^*`. -/
lemma unit_app_comp_map_comp_counit_app_eq_id
    (M : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app M ≫
        L((j)^*[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).inv.app M ≫
            (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j).hom.app M) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app M = 𝟙 M := by
  rw [rightDerivedLowerShriekIsoOfIsOpenImmersion_inv_app_comp_isoRightDerivedLowerStar,
    map_derivedOpenImmersionLowerShriekToLowerStar_app_counit]
  simp [openImmersionLowerShriekLeftDerivedUpperStarAdjunction, Adjunction.ofNatIsoRight_unit]

/-- **The local term as an integral over the ambient scheme**: for an open and closed subscheme
`j : B ⟶ F` of a scheme proper over `s`, `LT_B(α) = ∫_F α ∘ e_B` for the idempotent
`e_B : Λ_F ⟶ Λ_F` of `B`. -/
theorem BorelMooreSection.localTerm_eq_integral [IsSepClosed Ω] {aF : F ⟶ Spec (.of Ω)}
    [IsProper aF] [IsProper (j ≫ aF)] (α : BorelMooreSection Λ aF) :
    α.localTerm j = BorelMooreSection.integral
      ((Adjunction.clopenSection (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j)
        (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j)
        (rightDerivedUpperShriekAdjunction Λ j) (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j)
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j) _ ≫
        (rightDerivedUpperShriekAdjunction Λ j).counit.app _) ≫ α) := by
  rw [BorelMooreSection.localTerm, ← BorelMooreSection.integral_sectionPushforward j,
    BorelMooreSection.restrict,
    Adjunction.sectionPushforward_sectionRestrict _
      (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j) _
      (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j) _ _
      (conjugateEquiv_rightDerivedLowerShriekIsoOfIsOpenImmersion j).symm,
    Adjunction.clopenSection_comp_counit_naturality]

/-- The pullback of an extension by zero `Rj_! M` along a morphism whose range misses the range
of the open immersion `j` vanishes. -/
lemma isZero_leftDerivedUpperStar_obj_rightDerivedLowerShriek_of_disjoint_range {W : Scheme.{u}}
    (k : W ⟶ F) (hjk : Disjoint (Set.range j.base) (Set.range k.base))
    (M : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    IsZero (L((k)^*[ModuleCat.{u + 1} Λ]).obj ((R(j)_![ModuleCat.{u + 1} Λ]).obj M)) :=
  (isZero_mapDerivedCategoryUpperStar_obj_openImmersionLowerShriek_of_disjoint_range _ j k
    hjk.symm M).of_iso ((leftDerivedUpperStarIsoMapDerivedCategory _ k).app _ ≪≫
      D((k)^*[ModuleCat.{u + 1} Λ]).mapIso
        ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).app M))

end Clopen

/-- **The idempotents of a decomposition into open and closed pieces sum to the identity**: if
`F` is the disjoint union of finitely many open and closed subschemes `j_i : B_i ⟶ F`, then the
idempotents `e_{B_i}` sum to the identity. -/
theorem sum_clopenSection_comp_counit {F : Scheme.{u}} {ι : Type*} [Fintype ι]
    (B : ι → Scheme.{u}) (j : ∀ i, B i ⟶ F) [∀ i, IsOpenImmersion (j i)]
    [∀ i, IsClosedImmersion (j i)]
    (hdisj : Pairwise fun i i' ↦ Disjoint (Set.range (j i).base) (Set.range (j i').base))
    (hcover : ⋃ i, Set.range (j i).base = Set.univ)
    (K : DerivedCategory (Sheaf F.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ∑ i, (Adjunction.clopenSection
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (j i))
        (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) (j i))
        (rightDerivedUpperShriekAdjunction Λ (j i))
        (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ (j i))
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (j i)) K ≫
      (rightDerivedUpperShriekAdjunction Λ (j i)).counit.app K) = 𝟙 K := by
  classical
  set S := fun i ↦ Adjunction.clopenSection
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (j i))
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) (j i))
    (rightDerivedUpperShriekAdjunction Λ (j i))
    (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ (j i))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (j i)) K with hS
  set R := fun i ↦ (rightDerivedUpperShriekAdjunction Λ (j i)).counit.app K with hR
  have hid (i : ι) : R i ≫ S i = 𝟙 _ :=
    Adjunction.clopenCounit_comp_clopenSection _ _ _ _ _
      (unit_app_comp_map_comp_counit_app_eq_id (j i)) K
  have hzero (i k : ι) (hik : i ≠ k) : L((j k)^*[ModuleCat.{u + 1} Λ]).map (R i) = 0 :=
    (isZero_leftDerivedUpperStar_obj_rightDerivedLowerShriek_of_disjoint_range (j i) (j k)
      (hdisj hik) _).eq_of_src _ _
  have horth (i k : ι) (hik : i ≠ k) : R i ≫ S k = 0 := by
    have hn := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (j k)).unit.naturality
      (R i)
    have hz := hzero i k hik
    simp only [Functor.id_map, Functor.comp_map, hR] at hn hz
    simp only [hS, hR, Adjunction.clopenSection]
    rw [reassoc_of% hn, hz]
    simp
  have hiso (k : ι) : IsIso (L((j k)^*[ModuleCat.{u + 1} Λ]).map (∑ i, S i ≫ R i)) := by
    rw [Functor.map_sum, Finset.sum_eq_single k (fun i _ hik ↦ by
      rw [Functor.map_comp, hzero i k hik, comp_zero]) (by simp), Functor.map_comp]
    have hRk : IsIso (L((j k)^*[ModuleCat.{u + 1} Λ]).map (R k)) :=
      Adjunction.isIso_map_clopenCounit
        (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) (j k))
        (rightDerivedUpperShriekAdjunction Λ (j k))
        (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ (j k)) K
    have hSk : L((j k)^*[ModuleCat.{u + 1} Λ]).map (S k) =
        inv (L((j k)^*[ModuleCat.{u + 1} Λ]).map (R k)) :=
      IsIso.eq_inv_of_hom_inv_id (by
        rw [← Functor.map_comp, hid k, CategoryTheory.Functor.map_id]
        rfl)
    rw [hSk]
    infer_instance
  let e : ULift.{u} (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  have : IsIso (∑ i, S i ≫ R i) :=
    isIso_of_isIso_mapDerivedCategoryUpperStar_map_of_jointlySurjective Λ (fun n ↦ j (e n))
      (fun x ↦ by
        obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x)
        refine ⟨e.symm i, ?_⟩
        rw [e.apply_symm_apply]
        exact ⟨y, hy⟩) _ fun n ↦
      (NatIso.isIso_map_iff (leftDerivedUpperStarIsoMapDerivedCategory _ (j (e n))) _).1
        (hiso (e n))
  exact Preadditive.sum_comp_eq_id_of_orthogonal S R hid horth

namespace BorelMooreSection

/-- **Decomposition of the integral into local terms**: if a scheme `F` proper over `s` is the
disjoint union of finitely many open and closed subschemes `j_β : B_β ⟶ F`, the integral of a
Borel–Moore section is the sum of its local terms, `∫_F α = ∑_β LT_{B_β}(α)`. -/
theorem integral_eq_sum_localTerm [IsSepClosed Ω] {F : Scheme.{u}} {aF : F ⟶ Spec (.of Ω)}
    [IsProper aF] {ι : Type*} [Fintype ι] (B : ι → Scheme.{u}) (j : ∀ i, B i ⟶ F)
    [∀ i, IsOpenImmersion (j i)] [∀ i, IsClosedImmersion (j i)]
    (hdisj : Pairwise fun i i' ↦ Disjoint (Set.range (j i).base) (Set.range (j i').base))
    (hcover : ⋃ i, Set.range (j i).base = Set.univ) (α : BorelMooreSection Λ aF) :
    α.integral = ∑ i, α.localTerm (j i) := by
  simp_rw [localTerm_eq_integral]
  rw [← integral_sum, ← Preadditive.sum_comp, sum_clopenSection_comp_counit B j hdisj hcover,
    Category.id_comp]

end BorelMooreSection

end AlgebraicGeometry.Etale
