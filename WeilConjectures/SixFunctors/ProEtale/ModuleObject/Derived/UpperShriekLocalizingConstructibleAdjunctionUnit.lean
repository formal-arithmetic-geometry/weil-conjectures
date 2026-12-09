/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperShriekLocalizingConstructibleAdjunction

/-!
# The exceptional adjunction on `Dᵇc` has the ambient unit and counit, `ℓ`-adic coefficients

For the `ℓ`-adic coefficient rings `Λ = E, 𝒪_E, ℚ̄_ℓ` and a compactification `c` of a morphism
`f : X ⟶ Y` of separated finite-type `k`-schemes, the adjunction `Rf_! ⊣ f^!` on `Dᵇc = Dctf`
(`boundedConstructibleUpperShriekLocalizingAdjunction_continuousMapRingObj` and its analogues) is
the restriction of the adjunction `Rf_! ⊣ f^!` on `Loc(Dᵇc)`: its unit, counit and adjunction
bijection are those of the ambient adjunction
(`boundedConstructibleUpperShriekLocalizingAdjunction_continuousMapRingObj_unit_app_hom`, ...).

The general input is that an adjunction restricted to full subcategories along
`CategoryTheory.Adjunction.restrictObjectProperty` has the ambient unit, counit and adjunction
bijection (`CategoryTheory.Adjunction.restrictObjectProperty_unit_app_hom`, ...).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj

namespace CategoryTheory.Adjunction

variable {C : Type*} {D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) (P : ObjectProperty C) (Q : ObjectProperty D) (hF : ∀ X, P X → Q (F.obj X))
  (hG : ∀ Y, Q Y → P (G.obj Y))

/-- The unit of the restriction of an adjunction to full subcategories is the ambient unit. -/
@[simp]
lemma restrictObjectProperty_unit_app_hom (X : P.FullSubcategory) :
    ((adj.restrictObjectProperty P Q hF hG).unit.app X).hom = adj.unit.app X.obj := by
  refine (map_restrictFullyFaithful_unit_app adj P.fullyFaithfulι Q.fullyFaithfulι
    (Q.liftCompιIso _ _).symm (P.liftCompιIso _ _).symm X).trans ?_
  simp [ObjectProperty.liftCompιIso]

/-- The counit of the restriction of an adjunction to full subcategories is the ambient counit. -/
@[simp]
lemma restrictObjectProperty_counit_app_hom (Y : Q.FullSubcategory) :
    ((adj.restrictObjectProperty P Q hF hG).counit.app Y).hom = adj.counit.app Y.obj := by
  refine (map_restrictFullyFaithful_counit_app adj P.fullyFaithfulι Q.fullyFaithfulι
    (Q.liftCompιIso _ _).symm (P.liftCompιIso _ _).symm Y).trans ?_
  simp [ObjectProperty.liftCompιIso]

/-- The adjunction bijection of the restriction of an adjunction to full subcategories is the
ambient adjunction bijection. -/
lemma restrictObjectProperty_homEquiv_apply_hom {X : P.FullSubcategory} {Y : Q.FullSubcategory}
    (g : (Q.lift (P.ι ⋙ F) (fun X ↦ hF X.obj X.property)).obj X ⟶ Y) :
    ((adj.restrictObjectProperty P Q hF hG).homEquiv X Y g).hom =
      adj.homEquiv X.obj Y.obj g.hom := by
  simp [homEquiv_unit]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {X Y : Scheme.{u}} (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX] [QuasiCompact aX]
  [IsSeparated aX] (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aY] [QuasiCompact aY]
  [IsSeparated aY] {f : X ⟶ Y} (c : Compactification f)
  (hk : Finite k ∨ IsSepClosed k) (hf : f ≫ aY = aX)

/-! ### Coefficients `E` -/

/-- The unit of the adjunction `Rf_! ⊣ f^!` on `Dᵇc(-)⟦E⟧` is the unit of the adjunction
`Rf_! ⊣ f^!` on `Loc(Dᵇc(-)⟦E⟧)`. -/
@[simp]
lemma boundedConstructibleUpperShriekLocalizingAdjunction_continuousMapRingObj_unit_app_hom
    (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (K : ((boundedConstructible
      (condensedRingObj (Profinite.continuousMapRingObj.{u} E) X)).inverseImage
        (ObjectProperty.ι _)).FullSubcategory) :
    ((boundedConstructibleUpperShriekLocalizingAdjunction_continuousMapRingObj ℓ aX aY c hk hf
      E).unit.app K).hom =
      (rightDerivedUpperShriekLocalizingAdjunction_continuousMapRingObj ℓ aX aY c hk E).unit.app
        K.obj := by
  simp [boundedConstructibleUpperShriekLocalizingAdjunction_continuousMapRingObj,
    boundedConstructibleUpperShriekLocalizingAdjunction]

/-- The counit of the adjunction `Rf_! ⊣ f^!` on `Dᵇc(-)⟦E⟧` is the counit of the adjunction
`Rf_! ⊣ f^!` on `Loc(Dᵇc(-)⟦E⟧)`. -/
@[simp]
lemma boundedConstructibleUpperShriekLocalizingAdjunction_continuousMapRingObj_counit_app_hom
    (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (L : ((boundedConstructible
      (condensedRingObj (Profinite.continuousMapRingObj.{u} E) Y)).inverseImage
        (ObjectProperty.ι _)).FullSubcategory) :
    ((boundedConstructibleUpperShriekLocalizingAdjunction_continuousMapRingObj ℓ aX aY c hk hf
      E).counit.app L).hom =
      (rightDerivedUpperShriekLocalizingAdjunction_continuousMapRingObj ℓ aX aY c hk E).counit.app
        L.obj := by
  simp [boundedConstructibleUpperShriekLocalizingAdjunction_continuousMapRingObj,
    boundedConstructibleUpperShriekLocalizingAdjunction]

/-! ### Coefficients `𝒪_E` -/

/-- The unit of the adjunction `Rf_! ⊣ f^!` on `Dᵇc(-)⟦𝒪_E⟧` is the unit of the adjunction
`Rf_! ⊣ f^!` on `Loc(Dᵇc(-)⟦𝒪_E⟧)`. -/
@[simp]
lemma boundedConstructibleUpperShriekLocalizingAdjunction_padicIntegersRingObj_unit_app_hom
    (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
    [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
    (K : ((boundedConstructible
      (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E) X)).inverseImage
        (ObjectProperty.ι _)).FullSubcategory) :
    ((boundedConstructibleUpperShriekLocalizingAdjunction_padicIntegersRingObj ℓ aX aY c hk hf
      E).unit.app K).hom =
      (rightDerivedUpperShriekLocalizingAdjunction_padicIntegersRingObj ℓ aX aY c hk E).unit.app
        K.obj := by
  simp [boundedConstructibleUpperShriekLocalizingAdjunction_padicIntegersRingObj,
    boundedConstructibleUpperShriekLocalizingAdjunction]

/-- The counit of the adjunction `Rf_! ⊣ f^!` on `Dᵇc(-)⟦𝒪_E⟧` is the counit of the adjunction
`Rf_! ⊣ f^!` on `Loc(Dᵇc(-)⟦𝒪_E⟧)`. -/
@[simp]
lemma boundedConstructibleUpperShriekLocalizingAdjunction_padicIntegersRingObj_counit_app_hom
    (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
    [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
    (L : ((boundedConstructible
      (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E) Y)).inverseImage
        (ObjectProperty.ι _)).FullSubcategory) :
    ((boundedConstructibleUpperShriekLocalizingAdjunction_padicIntegersRingObj ℓ aX aY c hk hf
      E).counit.app L).hom =
      (rightDerivedUpperShriekLocalizingAdjunction_padicIntegersRingObj ℓ aX aY c hk E).counit.app
        L.obj := by
  simp [boundedConstructibleUpperShriekLocalizingAdjunction_padicIntegersRingObj,
    boundedConstructibleUpperShriekLocalizingAdjunction]

/-! ### Coefficients `ℚ̄_ℓ` -/

/-- The unit of the adjunction `Rf_! ⊣ f^!` on `Dᵇc(-)⟦ℚ̄_ℓ⟧` is the unit of the adjunction
`Rf_! ⊣ f^!` on `Loc(Dᵇc(-)⟦ℚ̄_ℓ⟧)`. -/
@[simp]
lemma boundedConstructibleUpperShriekLocalizingAdjunction_padicAlgClRingObj_unit_app_hom
    (K : ((boundedConstructible
      (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) X)).inverseImage
        (ObjectProperty.ι _)).FullSubcategory) :
    ((boundedConstructibleUpperShriekLocalizingAdjunction_padicAlgClRingObj ℓ aX aY c hk
      hf).unit.app K).hom =
      (rightDerivedUpperShriekLocalizingAdjunction_padicAlgClRingObj ℓ aX aY c hk).unit.app
        K.obj := by
  simp [boundedConstructibleUpperShriekLocalizingAdjunction_padicAlgClRingObj,
    boundedConstructibleUpperShriekLocalizingAdjunction]

/-- The counit of the adjunction `Rf_! ⊣ f^!` on `Dᵇc(-)⟦ℚ̄_ℓ⟧` is the counit of the adjunction
`Rf_! ⊣ f^!` on `Loc(Dᵇc(-)⟦ℚ̄_ℓ⟧)`. -/
@[simp]
lemma boundedConstructibleUpperShriekLocalizingAdjunction_padicAlgClRingObj_counit_app_hom
    (L : ((boundedConstructible
      (condensedRingObj (Profinite.padicAlgClRingObj.{u} ℓ) Y)).inverseImage
        (ObjectProperty.ι _)).FullSubcategory) :
    ((boundedConstructibleUpperShriekLocalizingAdjunction_padicAlgClRingObj ℓ aX aY c hk
      hf).counit.app L).hom =
      (rightDerivedUpperShriekLocalizingAdjunction_padicAlgClRingObj ℓ aX aY c hk).counit.app
        L.obj := by
  simp [boundedConstructibleUpperShriekLocalizingAdjunction_padicAlgClRingObj,
    boundedConstructibleUpperShriekLocalizingAdjunction]

end AlgebraicGeometry.ProEtale.CondensedRing
