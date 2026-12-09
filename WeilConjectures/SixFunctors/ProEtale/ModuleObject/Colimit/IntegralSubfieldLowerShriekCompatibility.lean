/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateVCompIsIso
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralSubfieldUpperShriekCompatibility
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperShriek

/-!
# Compatibility of `Rf_!` and `Rf^!` with the extension of scalars along `𝒪_E ⟶ 𝒪_F`

Let `ℓ` be a prime, `E ≤ F` finite subextensions of `ℚ̄_ℓ / ℚ_ℓ` with rings of integers
`𝒪_E ⊆ 𝒪_F`, and `k` a field of characteristic `p ≠ ℓ`. For a separated `k`-scheme of finite type
`X` write `T_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ Dᵇc(X)⟦𝒪_F⟧` for the extension of scalars
(`ProEtale.CondensedRing.boundedConstructibleExtendScalarsIntegralSubfield`). For a morphism
`f : X ⟶ Y` of separated `k`-schemes of finite type:

* **(Pull)** `Lf^*_{𝒪_E} ⋙ T_X ≅ T_Y ⋙ Lf^*_{𝒪_F}`
  (`ProEtale.CondensedRing.boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso`);
* **(Shriek)** `j_!^{𝒪_E} ⋙ T_X ≅ T_U ⋙ j_!^{𝒪_F}` for an open immersion `j`
  (`boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso`),
  and `Rf_!^{𝒪_E} ⋙ T_Y ≅ T_X ⋙ Rf_!^{𝒪_F}` along the chosen compactification
  (`ProEtale.CondensedRing.boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso`);
* **the exchange for `f^!`** `β : Rf^!_{𝒪_E} ⋙ T_X ⟶ T_Y ⋙ Rf^!_{𝒪_F}`, the mate of the inverse
  of (Shriek)
  (`ProEtale.CondensedRing.boundedConstructibleUpperShriekExtendScalarsIntegralSubfield`),
  is an isomorphism
  (`ProEtale.CondensedRing.isIso_boundedConstructibleUpperShriekExtendScalarsIntegralSubfield`):
  for every `K ∈ Dᵇc(Y)⟦𝒪_E⟧`, `(f^!_{𝒪_E} K)_{𝒪_F} ⟶ f^!_{𝒪_F} (K_{𝒪_F})` is an isomorphism.

## Implementation details

Along a compactification `c = (X ⟶[i] Z ⟶[g] Y)` of `f`, the exchange for `f^!` is the horizontal
composite of the exchanges for the proper part `g` and for the open immersion `i`
(`CategoryTheory.mateEquiv_hcomp`). The former is an isomorphism by
`ProEtale.CondensedRing.isIso_mateEquiv_boundedConstructibleLowerStarExtendScalarsIntegralSubfield`,
the latter because `i_!` is fully faithful and `i^*` commutes with `T` by (Pull).
-/
@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F)
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

/-! ### (Pull) -/

section UpperStar

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (f : X ⟶ Y)

/-- **(Pull)** on bounded constructible complexes, for the inclusion `𝒪_E ⟶ 𝒪_F`:
`Lf^*_{𝒪_E} ⋙ T_X ≅ T_Y ⋙ Lf^*_{𝒪_F}`, the restriction of
`ProEtale.CondensedRing.derivedPullIso` along the fully faithful inclusions. -/
noncomputable def boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso :
    boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ f ⋙
        boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h ≅
      boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h ⋙
        boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.1) ℓ f :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (boundedConstructibleExtendScalarsIntegralSubfieldCompatibility X.left ℓ h) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (boundedConstructibleUpperStarCompatibility _ ℓ f) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (derivedPullIso (finiteCoefficientIntegersPointMap ℓ h) f.left) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (boundedConstructibleExtendScalarsIntegralSubfieldCompatibility Y.left ℓ h).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (boundedConstructibleUpperStarCompatibility _ ℓ f).symm ≪≫
      (Functor.associator _ _ _).symm)

end UpperStar

/-! ### (Shriek) for an open immersion -/

section OpenImmersion

variable {U X : Over (Spec (.of k))}
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]
  (j : U ⟶ X) [IsOpenImmersion j.left]

/-- **(Shriek)** on bounded constructible complexes, for the inclusion `𝒪_E ⟶ 𝒪_F` and an open
immersion `j`: `j_!^{𝒪_E} ⋙ T_X ≅ T_U ⋙ j_!^{𝒪_F}`, the restriction of
`ProEtale.CondensedRing.derivedOpenImmersionShriekIso`. -/
noncomputable def boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso :
    boundedConstructibleOpenImmersionLowerShriek (Profinite.padicIntegersRingObj ℓ E.1) ℓ j ⋙
        boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h ≅
      boundedConstructibleExtendScalarsIntegralSubfield U.left ℓ h ⋙
        boundedConstructibleOpenImmersionLowerShriek (Profinite.padicIntegersRingObj ℓ F.1) ℓ j :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (boundedConstructibleExtendScalarsIntegralSubfieldCompatibility X.left ℓ h) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (boundedConstructibleOpenImmersionLowerShriekCompatibility _ ℓ j) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (derivedOpenImmersionShriekIso (finiteCoefficientIntegersPointMap ℓ h) j.left) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (boundedConstructibleExtendScalarsIntegralSubfieldCompatibility U.left ℓ h).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (boundedConstructibleOpenImmersionLowerShriekCompatibility _ ℓ j).symm ≪≫
      (Functor.associator _ _ _).symm)

/-- The exchange `j^*_{𝒪_E} ⋙ T_U ⟶ T_X ⋙ j^*_{𝒪_F}` for an open immersion `j`: the mate of
the inverse of (Shriek) under the adjunctions `j_! ⊣ j^*`. -/
noncomputable def boundedConstructibleOpenImmersionUpperStarExtendScalarsIntegralSubfield :
    boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ j ⋙
        boundedConstructibleExtendScalarsIntegralSubfield U.left ℓ h ⟶
      boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h ⋙
        boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.1) ℓ j :=
  mateEquiv (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ j)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ j)
    (boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso ℓ h j).inv

/-- The exchange for an open immersion `j` is an isomorphism: `j_!` is fully faithful on both
sides, and `j^*` commutes with the extension of scalars by (Pull). -/
instance isIso_boundedConstructibleOpenImmersionUpperStarExtendScalarsIntegralSubfield :
    IsIso (boundedConstructibleOpenImmersionUpperStarExtendScalarsIntegralSubfield ℓ h j) :=
  isIso_mateEquiv_of_isIso_unit _ _ _
    (boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso ℓ h j).symm

end OpenImmersion

/-! ### (Shriek) and the exchange for `f^!` -/

section Shriek

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

section OfCompactification

variable {f : X ⟶ Y} (c : Compactification f.left)

/-- **(Shriek)** on bounded constructible complexes along a compactification
`c = (X ⟶[i] Z ⟶[g] Y)` of `f`, for the inclusion `𝒪_E ⟶ 𝒪_F`:
`Rf_!(c)^{𝒪_E} ⋙ T_Y ≅ T_X ⋙ Rf_!(c)^{𝒪_F}`, composed of (Shriek) for the open immersion `i`
and (Push) for the proper `g`. -/
noncomputable def
    boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso :
    PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E.1 c ⋙
        boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h ≅
      boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h ⋙
        PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ F.1 c :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (asIso (boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h c.overG)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso ℓ h c.overI)
        _ ≪≫
    Functor.associator _ _ _

/-- The inverse of (Shriek) along a compactification is the vertical composite of the inverses of
(Shriek) for the open immersion and of (Push) for the proper part. -/
lemma boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso_inv :
    (boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso ℓ h c).inv =
      TwoSquare.vComp
        (boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso ℓ h
          c.overI).inv
        (inv (boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h c.overG)) := by
  ext K
  simp [boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso,
    TwoSquare.vComp]

/-- The exchange `Rg^!_{𝒪_E} ⋙ T_Z ⟶ T_Y ⋙ Rg^!_{𝒪_F}` for the proper part `g` of a
compactification: the mate of the inverse of (Push) under the adjunctions `Rg_* ⊣ Rg^!`. -/
noncomputable def boundedConstructibleProperUpperShriekExtendScalarsIntegralSubfield :
    (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.1 c.overG).rightAdjoint ⋙
        boundedConstructibleExtendScalarsIntegralSubfield c.overObj.left ℓ h ⟶
      boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h ⋙
        (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.1 c.overG).rightAdjoint :=
  mateEquiv (Adjunction.ofIsLeftAdjoint _) (Adjunction.ofIsLeftAdjoint _)
    (TwoSquare.mk (boundedConstructibleExtendScalarsIntegralSubfield c.overObj.left ℓ h)
      (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.1 c.overG)
      (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.1 c.overG)
      (boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h)
      (inv (boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h c.overG)))

/-- The exchange for the proper part of a compactification is an isomorphism. -/
instance isIso_boundedConstructibleProperUpperShriekExtendScalarsIntegralSubfield :
    IsIso (boundedConstructibleProperUpperShriekExtendScalarsIntegralSubfield ℓ h c) :=
  isIso_mateEquiv_boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h c.overG

/-- The exchange `Rf^!(c)_{𝒪_E} ⋙ T_X ⟶ T_Y ⋙ Rf^!(c)_{𝒪_F}` along a compactification `c`: the
mate of the inverse of (Shriek) under the adjunctions `Rf_!(c) ⊣ Rf^!(c)`. -/
noncomputable def boundedConstructibleUpperShriekOfCompactificationExtendScalarsIntegralSubfield :
    PadicIntegersRingObj.boundedConstructibleUpperShriekOfCompactification ℓ E.1 c ⋙
        boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h ⟶
      boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h ⋙
        PadicIntegersRingObj.boundedConstructibleUpperShriekOfCompactification ℓ F.1 c :=
  mateEquiv
    (PadicIntegersRingObj.boundedConstructibleUpperShriekOfCompactificationAdjunction ℓ E.1 c)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekOfCompactificationAdjunction ℓ F.1 c)
    (boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso ℓ h c).inv

/-- `CategoryTheory.mateEquiv_hcomp` for composite adjunctions, functors and a square given by
name, each identified with the composite one by its own equality, so that none of these
identifications unfolds an adjunction. -/
private lemma mateEquiv_heq_hComp_of_heq
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Category A₁] [Category A₂] [Category A₃] [Category B₁]
    [Category B₂] [Category B₃] {G : A₁ ⥤ B₁} {H : A₂ ⥤ B₂} {K : A₃ ⥤ B₃}
    {L₁ : A₁ ⥤ A₂} {R₁ : A₂ ⥤ A₁} {L₂ : B₁ ⥤ B₂} {R₂ : B₂ ⥤ B₁}
    {L₃ : A₂ ⥤ A₃} {R₃ : A₃ ⥤ A₂} {L₄ : B₂ ⥤ B₃} {R₄ : B₃ ⥤ B₂}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare H L₃ L₄ K)
    {L₁₃ : A₁ ⥤ A₃} {R₃₁ : A₃ ⥤ A₁} {L₂₄ : B₁ ⥤ B₃} {R₄₂ : B₃ ⥤ B₁}
    (adj₁₃ : L₁₃ ⊣ R₃₁) (adj₂₄ : L₂₄ ⊣ R₄₂) (γ : TwoSquare G L₁₃ L₂₄ K)
    (hL₁₃ : L₁₃ = L₁ ⋙ L₃) (hR₃₁ : R₃₁ = R₃ ⋙ R₁) (hL₂₄ : L₂₄ = L₂ ⋙ L₄)
    (hR₄₂ : R₄₂ = R₄ ⋙ R₂) (hadj₁₃ : HEq adj₁₃ (adj₁.comp adj₃))
    (hadj₂₄ : HEq adj₂₄ (adj₂.comp adj₄)) (hγ : HEq γ (TwoSquare.vComp α β)) :
    HEq (mateEquiv adj₁₃ adj₂₄ γ)
      (TwoSquare.hComp (mateEquiv adj₃ adj₄ β) (mateEquiv adj₁ adj₂ α)) := by
  subst hL₁₃ hR₃₁ hL₂₄ hR₄₂
  obtain rfl := eq_of_heq hadj₁₃
  obtain rfl := eq_of_heq hadj₂₄
  obtain rfl := eq_of_heq hγ
  exact heq_of_eq (mateEquiv_hcomp adj₁ adj₂ adj₃ adj₄ α β)

/-- The exchange for `f^!` along a compactification `c = (X ⟶[i] Z ⟶[g] Y)` is the horizontal
composite of the exchange for the proper part `g` and of the exchange for the open immersion
`i`. -/
lemma boundedConstructibleUpperShriekOfCompactificationExtendScalarsIntegralSubfield_eq :
    boundedConstructibleUpperShriekOfCompactificationExtendScalarsIntegralSubfield ℓ h c =
      TwoSquare.hComp (boundedConstructibleProperUpperShriekExtendScalarsIntegralSubfield ℓ h c)
        (boundedConstructibleOpenImmersionUpperStarExtendScalarsIntegralSubfield ℓ h c.overI) := by
  have h' :=
    boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso_inv ℓ h c
  unfold boundedConstructibleUpperShriekOfCompactificationExtendScalarsIntegralSubfield
  exact eq_of_heq (mateEquiv_heq_hComp_of_heq
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      (Profinite.padicIntegersRingObj ℓ E.1) ℓ c.overI)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      (Profinite.padicIntegersRingObj ℓ F.1) ℓ c.overI)
    (Adjunction.ofIsLeftAdjoint (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.1 c.overG))
    (Adjunction.ofIsLeftAdjoint (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.1 c.overG))
    (boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso ℓ h c.overI).inv
    (inv (boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h c.overG))
    (PadicIntegersRingObj.boundedConstructibleUpperShriekOfCompactificationAdjunction ℓ E.1 c)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekOfCompactificationAdjunction ℓ F.1 c)
    (boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso ℓ h c).inv
    rfl rfl rfl rfl (HEq.refl _) (HEq.refl _) (heq_of_eq h'))

/-- The exchange for `f^!` along a compactification `c` is an isomorphism. -/
instance isIso_boundedConstructibleUpperShriekOfCompactificationExtendScalarsIntegralSubfield :
    IsIso
      (boundedConstructibleUpperShriekOfCompactificationExtendScalarsIntegralSubfield ℓ h c) := by
  rw [boundedConstructibleUpperShriekOfCompactificationExtendScalarsIntegralSubfield_eq]
  exact TwoSquare.isIso_hComp _ _

end OfCompactification

variable (f : X ⟶ Y)

/-- **(Shriek)** on bounded constructible complexes, for the inclusion `𝒪_E ⟶ 𝒪_F`:
`Rf_!^{𝒪_E} ⋙ T_Y ≅ T_X ⋙ Rf_!^{𝒪_F}`, along the chosen compactification. -/
noncomputable def boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso :
    PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.1 f ⋙
        boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h ≅
      boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h ⋙
        PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ F.1 f :=
  boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso ℓ h
    (compactificationOverField f)

/-- **The exchange for `f^!`**, for the inclusion `𝒪_E ⟶ 𝒪_F`: the canonical natural
transformation `Rf^!_{𝒪_E} ⋙ T_X ⟶ T_Y ⋙ Rf^!_{𝒪_F}`, the mate of the inverse of (Shriek)
(`boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso`) under the adjunctions
`Rf_! ⊣ Rf^!`. -/
noncomputable def boundedConstructibleUpperShriekExtendScalarsIntegralSubfield :
    PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.1 f ⋙
        boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h ⟶
      boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h ⋙
        PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ F.1 f :=
  mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.1 f)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ F.1 f)
    (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h f).inv

/-- **The exchange for `f^!` is an isomorphism** for the inclusion `𝒪_E ⟶ 𝒪_F`: the
comparison `Rf^!_{𝒪_E} ⋙ T_X ⟶ T_Y ⋙ Rf^!_{𝒪_F}` is an isomorphism on bounded constructible
complexes. -/
theorem isIso_boundedConstructibleUpperShriekExtendScalarsIntegralSubfield :
    IsIso (boundedConstructibleUpperShriekExtendScalarsIntegralSubfield ℓ h f) :=
  isIso_boundedConstructibleUpperShriekOfCompactificationExtendScalarsIntegralSubfield ℓ h _

end Shriek

end AlgebraicGeometry.ProEtale.CondensedRing
