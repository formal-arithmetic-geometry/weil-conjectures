/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.TowerExceptionalAdjunction
public import WeilConjectures.SmoothPurity.Sf.SfCondensedLowerShriek
public import WeilConjectures.SmoothPurity.Qcqs.QcqsCompactSupportRealization
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperShriekLocalizingConstructibleAdjunction
public import WeilConjectures.Mathlib.CategoryTheory.ObjectProperty.Equivalence
import WeilConjectures.AlgebraicGeometry.DimensionFiniteTypeField

/-!
# The integral right adjoint built from towers is the exceptional inverse image

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ`, `k` an algebraic closure of a finite field of
characteristic `p ≠ ℓ`, and `f : X ⟶ Y` a separated morphism of finite type between separated
`k`-schemes of finite type, with a compactification `c`. Two right adjoints of the integral
compact-support direct image `Rf_{!,𝒪_E}` are available:

* the functor `H_{f,𝒪_E}(K) = R lim_n f^!_• (red_Y K)` built from towers
  (`towerLimitRightAdjoint`), on the tower model `Dᵇc(-, 𝒪_E)` of derived complete complexes;
* the exceptional inverse image `f^!_{𝒪_E}` of the condensed model, obtained by Brown
  representability (`CondensedRing.rightDerivedUpperShriekLocalizing_padicIntegersRingObj`).

The identification of the condensed and the completed models (`condensedIntegralDerivedEquivalence`)
restricts to an equivalence of the bounded constructible parts
(`condensedIntegralConstructibleEquivalence`) under which the condensed `Rf_!(c)⟦𝒪_E⟧`
corresponds to the integral compact-support direct image of the tower model
(`condensedIntegralConstructibleLowerShriekIso`). Transporting `f^!_{𝒪_E}` and its adjunction along
it (`sfIntegralUpperShriek`, `sfIntegralUpperShriekAdjunction`), the two right adjoints are
identified by a unique isomorphism compatible with the counits
(`existsUnique_towerLimitRightAdjoint_iso_sfIntegralUpperShriek`).

## Main statements

* `AlgebraicGeometry.ProEtale.existsUnique_towerLimitRightAdjoint_iso_sfIntegralUpperShriek`:
  there is a unique counit-preserving isomorphism `H_{f,𝒪_E} ≅ f^!_{𝒪_E}`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open WeilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] (E' : PadicAlgCl.FiniteIntermediateField ℓ)
  [FiniteDimensional ℚ_[ℓ] (ULift.{u} E'.val)]

/-- On a noetherian scheme `X` of finite dimension on which `ℓ` is invertible, the bounded
constructible part of `Loc(Dᵇc(X, 𝒪_E))` in the condensed model is equivalent to the bounded
constructible integral complexes `Dᵇc(X, 𝒪_E)` of the tower model. -/
noncomputable def condensedIntegralConstructibleEquivalence (X : Scheme.{u}) [IsNoetherian X]
    (hdim : ∃ n : ℕ, topologicalKrullDim X ≤ n) (hℓ : IsUnit (ℓ : Γ(X, ⊤))) :
    ((boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E'.val)
        X)).inverseImage (ObjectProperty.ι (CondensedRing.localizingBoundedConstructible
          (Profinite.padicIntegersRingObj.{u} ℓ E'.val) X))).FullSubcategory ≌
      sfIntegralConstructibleCategory ℓ (ULift.{u} E'.val) X :=
  (ObjectProperty.inverseImageιEquivalence (ObjectProperty.le_localizingClosure _)).trans
    ((condensedIntegralDerivedEquivalence ℓ E' X).congrFullSubcategory (by
      ext K
      exact (boundedConstructible_iff_sfIntegralConstructible ℓ E' X hdim hℓ K).symm))

section LowerShriek

variable (K₀ : Type u) [Field K₀] (hK : IsUnit (ℓ : K₀)) {X Y : Scheme.{u}} {f : X ⟶ Y}
  [X.Over (Spec (.of K₀))] [Y.Over (Spec (.of K₀))]
  [LocallyOfFiniteType (X ↘ Spec (.of K₀))] [QuasiCompact (X ↘ Spec (.of K₀))]
  [LocallyOfFiniteType (Y ↘ Spec (.of K₀))] [QuasiCompact (Y ↘ Spec (.of K₀))]
  [f.IsOver (Spec (.of K₀))] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (c : Compactification f) [IsNoetherian X] [IsNoetherian Y]
  (hdimX : ∃ n : ℕ, topologicalKrullDim X ≤ n) (hdimY : ∃ n : ℕ, topologicalKrullDim Y ≤ n)
  (hℓX : IsUnit (ℓ : Γ(X, ⊤))) (hℓY : IsUnit (ℓ : Γ(Y, ⊤)))

/-- A functor `L` between the bounded constructible parts of the condensed models which is
computed by the condensed `Rf_!(c)⟦𝒪_E⟧` corresponds, under the equivalences
`condensedIntegralConstructibleEquivalence`, to the integral lower shriek
`sfCompactSupportFiniteIntegralFunctor` of the tower model. -/
noncomputable def condensedIntegralConstructibleLowerShriekIso
    (L : ((boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E'.val)
        X)).inverseImage (ObjectProperty.ι (CondensedRing.localizingBoundedConstructible
          (Profinite.padicIntegersRingObj.{u} ℓ E'.val) X))).FullSubcategory ⥤
      ((boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj.{u} ℓ E'.val)
        Y)).inverseImage (ObjectProperty.ι (CondensedRing.localizingBoundedConstructible
          (Profinite.padicIntegersRingObj.{u} ℓ E'.val) Y))).FullSubcategory)
    (hL : L ⋙ ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ≅ (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ⋙
      CondensedRing.rightDerivedLowerShriekOfCompactification
        (Profinite.padicIntegersRingObj.{u} ℓ E'.val) c) :
    (condensedIntegralConstructibleEquivalence ℓ E' X hdimX hℓX).inverse ⋙ L ⋙
        (condensedIntegralConstructibleEquivalence ℓ E' Y hdimY hℓY).functor ≅
      sfCompactSupportFiniteIntegralFunctor ℓ K₀ hK c (ULift.{u} E'.val) := by
  let eX := condensedIntegralConstructibleEquivalence ℓ E' X hdimX hℓX
  let ιX := ObjectProperty.ι ((boundedConstructible (condensedRingObj
      (Profinite.padicIntegersRingObj.{u} ℓ E'.val) X)).inverseImage (ObjectProperty.ι
        (CondensedRing.localizingBoundedConstructible
          (Profinite.padicIntegersRingObj.{u} ℓ E'.val) X))) ⋙ ObjectProperty.ι _
  let ΦX := (condensedIntegralDerivedEquivalence ℓ E' X).functor
  let ΦY := (condensedIntegralDerivedEquivalence ℓ E' Y).functor
  let Rf := CondensedRing.rightDerivedLowerShriekOfCompactification
    (Profinite.padicIntegersRingObj.{u} ℓ E'.val) c
  let image := PurCompactSupport.image (PurCompactSupport.completed ℓ (ULift.{u} E'.val)) c
  let jX := (sfIntegralConstructible ℓ (ULift.{u} E'.val) X).ι
  let a : eX.inverse ⋙ (L ⋙ ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ⋙ ΦY ≅
      eX.inverse ⋙ (ιX ⋙ Rf) ⋙ ΦY :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight hL _)
  let b : eX.inverse ⋙ (ιX ⋙ Rf) ⋙ ΦY ≅ eX.inverse ⋙ ιX ⋙ ΦX ⋙ image :=
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (condensedIntegralDerivedLowerShriekIso ℓ E' c))
  let e₀ : eX.inverse ⋙ ιX ⋙ ΦX ≅ jX :=
    Iso.refl (eX.inverse ⋙ eX.functor ⋙ jX) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eX.counitIso _ ≪≫
        Functor.leftUnitor _
  let d : eX.inverse ⋙ ιX ⋙ ΦX ⋙ image ≅ jX ⋙ image :=
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₀ _
  exact ((sfIntegralConstructible ℓ (ULift.{u} E'.val) Y).fullyFaithfulι.whiskeringRight
    _).preimageIso (a ≪≫ b ≪≫ d ≪≫ sfQcqsCompactSupportRealization ℓ (ULift.{u} E'.val) K₀ hK c)

end LowerShriek

end AlgebraicGeometry.ProEtale

end

public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open WeilConjectures

section FiniteFieldDatum

variable (D : FiniteFieldDatum.{u})

private theorem charP_k : CharP D.k D.p := by
  let : Fintype D.k₀ := Fintype.ofFinite _
  have : Fact D.p.Prime := ⟨D.prime⟩
  have : CharP D.k₀ D.p := charP_of_card_eq_prime_pow (by
    rw [← Nat.card_eq_fintype_card, D.card_base, D.cardinality_eq])
  exact charP_of_injective_algebraMap' D.k₀ D.p

private theorem fact_ringChar_prime : Fact (ringChar D.k).Prime :=
  ⟨by have := charP_k D; rw [ringChar.eq D.k D.p]; exact D.prime⟩

private theorem fact_ringChar_ne (ℓ : ℕ) (hl : ℓ ≠ D.p) : Fact (ringChar D.k ≠ ℓ) :=
  ⟨by have := charP_k D; rw [ringChar.eq D.k D.p]; exact Ne.symm hl⟩

private theorem isSepClosed_k : Finite D.k ∨ IsSepClosed D.k :=
  have := IsAlgClosure.isAlgClosed D.k₀ (K := D.k)
  Or.inr inferInstance

variable (Z : Scheme.{u}) [Z.Over (Spec (.of D.k))]

private theorem isNoetherian_of_over [LocallyOfFiniteType (Z ↘ Spec (.of D.k))]
    [QuasiCompact (Z ↘ Spec (.of D.k))] : IsNoetherian Z := by
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (.of D.k))
  have : IsLocallyNoetherian Z :=
    LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of D.k))
  exact ⟨⟩

private theorem exists_topologicalKrullDim_le [LocallyOfFiniteType (Z ↘ Spec (.of D.k))]
    [QuasiCompact (Z ↘ Spec (.of D.k))] : ∃ n : ℕ, topologicalKrullDim Z ≤ n := by
  have h := topologicalKrullDim_lt_top_of_finiteType (Z ↘ Spec (.of D.k))
  generalize topologicalKrullDim Z = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact ⟨0, bot_le⟩
  | coe m =>
    induction m using ENat.recTopCoe with
    | top => exact absurd h (lt_irrefl _)
    | coe n => exact ⟨n, le_rfl⟩

private theorem isUnit_ell (ℓ : ℕ) [Fact ℓ.Prime] (hl : ℓ ≠ D.p) : IsUnit (ℓ : Γ(Z, ⊤)) := by
  have h := (PurCompactSupport.coefficientPrimeUnit ℓ D hl).map
    ((Z ↘ Spec (.of D.k)).appTop.hom.comp (Scheme.ΓSpecIso (.of D.k)).inv.hom)
  simpa using h

end FiniteFieldDatum

variable (ℓ : ℕ) [Fact ℓ.Prime] (E' : PadicAlgCl.FiniteIntermediateField ℓ)
  [FiniteDimensional ℚ_[ℓ] (ULift.{u} E'.val)]
  (D : FiniteFieldDatum.{u}) (hl : ℓ ≠ D.p) {X Y : Scheme.{u}}
  [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
  [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
  [IsSeparated (Y ↘ Spec (.of D.k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f]
  [QuasiCompact f] (c : Compactification f)

/-- The exceptional inverse image `f^!_{𝒪_E}` of the condensed model (the right adjoint of
`Rf_!` given by Brown representability), restricted to bounded constructible complexes and
transported to the tower model `Dᵇc(-, 𝒪_E)` along `condensedIntegralConstructibleEquivalence`. -/
noncomputable def sfIntegralUpperShriek :
    sfIntegralConstructibleCategory ℓ (ULift.{u} E'.val) Y ⥤
      sfIntegralConstructibleCategory ℓ (ULift.{u} E'.val) X :=
  haveI := fact_ringChar_prime D
  haveI := fact_ringChar_ne D ℓ hl
  haveI := isNoetherian_of_over D X
  haveI := isNoetherian_of_over D Y
  haveI : IsSeparated (X ↘ Spec (.of D.k)) := by
    rw [← comp_over f (Spec (.of D.k))]; infer_instance
  let Λ := Profinite.padicIntegersRingObj.{u} ℓ E'.val
  have hG :=
    CondensedRing.boundedConstructible_rightDerivedUpperShriekLocalizing_padicIntegersRingObj_obj
      ℓ _ _ c (isSepClosed_k D) (comp_over f (Spec (.of D.k))) E'.val
  (condensedIntegralConstructibleEquivalence ℓ E' Y (exists_topologicalKrullDim_le D Y)
      (isUnit_ell D Y ℓ hl)).inverse ⋙
    ((boundedConstructible (condensedRingObj Λ X)).inverseImage (ObjectProperty.ι _)).lift
      (((boundedConstructible (condensedRingObj Λ Y)).inverseImage (ObjectProperty.ι _)).ι ⋙
        CondensedRing.rightDerivedUpperShriekLocalizing_padicIntegersRingObj ℓ
          (X ↘ Spec (.of D.k)) (Y ↘ Spec (.of D.k)) c (isSepClosed_k D) E'.val)
      (fun L ↦ hG L.obj L.property) ⋙
    (condensedIntegralConstructibleEquivalence ℓ E' X (exists_topologicalKrullDim_le D X)
      (isUnit_ell D X ℓ hl)).functor

/-- The adjunction `Rf_{!,𝒪_E} ⊣ f^!_{𝒪_E}` on the tower model `Dᵇc(-, 𝒪_E)`, transported from
the adjunction of the condensed model (Brown representability) along
`condensedIntegralConstructibleEquivalence`, using the identification
`condensedIntegralConstructibleLowerShriekIso` of the two compact-support direct images. -/
noncomputable def sfIntegralUpperShriekAdjunction :
    sfCompactSupportFiniteIntegralFunctor ℓ D.k (PurCompactSupport.coefficientPrimeUnit ℓ D hl) c
        (ULift.{u} E'.val) ⊣ sfIntegralUpperShriek ℓ E' D hl f c :=
  haveI := fact_ringChar_prime D
  haveI := fact_ringChar_ne D ℓ hl
  haveI := isNoetherian_of_over D X
  haveI := isNoetherian_of_over D Y
  haveI : IsSeparated (X ↘ Spec (.of D.k)) := by
    rw [← comp_over f (Spec (.of D.k))]; infer_instance
  let eX := condensedIntegralConstructibleEquivalence ℓ E' X (exists_topologicalKrullDim_le D X)
    (isUnit_ell D X ℓ hl)
  let eY := condensedIntegralConstructibleEquivalence ℓ E' Y (exists_topologicalKrullDim_le D Y)
    (isUnit_ell D Y ℓ hl)
  ((eX.symm.toAdjunction.comp
      (CondensedRing.boundedConstructibleUpperShriekLocalizingAdjunction_padicIntegersRingObj ℓ
        (X ↘ Spec (.of D.k)) (Y ↘ Spec (.of D.k)) c (isSepClosed_k D)
        (CategoryTheory.comp_over f (Spec (.of D.k))) E'.val)).comp eY.toAdjunction).ofNatIsoLeft
    (Functor.associator _ _ _ ≪≫ condensedIntegralConstructibleLowerShriekIso ℓ E' D.k
      (PurCompactSupport.coefficientPrimeUnit ℓ D hl) c (exists_topologicalKrullDim_le D X)
      (exists_topologicalKrullDim_le D Y) (isUnit_ell D X ℓ hl) (isUnit_ell D Y ℓ hl) _
      (Iso.refl _))

/-- **The integral right adjoint built from towers is the exceptional inverse image.** The functor
`H_{f,𝒪_E}(K) = R lim_n f^!_• (red_Y K)` built from towers (`towerLimitRightAdjoint`) is identified
with the exceptional inverse image `f^!_{𝒪_E}` of the condensed model, transported to the tower
model (`sfIntegralUpperShriek`), by a unique isomorphism compatible with the counits of the two
adjunctions `Rf_{!,𝒪_E} ⊣ H_{f,𝒪_E}` (`towerLimitAdjunction`) and
`Rf_{!,𝒪_E} ⊣ f^!_{𝒪_E}` (`sfIntegralUpperShriekAdjunction`). -/
theorem existsUnique_towerLimitRightAdjoint_iso_sfIntegralUpperShriek :
    ∃! e : towerLimitRightAdjoint ℓ (ULift.{u} E'.val) D hl f c ≅
        sfIntegralUpperShriek ℓ E' D hl f c, ∀ N,
      (sfCompactSupportFiniteIntegralFunctor ℓ D.k (PurCompactSupport.coefficientPrimeUnit ℓ D hl)
        c (ULift.{u} E'.val)).map (e.hom.app N) ≫
          (sfIntegralUpperShriekAdjunction ℓ E' D hl f c).counit.app N =
        (towerLimitAdjunction ℓ (ULift.{u} E'.val) D hl f c).counit.app N :=
  existsUnique_towerLimitRightAdjoint_iso ℓ (ULift.{u} E'.val) D hl f c _
    (sfIntegralUpperShriekAdjunction ℓ E' D hl f c)

end AlgebraicGeometry.ProEtale
