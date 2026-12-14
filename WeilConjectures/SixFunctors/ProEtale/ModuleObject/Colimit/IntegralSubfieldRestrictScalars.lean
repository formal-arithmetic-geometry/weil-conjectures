/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.BoundedConstructibleExtendScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.SubfieldRestrictScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicIntegersFinite

/-!
# Extension and restriction of scalars along `𝒪_{E,X} ⟶ 𝒪_{F,X}` on bounded constructible complexes

Let `E ≤ F` be finite subextensions of `ℚ̄_ℓ / ℚ_ℓ`, with rings of integers `𝒪_E ⊆ 𝒪_F`, and `X` a
scheme. Write `a_X : 𝒪_{E,X} ⟶ 𝒪_{F,X}` for the coefficient change induced by the inclusion
`𝒪̲_E ⟶ 𝒪̲_F` (`AlgebraicGeometry.ProEtale.finiteCoefficientIntegersPointMap`). Since `𝒪_F` is a
finite free `𝒪_E`-module, so is `𝒪_{F,X}` over `𝒪_{E,X}`
(`AlgebraicGeometry.ProEtale.cartesianCoefficients_finiteFree`). Hence:

* the derived extension of scalars along `a_X` preserves bounded constructible complexes, and
  restricts to `T_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ Dᵇc(X)⟦𝒪_F⟧`
  (`ProEtale.CondensedRing.boundedConstructibleExtendScalarsIntegralSubfield`);
* the restriction of scalars along `a_X` preserves bounded constructible complexes
  (`ProEtale.CondensedRing.boundedConstructible_restrictScalarsIntegralSubfield_obj`), giving
  `ProEtale.CondensedRing.boundedConstructibleRestrictScalarsIntegralSubfield`, right adjoint to
  `T_X`
  (`ProEtale.CondensedRing.boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction`);
* **(Push)** for a morphism `g : Z ⟶ Y` of separated `k`-schemes of finite type: the comparison
  `Rg_*^{𝒪_E} ⋙ T_Y ⟶ T_Z ⋙ Rg_*^{𝒪_F}`
  (`ProEtale.CondensedRing.boundedConstructibleLowerStarExtendScalarsIntegralSubfield`), the mate
  of the commutation of restriction of scalars with `Rg_*`, is an isomorphism
  (`ProEtale.CondensedRing.isIso_boundedConstructibleLowerStarExtendScalarsIntegralSubfield`), as
  it is on the unbounded derived categories
  (`AlgebraicGeometry.ProEtale.isIso_derivedPushHom_finiteCoefficientIntegersPointMap`).

## Implementation details

Restriction of scalars along `a_X` is exact, hence preserves boundedness and commutes with the
cohomology sheaves, and it preserves constructible module objects, `𝒪_{F,X}` being finite free
over `𝒪_{E,X}`; this gives
`ProEtale.CondensedRing.boundedConstructible_restrictScalarsIntegralSubfield_obj`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

/-! ### Restriction of scalars preserves constructibility -/

section Constructible

variable (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F)

/-- Restriction of scalars along `𝒪_{E,X} ⟶ 𝒪_{F,X}` preserves finitely presented module objects,
`𝒪_{F,X}` being finite free over `𝒪_{E,X}`. -/
lemma isFinitelyPresented_comap_finiteCoefficientIntegersPointMap {X : Scheme.{u}}
    {N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X)}
    (hN : Mod.IsFinitelyPresented (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X) N) :
    Mod.IsFinitelyPresented (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)
      ((Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)).obj N) := by
  obtain ⟨b⟩ := (cartesianCoefficients_finiteFree.{u} ℓ h).1
  obtain ⟨e₀, _⟩ := (cartesianCoefficients_finiteFree.{u} ℓ h).2.1 b
  exact hN.comap_of_finiteFree _ (e₀ X).symm

/-- Restriction of scalars along `𝒪_{E,X} ⟶ 𝒪_{F,X}` preserves pro-étale locally finitely
presented module objects: it commutes with the pullbacks to the members of a pro-étale cover. -/
lemma isLocallyFinitelyPresented_comap_finiteCoefficientIntegersPointMap {X : Scheme.{u}}
    {N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X)}
    (hN : IsLocallyFinitelyPresented (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X)
      N) :
    IsLocallyFinitelyPresented (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)
      ((Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)).obj N) := by
  obtain ⟨𝒰, h𝒰⟩ := hN
  refine ⟨𝒰, fun i ↦
    (isFinitelyPresented_mapMod_iff (Profinite.padicIntegersRingObj ℓ E.val) _ _).2 ?_⟩
  have e := (comapUpperStarIso (finiteCoefficientIntegersPointMap ℓ h) (𝒰.f i)).app N
  dsimp only [Functor.comp_obj] at e
  have h₁ :=
    (isFinitelyPresented_mapMod_iff (Profinite.padicIntegersRingObj ℓ F.val) _ _).1 (h𝒰 i)
  have h₂ := isFinitelyPresented_comap_finiteCoefficientIntegersPointMap ℓ h h₁
  exact h₂.of_iso e

/-- Restriction of scalars along `𝒪_{E,X} ⟶ 𝒪_{F,X}` preserves constructible module objects: it
commutes with the pullbacks to the strata of a stratification. -/
lemma isConstructibleModuleObject_comap_finiteCoefficientIntegersPointMap {X : Scheme.{u}}
    {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X)}
    (hM : IsConstructibleModuleObject (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X)
      M) :
    IsConstructibleModuleObject (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)
      ((Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)).obj M) := by
  obtain ⟨S, hS⟩ := hM
  refine ⟨S, fun a ↦
    (isLocallyFinitelyPresented_mapMod_iff (Profinite.padicIntegersRingObj ℓ E.val) _ _).2 ?_⟩
  exact IsLocallyFinitelyPresented.of_iso
    ((comapUpperStarIso (finiteCoefficientIntegersPointMap ℓ h) (S.immersion a)).app M)
    (isLocallyFinitelyPresented_comap_finiteCoefficientIntegersPointMap ℓ h
      ((isLocallyFinitelyPresented_mapMod_iff (Profinite.padicIntegersRingObj ℓ F.val) _ _).1
        (hS a)))

end Constructible

/-! ### Restriction and extension of scalars on bounded constructible complexes -/

section BoundedConstructible

variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F)

/-- Restriction of scalars `D(Res)` along `𝒪_{E,X} ⟶ 𝒪_{F,X}` preserves bounded constructible
complexes. -/
lemma boundedConstructible_restrictScalarsIntegralSubfield_obj
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X)))
    (hK : boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X) K) :
    boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)
      ((Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)).mapDerivedCategory.obj
        K) :=
  ⟨Functor.bounded_mapDerivedCategory_obj _ hK.1, fun n ↦
    IsConstructibleModuleObject.of_iso
      (((Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
        ).mapDerivedCategoryHomologyFunctorIso n).app K)
      (isConstructibleModuleObject_comap_finiteCoefficientIntegersPointMap ℓ h (hK.2 n))⟩

/-- Derived extension of scalars along `𝒪_{E,X} ⟶ 𝒪_{F,X}` preserves bounded constructible
complexes, being exact. -/
lemma boundedConstructible_derivedExtendScalarsIntegralSubfield_obj
    (K : Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X)
      ((Mod.extendScalars (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
        ).leftDerivedFunctor.obj K.obj) :=
  ProEtale.boundedConstructible_leftDerivedExtendScalars_obj _ _ _ K.obj K.property

/-- The restriction of scalars `D(Res) : Dᵇc(X)⟦𝒪_F⟧ ⥤ Dᵇc(X)⟦𝒪_E⟧` along `𝒪_{E,X} ⟶ 𝒪_{F,X}` on
bounded constructible complexes. -/
noncomputable def boundedConstructibleRestrictScalarsIntegralSubfield :
    Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ F.val⟧ ⥤
      Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.val⟧ :=
  (boundedConstructible _).lift
    ((boundedConstructible _).ι ⋙
      (Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)).mapDerivedCategory)
    fun K ↦ boundedConstructible_restrictScalarsIntegralSubfield_obj X ℓ h K.obj K.property

/-- The restriction of scalars on bounded constructible complexes is compatible with the
inclusions. -/
noncomputable def boundedConstructibleRestrictScalarsIntegralSubfieldCompatibility :
    boundedConstructibleRestrictScalarsIntegralSubfield X ℓ h ⋙ (boundedConstructible _).ι ≅
      (boundedConstructible _).ι ⋙
        (Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)).mapDerivedCategory :=
  ObjectProperty.liftCompιIso _ _ _

/-- The restriction of scalars along `𝒪_{E,X} ⟶ 𝒪_{F,X}` on the derived categories reflects
isomorphisms. -/
instance reflectsIsomorphisms_mapDerivedCategory_comap_finiteCoefficientIntegersPointMap :
    (Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X) :
      Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
          (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X) ⥤
        Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
          (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) X)
      ).mapDerivedCategory.ReflectsIsomorphisms :=
  Functor.reflectsIsomorphisms_mapDerivedCategory_of_faithful _

/-- The restriction of scalars on bounded constructible complexes reflects isomorphisms, as the
restriction of scalars on the derived categories does. -/
instance reflectsIsomorphisms_boundedConstructibleRestrictScalarsIntegralSubfield :
    (boundedConstructibleRestrictScalarsIntegralSubfield X ℓ h).ReflectsIsomorphisms where
  reflects {K L} f hf := by
    have h₁ : IsIso ((Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
        ).mapDerivedCategory.map f.hom) :=
      (ObjectProperty.isIso_hom_iff _).2 hf
    rw [← ObjectProperty.isIso_hom_iff]
    exact isIso_of_reflects_iso f.hom
      (Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)).mapDerivedCategory

/-- The extension of scalars `T_X = 𝒪_{F,X} ⊗ᴸ_{𝒪_{E,X}} - : Dᵇc(X)⟦𝒪_E⟧ ⥤ Dᵇc(X)⟦𝒪_F⟧` on
bounded constructible complexes. -/
noncomputable def boundedConstructibleExtendScalarsIntegralSubfield :
    Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.val⟧ ⥤
      Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ F.val⟧ :=
  (boundedConstructible _).lift
    ((boundedConstructible _).ι ⋙
      (Mod.extendScalars (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
        ).leftDerivedFunctor)
    fun K ↦ boundedConstructible_derivedExtendScalarsIntegralSubfield_obj X ℓ h K

/-- The extension of scalars on bounded constructible complexes is compatible with the
inclusions. -/
noncomputable def boundedConstructibleExtendScalarsIntegralSubfieldCompatibility :
    boundedConstructibleExtendScalarsIntegralSubfield X ℓ h ⋙ (boundedConstructible _).ι ≅
      (boundedConstructible _).ι ⋙
        (Mod.extendScalars (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
          ).leftDerivedFunctor :=
  ObjectProperty.liftCompιIso _ _ _

/-- The adjunction `T_X ⊣ D(Res)` on bounded constructible complexes: the restriction of
`Mod.derivedExtendMapDerivedCategoryAdjunction` along the fully faithful inclusions. -/
noncomputable def boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction :
    boundedConstructibleExtendScalarsIntegralSubfield X ℓ h ⊣
      boundedConstructibleRestrictScalarsIntegralSubfield X ℓ h :=
  Adjunction.restrictFullyFaithful
    (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X))
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (boundedConstructibleExtendScalarsIntegralSubfieldCompatibility X ℓ h).symm
    (boundedConstructibleRestrictScalarsIntegralSubfieldCompatibility X ℓ h).symm

end BoundedConstructible

/-! ### (Push) on bounded constructible complexes -/

section LowerStar

variable (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F)
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {Z Y : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (g : Z ⟶ Y)

/-- Restriction of scalars along `𝒪_E ⟶ 𝒪_F` commutes with the derived pushforward on bounded
constructible complexes: `Rg_*^{𝒪_F} ⋙ D(Res_Y) ≅ D(Res_Z) ⋙ Rg_*^{𝒪_E}`, the restriction of
`ProEtale.CondensedRing.derivedComapLowerStarIso` along the fully faithful inclusions. -/
noncomputable def boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso :
    PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g ⋙
        boundedConstructibleRestrictScalarsIntegralSubfield Y.left ℓ h ≅
      boundedConstructibleRestrictScalarsIntegralSubfield Z.left ℓ h ⋙
        PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val g :=
  NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _
      ((derivedComapLowerStarIso (finiteCoefficientIntegersPointMap ℓ h) g.left).app K.obj))
    (fun f ↦ (ObjectProperty.fullyFaithfulι _).map_injective
      ((derivedComapLowerStarIso (finiteCoefficientIntegersPointMap ℓ h) g.left).hom.naturality
        f.hom))

omit [Fact (ringChar k).Prime] in
/-- The isomorphism `boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso` is, on the
underlying complexes, `ProEtale.CondensedRing.derivedComapLowerStarIso`. -/
lemma boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso_hom_app_hom
    (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ F.val⟧) :
    ((boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso ℓ h g).hom.app K).hom =
      (derivedComapLowerStarIso (finiteCoefficientIntegersPointMap ℓ h) g.left).hom.app K.obj :=
  rfl

/-- **(Push)** on bounded constructible complexes, for the inclusion `𝒪_E ⟶ 𝒪_F`: the canonical
comparison `Rg_*^{𝒪_E} ⋙ T_Y ⟶ T_Z ⋙ Rg_*^{𝒪_F}`, the mate of
`boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso` along the adjunctions
`T ⊣ D(Res)`. -/
noncomputable def boundedConstructibleLowerStarExtendScalarsIntegralSubfield :
    PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val g ⋙
        boundedConstructibleExtendScalarsIntegralSubfield Y.left ℓ h ⟶
      boundedConstructibleExtendScalarsIntegralSubfield Z.left ℓ h ⋙
        PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g :=
  Adjunction.pushHomOfComapIso
    (boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction Z.left ℓ h)
    (boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction Y.left ℓ h)
    (boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso ℓ h g)

omit [Fact (Nat.Prime (ringChar k))] in
/-- **(Push)** on bounded constructible complexes is, on the underlying complexes, the (Push)
comparison `ProEtale.CondensedRing.derivedPushHom` of the unbounded derived categories. -/
lemma boundedConstructibleLowerStarExtendScalarsIntegralSubfield_app_hom
    (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    ((boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h g).app K).hom =
      (derivedPushHom (finiteCoefficientIntegersPointMap ℓ h) g.left).app K.obj := by
  have H := Adjunction.pushHomOfComapIso_restrictFullyFaithful_app_hom
    (PA := boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) Z.left))
    (PB := boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) Z.left))
    (PA' := boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.val) Y.left))
    (PB' := boundedConstructible (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) Y.left))
    (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) Z.left))
    (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) Y.left))
    (derivedComapLowerStarIso (finiteCoefficientIntegersPointMap ℓ h) g.left)
    (fun K ↦ boundedConstructible_derivedExtendScalarsIntegralSubfield_obj Z.left ℓ h K)
    (fun K ↦ boundedConstructible_restrictScalarsIntegralSubfield_obj Z.left ℓ h K.obj K.property)
    (fun K ↦ boundedConstructible_derivedExtendScalarsIntegralSubfield_obj Y.left ℓ h K)
    (fun K ↦ boundedConstructible_restrictScalarsIntegralSubfield_obj Y.left ℓ h K.obj K.property)
    (fun K ↦ PadicIntegersRingObj.boundedConstructible_rightDerivedLowerStar_obj ℓ E.val g K)
    (fun K ↦ PadicIntegersRingObj.boundedConstructible_rightDerivedLowerStar_obj ℓ F.val g K)
    (boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso ℓ h g)
    (boundedConstructibleLowerStarRestrictScalarsIntegralSubfieldIso_hom_app_hom ℓ h g) K
  unfold boundedConstructibleLowerStarExtendScalarsIntegralSubfield
    boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction
    boundedConstructibleExtendScalarsIntegralSubfieldCompatibility
    boundedConstructibleRestrictScalarsIntegralSubfieldCompatibility
    boundedConstructibleExtendScalarsIntegralSubfield
    boundedConstructibleRestrictScalarsIntegralSubfield
    PadicIntegersRingObj.boundedConstructibleLowerStar derivedPushHom
  with_reducible_and_instances exact H

/-- **(Push)** on bounded constructible complexes is an isomorphism for `𝒪_E ⟶ 𝒪_F`. -/
instance isIso_boundedConstructibleLowerStarExtendScalarsIntegralSubfield :
    IsIso (boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h g) := by
  have (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
      IsIso ((boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h g).app K) := by
    rw [← ObjectProperty.isIso_hom_iff,
      boundedConstructibleLowerStarExtendScalarsIntegralSubfield_app_hom]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end LowerStar

end AlgebraicGeometry.ProEtale.CondensedRing
