/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralSubfieldRestrictScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.SubfieldBiproductUnit

/-!
# The basis decomposition of `Res (𝒪_F ⊗ᴸ K)` on bounded constructible complexes

Let `E ≤ F` be finite subextensions of `ℚ̄_ℓ / ℚ_ℓ`, with rings of integers `𝒪_E ⊆ 𝒪_F`.

* The constant global sections `𝒪_F →+* Γ 𝒪̲_F` make the categories of `𝒪_{F,X}`-module objects
  `𝒪_F`-linear (`ProEtale.CondensedRing.padicIntegersModLinear`), hence also their derived
  categories and `Dᵇc(X)⟦𝒪_F⟧`, and the derived pushforward `Rg_*` on bounded constructible
  complexes is `𝒪_F`-linear
  (`ProEtale.CondensedRing.linear_boundedConstructibleLowerStar_padicIntegers`).
* For an `𝒪_E`-basis `b` of `𝒪_F`, the maps `K ⟶ Res (𝒪_{F,X} ⊗ᴸ K)`, `m ↦ bᵢ ⊗ m`, exhibit
  `Res (𝒪_{F,X} ⊗ᴸ K)` as the direct sum of `[F : E]` copies of `K`, for every bounded
  constructible `K`
  (`ProEtale.CondensedRing.exists_isIso_biproductDesc_unit_smul_integralSubfield`).
  This is the case of a finite free coefficient change
  (`ProEtale.CondensedRing.isIso_biproductDesc_derivedUnit_coefficientMap`), restricted to the
  full subcategories of bounded constructible complexes.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

/-! ### The `𝒪_F`-linear structure -/

section Linear

variable (ℓ : ℕ) [Fact ℓ.Prime] (F : FiniteIntermediateField ℓ)

/-- The `𝒪_F`-linear structure on `𝒪_{F,X}`-module objects: `b : 𝒪_F` acts by multiplication by
the constant global section `b` of `𝒪_{F,X}`. -/
@[instance_reducible]
noncomputable def padicIntegersModLinear (X : Scheme.{u}) :
    Linear (PadicAlgCl.integers ℓ F.val) (Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ F.val) X)) :=
  modLinear _ (Profinite.continuousMapConstRingHom.{u} (PadicAlgCl.integers ℓ F.val)) X

attribute [local instance] padicIntegersModLinear HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {Z Y : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] (g : Z ⟶ Y)

omit [Fact (ringChar k).Prime] in
/-- The derived pushforward `Rg_* : Dᵇc(Z)⟦𝒪_F⟧ ⥤ Dᵇc(Y)⟦𝒪_F⟧` on bounded constructible complexes
is `𝒪_F`-linear. -/
lemma linear_boundedConstructibleLowerStar_padicIntegers :
    (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g).Linear
      (PadicAlgCl.integers ℓ F.val) :=
  haveI := linear_rightDerivedLowerStar _
    (Profinite.continuousMapConstRingHom.{u} (PadicAlgCl.integers ℓ F.val)) g.left
  ObjectProperty.lift_linear _ _ _ _

omit [Fact (ringChar k).Prime] in
/-- The derived pushforward `Rg_*` on bounded constructible complexes commutes with the
multiplication by a scalar `b ∈ 𝒪_F`. -/
lemma boundedConstructibleLowerStar_map_smul_id_padicIntegers (b : PadicAlgCl.integers ℓ F.val)
    (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ F.val⟧) :
    (PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g).map (b • 𝟙 K) = b • 𝟙 _ :=
  haveI := linear_boundedConstructibleLowerStar_padicIntegers ℓ F g
  ((PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g).map_smul b (𝟙 K)).trans
    (congrArg (b • ·) ((PadicIntegersRingObj.boundedConstructibleLowerStar ℓ F.val g).map_id K))

end Linear

attribute [local instance] padicIntegersModLinear HasFiniteBiproducts.of_hasFiniteProducts

/-! ### The basis decomposition -/

variable (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F)

/-- On bounded constructible complexes, the maps `K ⟶ Res (𝒪_{F,X} ⊗ᴸ K)`, `m ↦ bᵢ ⊗ m`, are the
maps of the unbounded derived category: they exhibit `Res (𝒪_{F,X} ⊗ᴸ K)` as `Kᵈ` as soon as they
do on the underlying complexes. -/
theorem isIso_biproductDesc_boundedConstructibleExtendRestrictScalarsIntegralSubfield_unit_smul
    (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] {d : ℕ}
    (b : Fin d → PadicAlgCl.integers ℓ F.val)
    (K : Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (hK : IsIso (biproduct.desc fun i : Fin d ↦
      (Mod.derivedExtendMapDerivedCategoryAdjunction
          (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)).unit.app K.obj ≫
        (Mod.comap (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
          ).mapDerivedCategory.map
          (b i • 𝟙 ((Mod.extendScalars (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
            ).leftDerivedFunctor.obj K.obj)))) :
    IsIso (biproduct.desc fun i : Fin d ↦
      (boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction X ℓ h).unit.app K ≫
        (boundedConstructibleRestrictScalarsIntegralSubfield X ℓ h).map
          (b i • 𝟙 ((boundedConstructibleExtendScalarsIntegralSubfield X ℓ h).obj K))) := by
  have G := Adjunction.isIso_biproductDesc_restrictFullyFaithful_unit_smul_iff
    (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X))
    (fun K ↦ boundedConstructible_derivedExtendScalarsIntegralSubfield_obj X ℓ h K)
    (fun K ↦ boundedConstructible_restrictScalarsIntegralSubfield_obj X ℓ h K.obj K.property) b K
  unfold boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction
    boundedConstructibleExtendScalarsIntegralSubfieldCompatibility
    boundedConstructibleRestrictScalarsIntegralSubfieldCompatibility
    boundedConstructibleRestrictScalarsIntegralSubfield
    boundedConstructibleExtendScalarsIntegralSubfield
  with_reducible_and_instances exact G.2 hK

/-- For finite subextensions `E ≤ F`, there is a family `b : Fin d → 𝒪_F` (an `𝒪_E`-basis of
`𝒪_F`) such that for every scheme `X` and every bounded constructible `𝒪_{E,X}`-complex `K`, the
maps `K ⟶ Res (𝒪_{F,X} ⊗ᴸ K)` given by the unit followed by multiplication by `bᵢ` exhibit
`Res (𝒪_{F,X} ⊗ᴸ K)` as the direct sum of `d` copies of `K`. -/
theorem exists_isIso_biproductDesc_unit_smul_integralSubfield :
    ∃ (d : ℕ) (b : Fin d → PadicAlgCl.integers ℓ F.val), ∀ (X : Scheme.{u})
      [TopologicalSpace.NoetherianSpace X]
      (K : Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.val⟧),
      IsIso (biproduct.desc fun i : Fin d ↦
        (boundedConstructibleExtendRestrictScalarsIntegralSubfieldAdjunction X ℓ h).unit.app K ≫
          (boundedConstructibleRestrictScalarsIntegralSubfield X ℓ h).map
            (b i • 𝟙 ((boundedConstructibleExtendScalarsIntegralSubfield X ℓ h).obj K))) :=
  (exists_isIso_biproductDesc_finiteCoefficientIntegersPointMap_globalSmul.{u} ℓ h).elim
    fun d hd ↦ hd.elim fun b hb ↦ ⟨d, b, fun X _ K ↦
      isIso_biproductDesc_boundedConstructibleExtendRestrictScalarsIntegralSubfield_unit_smul ℓ h
        X b K (isIso_biproductDesc_derivedUnit_coefficientMap
          (finiteCoefficientIntegersPointMap ℓ h)
          (Profinite.continuousMapConstRingHom (PadicAlgCl.integers ℓ F.val)) b hb X K.obj)⟩

end AlgebraicGeometry.ProEtale.CondensedRing
