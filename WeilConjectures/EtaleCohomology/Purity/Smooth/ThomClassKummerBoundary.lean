/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.KummerBoundaryProductOne
public import WeilConjectures.EtaleCohomology.Purity.Smooth.NestedSectionThomClass
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Orientation
public import WeilConjectures.EtaleCohomology.Purity.Smooth.RegularImmersionReduction
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ThomFundamentalClassTransport

/-!
# The fundamental class of a global complete intersection

For functions `f₁, …, f_c` on `U` cutting out `i : V(f) ⟶ U` with Thom frames, the purity map
`cl_i : Λ_{V(f)} ⟶ Ri^!(Λ_U(c)[2c])` (`AlgebraicGeometry.Etale.thomFundamentalClassMap`) is the
adjoint of the product of Kummer boundaries `∂κ(f₁) ∪ ⋯ ∪ ∂κ(f_c)`
(`AlgebraicGeometry.Etale.thomFundamentalClassMap_eq_supportedClassMap_kummerBoundaryProduct`):
the functions themselves form a frame. For a single function `t`, `cl_i` is the adjoint of the
Kummer boundary `∂κ(t)`
(`AlgebraicGeometry.Etale.thomFundamentalClassMap_zeroLocusSubschemeι_singleton`); in particular,
for the zero section of the affine line it is the orientation `pur_s`
(`AlgebraicGeometry.Etale.thomFundamentalClassMap_affineLine`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ]

/-- **The fundamental class of a global complete intersection.** If the closed subscheme
`i : V(f₁, …, f_c) ⟶ U` cut out by global functions has Thom frames and regular Zariski frames,
its purity map `cl_i` (`AlgebraicGeometry.Etale.thomFundamentalClassMap`) is the adjoint of
`∂κ(f₁) ∪ ⋯ ∪ ∂κ(f_c)` (`AlgebraicGeometry.Etale.kummerBoundaryProduct`). -/
theorem thomFundamentalClassMap_eq_supportedClassMap_kummerBoundaryProduct {U : Scheme.{u}}
    [HasInvertibleExponent Λ U] {c : ℕ} (f : Fin c → Γ(U, ⊤))
    (hT : HasThomFrames Λ c (U.zeroLocusSubschemeι (Set.range f)))
    (hR : HasRegularZariskiFrames c (U.zeroLocusSubschemeι (Set.range f))) {k : Type u}
    [Field k] (aU : U ⟶ Spec (.of k)) [LocallyOfFiniteType aU] :
    thomFundamentalClassMap Λ hT hR aU = supportedClassMap Λ _ (kummerBoundaryProduct Λ f) := by
  refine thomFundamentalClassMap_eq_of_forall_exists_frameRestriction_eq hT hR aU _
    fun γ hγ z ↦ ?_
  obtain rfl := (supportedClassMap_bijective Λ _ _).1 hγ
  have := (Scheme.Hom.EtaleFrame.ofFunctions f (𝟙 U)).isPullback.isIso_fst_of_isIso
    (inferInstanceAs (IsIso (𝟙 U)))
  exact ⟨_, inferInstanceAs (IsOpenImmersion (𝟙 U)),
    (Scheme.Hom.EtaleFrame.ofFunctions f (𝟙 U)).toZ.surjective z,
    frameRestriction_kummerBoundaryProduct Λ f (𝟙 U)⟩


/-- **The fundamental class of the zero locus of one function.** If the closed subscheme
`i : V(t) ⟶ U` cut out by a global function `t` has Thom frames and regular Zariski frames, its
purity map `cl_i` (`AlgebraicGeometry.Etale.thomFundamentalClassMap`), read with coefficients
`Λ_U(1)[2]`, is the adjoint of the Kummer boundary `∂κ(t)`. -/
theorem thomFundamentalClassMap_zeroLocusSubschemeι_singleton {U : Scheme.{u}}
    [HasInvertibleExponent Λ U] (t : Γ(U, ⊤))
    (hT : HasThomFrames Λ 1 (U.zeroLocusSubschemeι {t}))
    (hR : HasRegularZariskiFrames 1 (U.zeroLocusSubschemeι {t})) {k : Type u} [Field k]
    (aU : U ⟶ Spec (.of k)) [LocallyOfFiniteType aU] :
    thomFundamentalClassMap Λ hT hR aU ≫ (R(U.zeroLocusSubschemeι {t})^![Λ]).map
        (eqToHom (by norm_num) : (tateObject Λ U ((1 : ℕ) : ℤ))⟦2 * ((1 : ℕ) : ℤ)⟧ ⟶
          (tateObject Λ U 1)⟦(2 : ℤ)⟧) =
      supportedClassMap Λ _ (shiftSupportedClass Λ _ 2 (kummerBoundary Λ t)) := by
  let f : Fin 1 → Γ(U, ⊤) := fun _ ↦ t
  have hf : Scheme.Hom.appTop (𝟙 U) '' Set.range f = {t} := by simp [f]
  have hf' : Scheme.Hom.appTop (𝟙 U) '' {t} = Set.range f := by simp [f]
  -- `V(t)` and `V(f)` are the same closed subscheme
  have hg := isPullback_zeroLocusSubschemeι (𝟙 U) (Set.range f) {t} hf
  have hg' := isPullback_zeroLocusSubschemeι (𝟙 U) {t} (Set.range f) hf'
  have : IsIso (Scheme.Hom.zeroLocusSubschemeMap (𝟙 U) (Set.range f) {t} hf) :=
    hg.isIso_fst_of_isIso (inferInstanceAs (IsIso (𝟙 U)))
  have hgg' : Scheme.Hom.zeroLocusSubschemeMap (𝟙 U) {t} (Set.range f) hf' ≫
      Scheme.Hom.zeroLocusSubschemeMap (𝟙 U) (Set.range f) {t} hf = 𝟙 _ := by
    rw [← cancel_mono (U.zeroLocusSubschemeι (Set.range f)), Category.assoc, hg.w, hg'.w_assoc,
      Category.comp_id, Category.comp_id, Category.id_comp]
  have hT' := hT.of_isPullback (𝟙 U) _ _ hg'
  have hR' : HasRegularZariskiFrames 1 (U.zeroLocusSubschemeι (Set.range f)) := fun z ↦ by
    obtain ⟨F, hF, ⟨w, hw⟩, hA, hreg⟩ :=
      hR (Scheme.Hom.zeroLocusSubschemeMap (𝟙 U) {t} (Set.range f) hf' z)
    refine ⟨Scheme.Hom.EtaleFrame.ofIsPullback hg F, inferInstanceAs (IsOpenImmersion (F.e ≫ _)),
      ⟨w, ?_⟩, hA, hreg⟩
    change (F.toZ ≫ _) w = z
    rw [Scheme.Hom.comp_apply, hw]
    rw [← Scheme.Hom.comp_apply, hgg']
    rfl
  have h₁ := restrictSupportedClass_thomFundamentalClass_of_etale Λ (𝟙 U) hg hT' hR' hT hR aU aU
  have h₂ : thomFundamentalClass Λ hT' hR' aU = kummerBoundaryProduct Λ f :=
    (supportedClassMap_bijective Λ _ _).1
      (thomFundamentalClassMap_eq_supportedClassMap_kummerBoundaryProduct Λ f hT' hR' aU)
  have h₃ := restrictSupportedClass_kummerBoundaryProduct_one Λ (𝟙 U) f t (by simp [f]) _ hg
  rw [restrictSupportedClass_trans_eqToIso, ← h₂, h₁] at h₃
  rw [thomFundamentalClassMap, ← supportedClassMap_comp_map_rightDerivedUpperShriek, ← h₃,
    eqToHom_map, eqToHom_map]

/-- **The purity map of the zero section of the affine line is its orientation.** For the zero
section `s : V(t) ⟶ 𝔸¹_Y` with Thom frames and regular Zariski frames, the purity map
`cl_s` (`AlgebraicGeometry.Etale.thomFundamentalClassMap`), read with coefficients `Λ(1)[2]`, is
the orientation `pur_s` (`AlgebraicGeometry.Etale.affineLineOrientation`). -/
theorem thomFundamentalClassMap_affineLine (Y : Scheme.{u}) [HasInvertibleExponent Λ Y]
    [HasInvertibleExponent Λ 𝔸(ULift.{u} (Fin 1); Y)]
    (hT : HasThomFrames Λ 1 (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
      {AffineSpace.coord Y (ULift.up 0)}))
    (hR : HasRegularZariskiFrames 1 (𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
      {AffineSpace.coord Y (ULift.up 0)})) {k : Type u} [Field k]
    (aX : 𝔸(ULift.{u} (Fin 1); Y) ⟶ Spec (.of k)) [LocallyOfFiniteType aX] :
    thomFundamentalClassMap Λ hT hR aX ≫
      (R(𝔸(ULift.{u} (Fin 1); Y).zeroLocusSubschemeι
        {AffineSpace.coord Y (ULift.up 0)})^![Λ]).map
        (eqToHom (by norm_num) :
          (tateObject Λ 𝔸(ULift.{u} (Fin 1); Y) ((1 : ℕ) : ℤ))⟦2 * ((1 : ℕ) : ℤ)⟧ ⟶
            (tateObject Λ 𝔸(ULift.{u} (Fin 1); Y) 1)⟦(2 : ℤ)⟧) =
      affineLineOrientation Λ Y :=
  thomFundamentalClassMap_zeroLocusSubschemeι_singleton Λ _ hT hR aX
end AlgebraicGeometry.Etale
