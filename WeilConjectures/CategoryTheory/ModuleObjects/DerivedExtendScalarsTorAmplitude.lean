/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.TorAmplitude
public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsIhom

/-!
# Derived extension of scalars preserves Tor amplitude

Let `φ : R ⟶ S` be a morphism of commutative algebra objects of a closed symmetric monoidal
Grothendieck abelian category `C` with functorial flat resolutions. If `K ∈ D(Mod_R(C))` has Tor
amplitude in `[a, b]`, so has `S ⊗ᴸ_R K ∈ D(Mod_S(C))`
(`CategoryTheory.Mod.torAmplitudeIn_leftDerivedFunctor_extendScalars_obj`).

## Implementation details

For an `S`-module `N`, the projection formula identifies the restriction of scalars of
`(S ⊗ᴸ_R K) ⊗ᴸ N` with `K ⊗ᴸ N`, `N` regarded as an `R`-module, and restriction of scalars is
exact and reflects zero objects.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v + 1} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v + 1} C]
  [Abelian.HasFunctorialFlatResolution C]
  {R S : C} [MonObj R] [MonObj S] [IsCommMonObj R] [IsCommMonObj S] (φ : R ⟶ S) [IsMonHom φ]

/-- **Derived extension of scalars preserves Tor amplitude**: if `K ∈ D(Mod_R(C))` has Tor
amplitude in `[a, b]`, so has `S ⊗ᴸ_R K`. -/
theorem torAmplitudeIn_leftDerivedFunctor_extendScalars_obj {a b : ℤ}
    {K : DerivedCategory (Mod C R)} (hK : DerivedCategory.torAmplitudeIn (Mod C R) a b K) :
    DerivedCategory.torAmplitudeIn (Mod C S) a b ((extendScalars φ).leftDerivedFunctor.obj K) :=
  fun N ↦ by
    let := DerivedCategory.braidedCategory' (Mod C R)
    let := DerivedCategory.braidedCategory' (Mod C S)
    let := extendScalarsMonoidal φ
    let := (extendScalars φ).leftDerivedFunctorMonoidal
    let G := (comap φ : Mod C S ⥤ Mod C R).mapDerivedCategory
    have := isIso_derivedExtendMapDerivedCategoryAdjunction_leftProjectionMorphism φ K
      ((DerivedCategory.singleFunctor (Mod C S) 0).obj N)
    -- the restriction of scalars of `(S ⊗ᴸ_R K) ⊗ᴸ N` is `K ⊗ᴸ N`
    have h : DerivedCategory.homologyConcentratedIn a b
        (G.obj ((extendScalars φ).leftDerivedFunctor.obj K ⊗
          (DerivedCategory.singleFunctor (Mod C S) 0).obj N)) :=
      (DerivedCategory.homologyConcentratedIn a b).prop_of_iso
        (whiskerLeftIso K (((comap φ).mapDerivedCategorySingleFunctor 0).app N).symm ≪≫
          asIso ((derivedExtendMapDerivedCategoryAdjunction φ).leftProjectionMorphism K _))
        (hK ((comap φ).obj N))
    -- restriction of scalars is exact and faithful, so it reflects homology concentration
    have key (q : ℤ) (hq : IsZero ((DerivedCategory.homologyFunctor _ q).obj
        (G.obj ((extendScalars φ).leftDerivedFunctor.obj K ⊗
          (DerivedCategory.singleFunctor (Mod C S) 0).obj N)))) :
        IsZero ((DerivedCategory.homologyFunctor _ q).obj
          ((extendScalars φ).leftDerivedFunctor.obj K ⊗
            (DerivedCategory.singleFunctor (Mod C S) 0).obj N)) := by
      have hz : IsZero ((comap φ).obj ((DerivedCategory.homologyFunctor _ q).obj
          ((extendScalars φ).leftDerivedFunctor.obj K ⊗
            (DerivedCategory.singleFunctor (Mod C S) 0).obj N))) :=
        IsZero.of_iso hq (((comap φ).mapDerivedCategoryHomologyFunctorIso q).app _)
      rw [IsZero.iff_id_eq_zero] at hz ⊢
      exact (comap φ).map_injective (by simpa using hz)
    obtain ⟨h₁, h₂⟩ := h
    exact ⟨(DerivedCategory.isGE_iff _ a).2 fun q hq ↦
        key q ((DerivedCategory.isGE_iff _ a).1 h₁ q hq),
      (DerivedCategory.isLE_iff _ b).2 fun q hq ↦ key q ((DerivedCategory.isLE_iff _ b).1 h₂ q hq)⟩

/-- Derived extension of scalars preserves finite Tor amplitude. -/
theorem finiteTorAmplitude_leftDerivedFunctor_extendScalars_obj {K : DerivedCategory (Mod C R)}
    (hK : DerivedCategory.finiteTorAmplitude (Mod C R) K) :
    DerivedCategory.finiteTorAmplitude (Mod C S) ((extendScalars φ).leftDerivedFunctor.obj K) :=
  let ⟨a, b, h⟩ := hK
  ⟨a, b, torAmplitudeIn_leftDerivedFunctor_extendScalars_obj φ h⟩

end CategoryTheory.Mod
