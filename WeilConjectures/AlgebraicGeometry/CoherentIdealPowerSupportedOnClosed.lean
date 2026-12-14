/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.Coherent
public import WeilConjectures.AlgebraicGeometry.IdealModuleProductStalk
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.Noetherian
import all WeilConjectures.AlgebraicGeometry.CoherentSupportVanishingIdealNilpotence

/-! # Concentrating an ideal-power product on a closed subset

Stacks Project, Tags 01YD and 01Y9.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- An ideal-power product can be made to vanish away from a prescribed closed subset.
(Stacks, Tags 01YD and 01Y9). -/
theorem coherent_ideal_power_supported_on_closed
    (X : Scheme.{u}) [IsNoetherian X]
    (F : X.Modules) (hF : RingedSpace.IsCoherent X.toRingedSpace F)
    (K : X.IdealSheafData) (C : TopologicalSpace.Closeds X)
    (hSupp : {x : X | ¬ Subsingleton (F.presheaf.stalk x)} ⊆
      (K.support : Set X) ∪ (C : Set X)) :
    ∃ n : ℕ, (idealSheafPower K.toModulesι n).1.IsQuasicoherent ∧
      {x : X | ¬ Subsingleton
        ((idealModuleProduct (idealSheafPower K.toModulesι n).2 F).presheaf.stalk x)} ⊆
        (C : Set X) := by
  open CategoryTheory CategoryTheory.Limits Opposite in
    classical
    have : F.IsQuasicoherent :=
      ((isCoherent_iff_isQuasicoherent_and_isFiniteType X F).mp hF).1
    have : F.IsFiniteType :=
      ((isCoherent_iff_isQuasicoherent_and_isFiniteType X F).mp hF).2
    have : K.toModules.IsQuasicoherent := ideal_qc K K.toModules (Iso.refl _)
    let V : X.Opens := ⟨(C : Set X)ᶜ, C.isClosed.isOpen_compl⟩
    obtain ⟨S, hfin, hcover⟩ :=
      isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
        ⟨TopologicalSpace.NoetherianSpace.isCompact (V : Set X), V.isOpen⟩
    have hUV (U : X.affineOpens) (hU : U ∈ S) : (U.val : Set X) ⊆ V := by
      rw [hcover]
      exact Set.subset_iUnion_of_subset U (Set.subset_iUnion_of_subset hU Set.Subset.rfl)
    have hS (x : X) (hx : x ∈ V) : ∃ U ∈ S, x ∈ U.val := by
      change x ∈ (V : Set X) at hx
      rw [hcover] at hx
      obtain ⟨U, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hU, hx⟩ := Set.mem_iUnion.mp hx
      exact ⟨U, hU, hx⟩
    have hsupp := (finite_type_module_support_closed X F).2.2.1
    have hloc (U : X.affineOpens) (hU : U ∈ S) :
        K.ideal U ≤ (Module.annihilator Γ(X, U.val) Γ(F, U.val)).radical := by
      apply (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff _ _).mp
      intro p hp
      have hx : U.property.fromSpec p ∈
          {x : X | ¬ Subsingleton (F.presheaf.stalk x)} ∩ (U.val : Set X) := by
        rw [hsupp U]
        exact ⟨p, hp, rfl⟩
      have hxK : U.property.fromSpec p ∈ (K.support : Set X) :=
        (hSupp hx.1).resolve_right (hUV U hU hx.2)
      have hy : U.property.fromSpec p ∈
          U.property.fromSpec '' PrimeSpectrum.zeroLocus (K.ideal U : Set Γ(X, U.val)) := by
        rw [U.property.fromSpec_image_zeroLocus, ← K.coe_support_inter U]
        exact ⟨hxK, hx.2⟩
      obtain ⟨q, hq, heq⟩ := hy
      have he : q = p := U.property.fromSpec.isOpenEmbedding.injective heq
      exact he ▸ hq
    have hex : ∀ U : S, ∃ n : ℕ,
        K.ideal U.val ^ n ≤ Module.annihilator Γ(X, U.val.val) Γ(F, U.val.val) := by
      intro U
      have : IsNoetherianRing Γ(X, U.val.val) :=
        IsLocallyNoetherian.component_noetherian U.val
      exact Ideal.exists_pow_le_of_le_radical_of_fg (hloc U.val U.property)
        (Ideal.fg_of_isNoetherianRing _)
    choose n hn using hex
    let T := hfin.toFinset
    let t := T.sup fun U ↦ if hU : U ∈ S then n ⟨U, hU⟩ else 0
    have hkill (U : X.affineOpens) (hU : U ∈ S) :
        K.ideal U ^ t ≤ Module.annihilator Γ(X, U.val) Γ(F, U.val) := by
      have hnt : n ⟨U, hU⟩ ≤ t := by
        have hm : U ∈ T := hfin.mem_toFinset.mpr hU
        simpa only [dite_eq_left hU] using Finset.le_sup
          (f := fun U ↦ if hU : U ∈ S then n ⟨U, hU⟩ else 0) hm
      exact (Ideal.pow_le_pow_right hnt).trans (hn ⟨U, hU⟩)
    have hpow := (powers_affine_sections K.toModulesι t).1
    have : (idealSheafPower K.toModulesι t).1.IsQuasicoherent := hpow
    let J := (idealSheafPower K.toModulesι t).1
    let i : J ⟶ SheafOfModules.unit X.ringCatSheaf := (idealSheafPower K.toModulesι t).2
    let H := idealModuleProduct i F
    have : (MonoidalCategory.tensorObj J F).IsQuasicoherent :=
      (quasiCoherent_tensor_product_affine_sections J F).1
    have hH : H.IsQuasicoherent := by
      let : MonoidalCategory X.Modules := SheafOfModules.monoidalCategory X.sheaf
      let f := MonoidalCategory.whiskerRight i F ≫ (MonoidalCategory.leftUnitor F).hom
      exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
        (Abelian.imageIsoImage f)
        (quasiCoherent_cokernel_image f).2.2.2.2.2.2.2.1
    have : H.IsQuasicoherent := hH
    have hsec (U : X.affineOpens) (hU : U ∈ S) : Subsingleton Γ(H, U.val) := by
      have hr := multiplication_range i F U
        ((quasiCoherent_tensor_product_affine_sections J F).2 U.val U.property).2
      have hi : (LinearMap.range (i.val.app (op U.val)).hom : Ideal Γ(X, U.val)) =
          K.ideal U ^ t := by
        rw [(powers_affine_sections K.toModulesι t).2 U]
        exact congrArg (fun I : Ideal Γ(X, U.val) ↦ I ^ t)
          (SetLike.coe_injective (K.range_toModulesι_app U))
      rw [hi] at hr
      have hbot : K.ideal U ^ t • (⊤ : Submodule Γ(X, U.val) Γ(F, U.val)) ≤ ⊥ := by
        apply Submodule.smul_le.mpr
        intro a ha m _
        exact Module.mem_annihilator.mp (hkill U hU ha) m
      have hz (s : Γ(H, U.val)) : (idealModuleProductι i F).app U.val s = 0 := by
        apply hbot
        exact (Set.ext_iff.mp hr _).mp ⟨s, rfl⟩
      have : Mono (idealModuleProductι i F) := by
        dsimp [idealModuleProductι]
        infer_instance
      have hinj := (ModuleCat.mono_iff_injective _).mp
        ((SheafOfModules.evaluation _ (op U.val)).map_mono (idealModuleProductι i F))
      exact ⟨fun a b ↦ hinj ((hz a).trans (hz b).symm)⟩
    refine ⟨t, hpow, ?_⟩
    intro x hx
    by_contra hxC
    obtain ⟨U, hU, hxU⟩ := hS x hxC
    have : Subsingleton Γ(H, U.val.ι ''ᵁ ⊤) := by
      simpa only [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
        using hsec U hU
    have hz : IsZero (H.restrict U.val.ι) := affine_source_zero_of_sections H U.val.ι
    let y : U.val.toScheme := ⟨x, hxU⟩
    have hs : Subsingleton ((H.restrict U.val.ι).presheaf.stalk y) :=
      ModuleCat.isZero_iff_subsingleton.mp
        ((RingedSpace.moduleStalkFunctor U.val.toScheme.toRingedSpace y).map_isZero hz)
    have e := ((restrictStalkNatIso U.val.ι y).app H).addCommGroupIsoToAddEquiv.toEquiv
    exact hx (e.subsingleton_congr.mp hs)

end AlgebraicGeometry.Scheme.Modules
