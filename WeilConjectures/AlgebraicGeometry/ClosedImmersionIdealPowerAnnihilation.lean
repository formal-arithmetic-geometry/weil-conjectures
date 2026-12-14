/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.IdealModuleProductStalk
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import WeilConjectures.AlgebraicGeometry.IdealPowerProductZeroAffineCover
import WeilConjectures.AlgebraicGeometry.Modules.IdealTimesQuasiCoherentAffineSections
import WeilConjectures.Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Scheme

/-- An ideal-power-annihilated quasi-coherent module remains annihilated by the
inverse image ideal after closed pushforward and any module isomorphism.
(Stacks, Tag 088E) -/
theorem closedImmersion_idealPower_annihilation
    {X Z : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j]
    (L : Z.IdealSheafData) (t : ℕ) (F : Z.Modules) [F.IsQuasicoherent]
    (H : X.Modules) [H.IsQuasicoherent]
    (e : H ≅ (Modules.pushforward j).obj F)
    (hkill : IsZero (idealModuleProduct (idealSheafPower L.toModulesι t).2 F)) :
    IsZero (idealModuleProduct ((L ^ t).map j).toModulesι H) := by
  have hcover : ∀ x : Z, ∃ U ∈ (Set.univ : Set Z.affineOpens), x ∈ U.val := by
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (⊤ : Z.Opens) from trivial)
        (⊤ : Z.Opens).is_open'
    exact ⟨⟨U, hU⟩, Set.mem_univ _, hx⟩
  have hk := (idealPowerProduct_isZero_iff_affine_cover Z F L Set.univ hcover t).mp hkill
  let J := (L ^ t).map j
  have hann (U : X.affineOpens) :
      J.ideal U ≤ Module.annihilator Γ(X, U.val) Γ(H, U.val) := by
    intro a ha
    have ha' : (j.app U.val).hom a ∈ L.ideal ⟨j ⁻¹ᵁ U.val, U.property.preimage j⟩ ^ t := by
      simpa [J, IdealSheafData.ideal_map_of_isAffineHom, IdealSheafData.ideal_pow]
        using ha
    apply Module.mem_annihilator.mpr
    intro s
    apply (Modules.appLinearEquivOfIso e U.val).injective
    rw [map_smul, map_zero]
    exact Module.mem_annihilator.mp
      (hk ⟨j ⁻¹ᵁ U.val, U.property.preimage j⟩ (Set.mem_univ _) ha') _
  apply Modules.isZero_of_forall_affineOpens
  intro U
  let ι := idealModuleProductι J.toModulesι H
  have : Mono ι := by
    dsimp [ι, idealModuleProductι]
    infer_instance
  have hinj : Function.Injective (ι.app U.val) := by
    exact (ModuleCat.mono_iff_injective _).mp
      ((SheafOfModules.evaluation _ (op U.val)).map_mono _)
  have hz : J.ideal U • (⊤ : Submodule Γ(X, U.val) Γ(H, U.val)) ≤ ⊥ := by
    apply Submodule.smul_le.mpr
    intro a ha s _
    simpa using Module.mem_annihilator.mp (hann U ha) s
  have hzero (s : Γ(idealModuleProduct J.toModulesι H, U.val)) : ι.app U.val s = 0 := by
    have hm : ι.app U.val s ∈ J.ideal U • (⊤ : Submodule Γ(X, U.val) Γ(H, U.val)) := by
      exact (Set.ext_iff.mp ((Modules.ideal_times_quasiCoherent_affine_sections J H).2.2.2.1
        U).1 _).mp ⟨s, rfl⟩
    simpa using hz hm
  exact ⟨fun a b ↦ hinj (by rw [hzero a, hzero b])⟩

end AlgebraicGeometry.Scheme
