/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.Fintype.Order

/-!
# Descent of compatible affine ideals to a stalk

## References

* Stacks Project, Tags 01HR, 01I6, 01LA and 0BVH
-/

@[expose] public section

universe u v
open CategoryTheory
namespace AlgebraicGeometry.Scheme

/-- Stalkwise membership on a principal open can be cleared by one power. -/
private theorem exists_pow_mul_mem_of_germ_mem
    {Y : Scheme.{u}} (U : Y.affineOpens) (I : Ideal Γ(Y, U.val))
    (a f : Γ(Y, U.val))
    (h : ∀ (y : Y) (hy : y ∈ Y.basicOpen f),
      Y.presheaf.germ U.val y (Y.basicOpen_le f hy) a ∈
        I.map (Y.presheaf.germ U.val y (Y.basicOpen_le f hy)).hom) :
    ∃ n : ℕ, f ^ n * a ∈ I := by
  let := U.property.isLocalization_basicOpen f
  have hm : algebraMap Γ(Y, U.val) Γ(Y, Y.basicOpen f) a ∈
      I.map (algebraMap Γ(Y, U.val) Γ(Y, Y.basicOpen f)) := by
    apply (Y.affineBasicOpen f).property.mem_ideal_iff.mpr
    intro y hy
    change Y.presheaf.germ (Y.basicOpen f) y hy
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op a) ∈
        (I.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom).map
          (Y.presheaf.germ (Y.basicOpen f) y hy).hom
    simpa only [Ideal.map_map, ← CommRingCat.hom_comp,
      TopCat.Presheaf.germ_res, TopCat.Presheaf.germ_res_apply] using h y hy
  obtain ⟨m, hm, ha⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers f)
      Γ(Y, Y.basicOpen f) I a).mp hm
  obtain ⟨n, rfl⟩ := hm
  exact ⟨n, ha⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Compatible ideals on finitely many principal opens have the expected stalks.
The principal opens need not cover the ambient affine open. -/
private theorem finiteBasicIdeal_map_germ
    {Y : Scheme.{u}} (U : Y.affineOpens) (s : Finset Γ(Y, U.val))
    (K : ∀ f : s, Ideal Γ(Y, Y.basicOpen f.val))
    (hcompat : ∀ (f g : s) (y : Y) (hf : y ∈ Y.basicOpen f.val)
      (hg : y ∈ Y.basicOpen g.val),
      (K f).map (Y.presheaf.germ (Y.basicOpen f.val) y hf).hom =
        (K g).map (Y.presheaf.germ (Y.basicOpen g.val) y hg).hom)
    (f : s) (y : Y) (hy : y ∈ Y.basicOpen f.val) :
    (⨅ g : s, (K g).comap
      (Y.presheaf.map (homOfLE (Y.basicOpen_le g.val)).op).hom).map
        (Y.presheaf.germ U.val y (Y.basicOpen_le f.val hy)).hom =
      (K f).map (Y.presheaf.germ (Y.basicOpen f.val) y hy).hom := by
  classical
  let r (g : s) := (Y.presheaf.map (homOfLE (Y.basicOpen_le g.val)).op).hom
  let L : Ideal Γ(Y, U.val) := ⨅ g : s, (K g).comap (r g)
  change L.map _ = _
  apply le_antisymm
  · calc
      L.map (Y.presheaf.germ U.val y (Y.basicOpen_le f.val hy)).hom ≤
          ((K f).comap (r f)).map
            (Y.presheaf.germ U.val y (Y.basicOpen_le f.val hy)).hom :=
        Ideal.map_mono (iInf_le _ f)
      _ = (((K f).comap (r f)).map (r f)).map
          (Y.presheaf.germ (Y.basicOpen f.val) y hy).hom := by
        rw [Ideal.map_map, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_res]
      _ ≤ (K f).map (Y.presheaf.germ (Y.basicOpen f.val) y hy).hom :=
        Ideal.map_mono Ideal.map_comap_le
  · let := U.property.isLocalization_basicOpen f.val
    have hK : K f = ((K f).comap (r f)).map (r f) :=
      (IsLocalization.map_under (Submonoid.powers f.val) Γ(Y, Y.basicOpen f.val) (K f)).symm
    rw [hK, Ideal.map_map, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_res]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro a ha
    -- Clear the denominator on each chart, then choose a common exponent.
    have hex (g : s) : ∃ n : ℕ, (r g f.val) ^ n * r g a ∈ K g := by
      apply exists_pow_mul_mem_of_germ_mem (Y.affineBasicOpen g.val) (K g)
      intro z hz
      change z ∈ Y.basicOpen
        (Y.presheaf.map (homOfLE (Y.basicOpen_le g.val)).op f.val) at hz
      rw [Scheme.basicOpen_res] at hz
      have hz' : z ∈ Y.basicOpen g.val ⊓ Y.basicOpen f.val := hz
      have hm := Ideal.mem_map_of_mem
        (Y.presheaf.germ (Y.basicOpen f.val) z hz'.2).hom ha
      rw [hcompat f g z hz'.2 hz'.1] at hm
      change Y.presheaf.germ (Y.basicOpen g.val) z _
        (Y.presheaf.map (homOfLE (Y.basicOpen_le g.val)).op a) ∈ _
      change Y.presheaf.germ (Y.basicOpen f.val) z hz'.2
        (Y.presheaf.map (homOfLE (Y.basicOpen_le f.val)).op a) ∈ _ at hm
      simpa only [TopCat.Presheaf.germ_res_apply] using! hm
    choose n hn using hex
    obtain ⟨N, hN⟩ := Finite.exists_le n
    have hmem : f.val ^ N * a ∈ L := by
      apply Ideal.mem_iInf.mpr
      intro g
      change r g (f.val ^ N * a) ∈ K g
      rw [map_mul, map_pow]
      have hm := (K g).mul_mem_left ((r g f.val) ^ (N - n g)) (hn g)
      simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hN g)] using hm
    have hm := Ideal.mem_map_of_mem
      (Y.presheaf.germ U.val y (Y.basicOpen_le f.val hy)).hom hmem
    rw [map_mul, map_pow] at hm
    exact (Ideal.unit_mul_mem_iff_mem _
      (((Y.mem_basicOpen f.val y (Y.basicOpen_le f.val hy)).mp hy).pow N)).mp hm

/-- Compatible ideals on an affine cover have the expected stalks when their
sections on the larger affine open are defined by an intersection of inverse images (Stacks, Tags
01HR, 01I6, 01LA). -/
theorem affineCoverIdeal_map_germ
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] (U : Y.affineOpens)
    {ι : Type v} (V : ι → Y.affineOpens) (hV : ∀ i, (V i).val ≤ U.val)
    (J : ∀ i, Ideal Γ(Y, (V i).val))
    (hcover : ∀ y : Y, y ∈ U.val → ∃ i, y ∈ (V i).val)
    (hcompat : ∀ i j (y : Y) (hi : y ∈ (V i).val) (hj : y ∈ (V j).val),
      (J i).map (Y.presheaf.germ (V i).val y hi).hom =
        (J j).map (Y.presheaf.germ (V j).val y hj).hom)
    (i : ι) (y : Y) (hy : y ∈ (V i).val) :
    (⨅ j, (J j).comap (Y.presheaf.map (homOfLE (hV j)).op).hom).map
        (Y.presheaf.germ U.val y (hV i hy)).hom =
      (J i).map (Y.presheaf.germ (V i).val y hy).hom := by
  classical
  -- Refine the original cover to a finite principal cover of U.
  let T : Set Γ(Y, U.val) := {f | ∃ j, Y.basicOpen f ≤ (V j).val}
  have hT : Ideal.span T = ⊤ := by
    apply U.property.self_le_iSup_basicOpen_iff.mp
    intro z hz
    obtain ⟨j, hj⟩ := hcover z hz
    obtain ⟨f, hf, hzf⟩ := U.property.exists_basicOpen_le ⟨z, hj⟩ hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, j, hf⟩, hzf⟩
  obtain ⟨s, hs, hspan⟩ := Ideal.span_eq_top_iff_finite T |>.mp hT
  have hscover : U.val ≤ ⨆ f : s, Y.basicOpen f.val :=
    U.property.self_le_iSup_basicOpen_iff.mpr hspan
  have hchoice (f : s) : ∃ j, Y.basicOpen f.val ≤ (V j).val := hs f.property
  choose k hk using hchoice
  let K (f : s) : Ideal Γ(Y, Y.basicOpen f.val) :=
    (J (k f)).map (Y.presheaf.map (homOfLE (hk f)).op).hom
  have hKgerm (f : s) (z : Y) (hz : z ∈ Y.basicOpen f.val) :
      (K f).map (Y.presheaf.germ (Y.basicOpen f.val) z hz).hom =
        (J (k f)).map (Y.presheaf.germ (V (k f)).val z (hk f hz)).hom := by
    dsimp only [K]
    rw [Ideal.map_map, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_res]
  have hKcompat (f g : s) (z : Y) (hf : z ∈ Y.basicOpen f.val)
      (hg : z ∈ Y.basicOpen g.val) :
      (K f).map (Y.presheaf.germ (Y.basicOpen f.val) z hf).hom =
        (K g).map (Y.presheaf.germ (Y.basicOpen g.val) z hg).hom := by
    rw [hKgerm f z hf, hKgerm g z hg]
    exact hcompat (k f) (k g) z (hk f hf) (hk g hg)
  let L : Ideal Γ(Y, U.val) := ⨅ f : s, (K f).comap
    (Y.presheaf.map (homOfLE (Y.basicOpen_le f.val)).op).hom
  -- The stalk criterion identifies the finite and original intersection ideals.
  have hL : L = ⨅ j, (J j).comap (Y.presheaf.map (homOfLE (hV j)).op).hom := by
    apply le_antisymm
    · refine le_iInf fun j ↦ ?_
      intro a ha
      apply (V j).property.mem_ideal_iff.mpr
      intro z hz
      obtain ⟨f, hf⟩ := TopologicalSpace.Opens.mem_iSup.mp (hscover (hV j hz))
      have haf : Y.presheaf.map (homOfLE (Y.basicOpen_le f.val)).op a ∈ K f :=
        Ideal.mem_iInf.mp ha f
      have hm := Ideal.mem_map_of_mem
        (Y.presheaf.germ (Y.basicOpen f.val) z hf).hom haf
      rw [hKgerm f z hf, hcompat (k f) j z (hk f hf) hz] at hm
      simpa only [TopCat.Presheaf.germ_res_apply] using! hm
    · intro a ha
      apply Ideal.mem_iInf.mpr
      intro f
      have haj : Y.presheaf.map (homOfLE (hV (k f))).op a ∈ J (k f) :=
        Ideal.mem_iInf.mp ha (k f)
      have hm := Ideal.mem_map_of_mem
        (Y.presheaf.map (homOfLE (hk f)).op).hom haj
      change Y.presheaf.map (homOfLE (Y.basicOpen_le f.val)).op a ∈ K f
      change Y.presheaf.map (homOfLE (hk f)).op
        (Y.presheaf.map (homOfLE (hV (k f))).op a) ∈ K f at hm
      have he : (homOfLE (hV (k f))).op ≫ (homOfLE (hk f)).op =
          (homOfLE (Y.basicOpen_le f.val)).op := Subsingleton.elim _ _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, he] at hm
      exact hm
  obtain ⟨f, hf⟩ := TopologicalSpace.Opens.mem_iSup.mp (hscover (hV i hy))
  rw [← hL]
  calc
    L.map (Y.presheaf.germ U.val y (hV i hy)).hom =
        (K f).map (Y.presheaf.germ (Y.basicOpen f.val) y hf).hom :=
      finiteBasicIdeal_map_germ U s K hKcompat f y hf
    _ = (J (k f)).map (Y.presheaf.germ (V (k f)).val y (hk f hf)).hom :=
      hKgerm f y hf
    _ = (J i).map (Y.presheaf.germ (V i).val y hy).hom :=
      hcompat (k f) i y (hk f hf) hy

end AlgebraicGeometry.Scheme
