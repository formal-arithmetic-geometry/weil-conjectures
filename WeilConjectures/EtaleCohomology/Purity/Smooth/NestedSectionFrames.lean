/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionThomFrames
public import WeilConjectures.EtaleCohomology.Purity.Smooth.RegularImmersionBaseChange

/-!
# Nested purity for sections: adapted coordinates

Let `g : Q ⟶ B` be smooth of relative dimension `e` with a closed section `t`, `f : P ⟶ Q`, let
`j : P_t ⟶ P`, `f_t : P_t ⟶ B` be the base change of `f` along `t`, and let `x'` be a closed
section of `f_t`, smooth of relative dimension `d`. Every point of `B` maps into an affine open
`U ⊆ P` carrying functions `k'₁, …, k'_e`, pulled back from coordinates of `t` along `f`, cutting
out `P_t ∩ U`, and functions `h'₁, …, h'_d` whose restrictions to `P_t ∩ U` cut out the section
`x'`.

## Main statements

- `AlgebraicGeometry.Etale.exists_nestedCoordinates`: the adapted coordinates.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Etale

open Scheme

variable {B Q P Pt : Scheme.{u}} (d e : ℕ) (t : B ⟶ Q) [IsClosedImmersion t] (f : P ⟶ Q)
  (j : Pt ⟶ P) [IsClosedImmersion j] (x' : B ⟶ Pt) [IsClosedImmersion x']

/-- **Adapted coordinates for nested sections.** Every point `z` of `B` lies in the zero locus of
functions `h₀` on `V(k') = P_t ∩ U` cutting out the section `x'`, where `U ⊆ P` is an affine open,
`k'` are pulled back from a frame `F_t` of `t` along `U ⟶ F_t` over `f`, and `h₀` are the
restrictions of functions `h'` on `U`. -/
theorem exists_nestedCoordinates (g : Q ⟶ B) [SmoothOfRelativeDimension e g]
    (ht : t ≫ g = 𝟙 B) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [SmoothOfRelativeDimension d ft]
    (hx' : x' ≫ ft = 𝟙 B) (z : B) :
    ∃ (U : Scheme.{u}) (eU : U ⟶ P) (_ : IsOpenImmersion eU) (k' : Fin e → Γ(U, ⊤))
      (h' : Fin d → Γ(U, ⊤)) (h₀ : Fin d → Γ(U.zeroLocusSubscheme (Set.range k'), ⊤))
      (_ : ∀ a, (U.zeroLocusSubschemeι (Set.range k')).appTop (h' a) = h₀ a)
      (eP : U.zeroLocusSubscheme (Set.range k') ⟶ Pt) (_ : IsOpenImmersion eP)
      (_ : IsPullback eP (U.zeroLocusSubschemeι (Set.range k')) j eU)
      (eB : (U.zeroLocusSubscheme (Set.range k')).zeroLocusSubscheme (Set.range h₀) ⟶ B)
      (_ : IsPullback eB ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
        (Set.range h₀)) x' eP)
      (Ft : t.EtaleFrame e) (b : U ⟶ Ft.U) (_ : eU ≫ f = b ≫ Ft.e)
      (_ : ∀ a, b.appTop (Ft.f a) = k' a), z ∈ Set.range eB := by
  obtain ⟨Ft, hFto, ⟨wt, hwt⟩, -, -⟩ := hasRegularZariskiFrames_of_section e g t ht z
  obtain ⟨F', hF'o, ⟨w', hw'⟩, -, -⟩ := hasRegularZariskiFrames_of_section d ft x' hx' z
  have htz : t z ∈ Set.range Ft.e := ⟨Ft.U.zeroLocusSubschemeι _ wt, by
    rw [← Scheme.Hom.comp_apply, ← Ft.isPullback.w, Scheme.Hom.comp_apply, hwt]⟩
  have hx'z : x' z ∈ Set.range F'.e := ⟨F'.U.zeroLocusSubschemeι _ w', by
    rw [← Scheme.Hom.comp_apply, ← F'.isPullback.w, Scheme.Hom.comp_apply, hw']⟩
  -- an open `W` of `P` meeting `P_t` in the frame `F'`
  obtain ⟨W, hWo, hW⟩ := (j.isClosedEmbedding.isInducing.isOpen_iff).1
    (IsOpenImmersion.isOpen_range F'.e)
  have hopen : IsOpen (W ∩ f.base ⁻¹' Set.range Ft.e.base) :=
    hWo.inter ((IsOpenImmersion.isOpen_range Ft.e).preimage f.base.hom.continuous)
  have hmem : j (x' z) ∈ W ∩ f.base ⁻¹' Set.range Ft.e.base := by
    refine ⟨?_, ?_⟩
    · rw [← Set.mem_preimage, hW]
      exact hx'z
    · have hft : ft (x' z) = z := by
        rw [← Scheme.Hom.comp_apply, hx']
        rfl
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply, hft]
      exact htz
  obtain ⟨Uo, hUo, hzU, hUsub⟩ : ∃ Uo : P.Opens, IsAffineOpen Uo ∧ j (x' z) ∈ Uo ∧
      (Uo : Set P) ⊆ W ∩ f.base ⁻¹' Set.range Ft.e.base := by
    obtain ⟨_, ⟨Uo, hUo, rfl⟩, hzU, hUsub⟩ :=
      P.isBasis_affineOpens.exists_subset_of_mem_open hmem hopen
    exact ⟨Uo, hUo, hzU, hUsub⟩
  have : IsAffine Uo.toScheme := hUo
  -- the coordinates of `t`, pulled back to `U`
  have hrb : Set.range (Uo.ι ≫ f).base ⊆ Set.range Ft.e.base := by
    rintro _ ⟨y, rfl⟩
    exact (hUsub y.property).2
  have := hFto
  set b := IsOpenImmersion.lift Ft.e (Uo.ι ≫ f) hrb
  have hb : b ≫ Ft.e = Uo.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  set k' : Fin e → Γ(Uo.toScheme, ⊤) := fun a ↦ b.appTop (Ft.f a)
  obtain ⟨m, hm⟩ : ∃ m, IsPullback m (Uo.toScheme.zeroLocusSubschemeι (Set.range k'))
      (Ft.U.zeroLocusSubschemeι (Set.range Ft.f)) b :=
    ⟨_, isPullback_zeroLocusSubschemeι b _ _ (Set.range_comp _ _).symm⟩
  have hout : IsPullback (m ≫ Ft.toZ) (Uo.toScheme.zeroLocusSubschemeι (Set.range k')) t
      (Uo.ι ≫ f) := hb ▸ hm.paste_horiz Ft.isPullback
  set eP := sq.flip.lift (m ≫ Ft.toZ) (Uo.toScheme.zeroLocusSubschemeι (Set.range k') ≫ Uo.ι)
    (by rw [hout.w, Category.assoc])
  have hP : IsPullback eP (Uo.toScheme.zeroLocusSubschemeι (Set.range k')) j Uo.ι :=
    IsPullback.of_right (by rwa [IsPullback.lift_fst]) (IsPullback.lift_snd _ _ _ _)
      sq.flip
  have heo : IsOpenImmersion eP := IsOpenImmersion.of_isPullback hP.flip inferInstance
  -- the coordinates of `x'` on `P_t ∩ U`
  have hra : Set.range eP.base ⊆ Set.range F'.e.base := by
    rintro _ ⟨p, rfl⟩
    rw [← hW, Set.mem_preimage, ← Scheme.Hom.comp_apply, hP.w, Scheme.Hom.comp_apply]
    exact (hUsub (Uo.toScheme.zeroLocusSubschemeι (Set.range k') p).property).1
  have := hF'o
  set a := IsOpenImmersion.lift F'.e eP hra
  have ha : a ≫ F'.e = eP := IsOpenImmersion.lift_fac _ _ _
  set h₀ : Fin d → Γ(Uo.toScheme.zeroLocusSubscheme (Set.range k'), ⊤) :=
    fun i ↦ a.appTop (F'.f i)
  obtain ⟨m', hm'⟩ : ∃ m', IsPullback m'
      ((Uo.toScheme.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀))
      (F'.U.zeroLocusSubschemeι (Set.range F'.f)) a :=
    ⟨_, isPullback_zeroLocusSubschemeι a _ _ (Set.range_comp _ _).symm⟩
  have hB : IsPullback (m' ≫ F'.toZ)
      ((Uo.toScheme.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀))
      x' eP := ha ▸ hm'.paste_horiz F'.isPullback
  -- lifting `h₀` to `U`
  choose h' hh' using fun i ↦
    (IsClosedImmersion.isAffine_surjective_of_isAffine
      (Uo.toScheme.zeroLocusSubschemeι (Set.range k'))).2 (h₀ i)
  obtain ⟨p, hp⟩ : (x' ≫ j) z ∈ Set.range Uo.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hzU
  obtain ⟨q, hq, -⟩ := (hB.paste_vert hP).exists_scheme_point z p hp.symm
  exact ⟨Uo.toScheme, Uo.ι, inferInstance, k', h', h₀, hh', eP, heo, hP, _, hB, Ft, b, hb.symm,
    fun _ ↦ rfl, q, hq⟩

end AlgebraicGeometry.Etale
