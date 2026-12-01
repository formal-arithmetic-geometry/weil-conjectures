/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.NestedSectionFrames
public import WeilConjectures.EtaleCohomology.Purity.Smooth.NestedSectionThomClassLocal

/-!
# Nested purity for sections: the fundamental class

Let `g : Q ⟶ B` be smooth of relative dimension `e` with a closed section `t`, `f : P ⟶ Q` smooth
of relative dimension `d`, `x : B ⟶ P` a closed section of `f ≫ g`, and let `j : P_t ⟶ P`,
`f_t : P_t ⟶ B` be the base change of `f` along `t`, with induced section `x' : B ⟶ P_t`. This
file proves that the purity isomorphism of `x` is the product of those of `x'` and of `t`: the
fundamental class of `x` is the cup product of the fundamental class of `x'` and of the base change
of the fundamental class of `t`.

## Main statements

- `AlgebraicGeometry.Etale.exists_etaleFrame_frameRestriction_eq_frameClass`: the frame of a
  nested section, built from adapted coordinates.
- `AlgebraicGeometry.Etale.thomFundamentalClassMap_eq_of_forall_exists_frameRestriction_eq`: a
  criterion for a morphism to be the map `cl_i` of the fundamental class.
- `AlgebraicGeometry.Etale.rightDerivedUpperShriekTateObjectIsoOfSection_comp`: nested purity for
  sections.

## Implementation details

The product of the two purity isomorphisms is the adjoint of a class `γ` with supports on `x`. By
the uniqueness of the fundamental class
(`AlgebraicGeometry.Etale.HasThomFrames.eq_of_forall_exists_frameRestriction_eq`) it suffices to
see that `γ` restricts to the frame class on Zariski frames around every point. Near a point, on an
affine open `U ⊆ P` with coordinates `k'` of `t` pulled back along `f` and functions `h'`
restricting to coordinates of `x'` on `P_t ∩ U`
(`AlgebraicGeometry.Etale.exists_nestedCoordinates`), the restriction of `γ` is the cup product of
the Kummer boundaries of `k'` and of `h'`
(`AlgebraicGeometry.Etale.restrictSupportedClass_eq_cupWithSupportsTateObject`), which is the frame
class of `(k', h')` (`AlgebraicGeometry.Etale.kummerBoundaryProduct_append`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance] DerivedCategory.braidedCategory'

section Frame

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] [HasKummerClass Λ] {B P : Scheme.{u}}
  [HasInvertibleExponent Λ P]

/-- **The frame of a nested section.** Let `x : B ⟶ P` be a closed immersion and `eU : U ⟶ P` an
open immersion with functions `k'`, `h'` on `U` such that `x` is cut out on `U` by the restriction
`h₀` of `h'` to `V(k')`. Then `(U, (k', h'))` is a Zariski frame of `x` of codimension `d + e`,
and a class `γ ∈ H^{2(d + e)}_B(P, Λ(d + e))` whose restriction to `V(h₀) ⊆ V(k')` is
`(∂κ(k'₁) ∪ ⋯ ∪ ∂κ(k'_e)) ∪ (∂κ(h'₁) ∪ ⋯ ∪ ∂κ(h'_d))` restricts to the frame class. -/
theorem exists_etaleFrame_frameRestriction_eq_frameClass {d e : ℕ} (x : B ⟶ P)
    [IsClosedImmersion x] {U : Scheme.{u}} [HasInvertibleExponent Λ U] (eU : U ⟶ P)
    [IsOpenImmersion eU] {k' : Fin e → Γ(U, ⊤)} {h' : Fin d → Γ(U, ⊤)}
    {h₀ : Fin d → Γ(U.zeroLocusSubscheme (Set.range k'), ⊤)}
    [HasInvertibleExponent Λ (U.zeroLocusSubscheme (Set.range k'))]
    (hh : ∀ a, (U.zeroLocusSubschemeι (Set.range k')).appTop (h' a) = h₀ a)
    {eB : (U.zeroLocusSubscheme (Set.range k')).zeroLocusSubscheme (Set.range h₀) ⟶ B}
    (hBx : IsPullback eB ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
      (Set.range h₀) ≫ U.zeroLocusSubschemeι (Set.range k')) x eU) {z : B} (hz : z ∈ Set.range eB)
    (γ : constantComplex Λ P ⟶ (R(x)_![ModuleCat.{u + 1} Λ]).obj
      ((R(x)^![Λ]).obj ((tateObject Λ P ((d + e : ℕ) : ℤ))⟦2 * ((d + e : ℕ) : ℤ)⟧)))
    (hγ : restrictSupportedClass Λ eU x _ eB hBx (leftDerivedUpperStarConstantComplexIso Λ eU).inv
        (leftDerivedUpperStarTateShiftIso Λ eU ((d + e : ℕ) : ℤ)) γ =
      cupWithSupportsTateObject Λ (U.zeroLocusSubschemeι (Set.range k'))
          (U.zeroLocusSubschemeι (Set.range h')) _ (range_zeroLocusSubschemeι_restrict k' h' h₀ hh)
          (kummerBoundaryProduct Λ k') (kummerBoundaryProduct Λ h') ≫
        eqToHom (by rw [Nat.cast_add, add_comm (d : ℤ)])) :
    ∃ F : x.EtaleFrame (d + e), IsOpenImmersion F.e ∧ z ∈ Set.range F.toZ ∧
      frameRestriction Λ F γ = frameClass Λ F := by
  set f' : Fin (d + e) → Γ(U, ⊤) := fun i ↦ Fin.append k' h' (Fin.cast (Nat.add_comm d e) i)
  have hr : Set.range f' = Set.range (Fin.append k' h') := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast (Nat.add_comm e d) i, by simp [f']⟩
  have hS : Ideal.span (Set.range f') = Ideal.span (Set.range k') ⊔ Ideal.span (Set.range h') := by
    rw [hr, Fin.range_append, Ideal.span_union]
  have hU := isPullback_zeroLocusSubschemeι_union hS
  have hR := (isPullback_zeroLocusSubschemeι_restrict k' h' h₀ hh).flip
  set φ := hU.isoIsPullback _ _ hR
  have hφ : φ.hom ≫ (U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀) ≫
      U.zeroLocusSubschemeι (Set.range k') = U.zeroLocusSubschemeι (Set.range f') := by
    rw [IsPullback.isoIsPullback_hom_fst_assoc, IdealSheafData.inclusion_subschemeι]
  have hg₂ : IsPullback φ.hom (U.zeroLocusSubschemeι (Set.range f'))
      ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀) ≫
        U.zeroLocusSubschemeι (Set.range k')) (𝟙 U) :=
    IsPullback.of_horiz_isIso ⟨by rw [hφ, Category.comp_id]⟩
  have hF : IsPullback (φ.hom ≫ eB) (U.zeroLocusSubschemeι (Set.range f')) x eU := by
    simpa using hg₂.paste_horiz hBx
  let F : x.EtaleFrame (d + e) :=
    { U := U
      e := eU
      etale := inferInstance
      f := f'
      toZ := φ.hom ≫ eB
      isPullback := hF }
  obtain ⟨q, rfl⟩ := hz
  refine ⟨F, inferInstanceAs (IsOpenImmersion eU), ⟨φ.inv q, by simp [F]⟩, ?_⟩
  have hrF : Set.range (U.zeroLocusSubschemeι (Set.range f')).base =
      Set.range (U.zeroLocusSubschemeι (Set.range k')).base ∩
        Set.range (U.zeroLocusSubschemeι (Set.range h')).base :=
    Scheme.range_eq_inter_of_isPullback hU (IdealSheafData.inclusion_subschemeι _)
  have hfr : frameRestriction Λ F γ = restrictSupportedClass Λ eU x _ (φ.hom ≫ eB) hF
      (leftDerivedUpperStarConstantComplexIso Λ eU).inv
      (leftDerivedUpperStarTateShiftIso Λ eU ((d + e : ℕ) : ℤ)) γ := rfl
  have h₁ := restrictSupportedClass_comp_tateShift Λ (𝟙 U) eU eU (Category.id_comp eU).symm x _ _
    eB hBx φ.hom hg₂ (φ.hom ≫ eB) hF γ
  have h₂ := restrictSupportedClass_cupWithSupportsTateObject Λ (𝟙 U) _ _ _ _ _ _
    (range_zeroLocusSubschemeι_restrict k' h' h₀ hh) hrF (𝟙 _) (𝟙 _) φ.hom
    (IsPullback.id_horiz _) (IsPullback.id_horiz _) hg₂ (kummerBoundaryProduct Λ k')
    (kummerBoundaryProduct Λ h')
  have h₃ := restrictSupportedClass_kummerBoundaryProduct Λ (𝟙 U) k' k' (fun _ ↦ rfl) (𝟙 _)
    (IsPullback.id_horiz _)
  have h₄ := restrictSupportedClass_kummerBoundaryProduct Λ (𝟙 U) h' h' (fun _ ↦ rfl) (𝟙 _)
    (IsPullback.id_horiz _)
  have h₅ := kummerBoundaryProduct_eq_comp_eqToHom Λ (Nat.add_comm e d) (Fin.append k' h') f'
    (fun i ↦ by simp [f'])
  have h₆ := kummerBoundaryProduct_append Λ k' h'
  have h₇ := cupWithSupportsTateObject_zeroLocusSubschemeι_congr Λ _ _ hr hrF
    (by rw [Fin.range_append, Scheme.range_zeroLocusSubschemeι_union])
    (kummerBoundaryProduct Λ k') (kummerBoundaryProduct Λ h')
  have h₈ : frameClass Λ F = kummerBoundaryProduct Λ f' := rfl
  rw [hfr, h₁, hγ, restrictSupportedClass_comp_eqToHom, h₂, h₃, h₄, h₈, h₅, h₆, h₇]
  · simp only [Category.assoc, eqToHom_trans]
  · push_cast
    ring

omit [Finite Λ] in
/-- `cl_i = ρ` for a morphism `ρ : Λ_Z ⟶ Ri^!(Λ(c)[2c])` as soon as every class with supports
whose adjoint is `ρ` restricts to the frame class on Zariski frames around every point. -/
theorem thomFundamentalClassMap_eq_of_forall_exists_frameRestriction_eq [Finite Λ]
    [HasKummerClass.IsNormalized Λ] {Z : Scheme.{u}} {c : ℕ} {i : Z ⟶ P} [IsClosedImmersion i]
    (hT : HasThomFrames Λ c i) (hR : HasRegularZariskiFrames c i) {k : Type u} [Field k]
    (aX : P ⟶ Spec (.of k)) [LocallyOfFiniteType aX]
    (ρ : constantComplex Λ Z ⟶ (R(i)^![Λ]).obj ((tateObject Λ P c)⟦2 * (c : ℤ)⟧))
    (h : ∀ γ, supportedClassMap Λ i γ = ρ → ∀ z : Z, ∃ F : i.EtaleFrame c,
      IsOpenImmersion F.e ∧ z ∈ Set.range F.toZ ∧ frameRestriction Λ F γ = frameClass Λ F) :
    thomFundamentalClassMap Λ hT hR aX = ρ := by
  obtain ⟨γ, rfl⟩ := (supportedClassMap_bijective Λ i _).2 ρ
  refine congrArg (supportedClassMap Λ i) (hT.eq_of_forall_exists_frameRestriction_eq fun z ↦ ?_)
  obtain ⟨F, hF, hz, hγF⟩ := h γ rfl z
  exact ⟨F, hF, hz, by rw [frameRestriction_thomFundamentalClass, hγF]⟩

end Frame

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ]
  {B Q P Pt : Scheme.{u}} (d e : ℕ)
  (g : Q ⟶ B) [SmoothOfRelativeDimension e g] [HasCompactification g]
  (t : B ⟶ Q) [IsClosedImmersion t] (ht : t ≫ g = 𝟙 B)
  (f : P ⟶ Q) [SmoothOfRelativeDimension d f] [HasCompactification f] [QuasiCompact f]
  [HasCompactification (f ≫ g)] [SmoothOfRelativeDimension (d + e) (f ≫ g)]
  [QuasiCompact (f ≫ g)]
  (x : B ⟶ P) [IsClosedImmersion x] (hx : x ≫ f ≫ g = 𝟙 B)
  (j : Pt ⟶ P) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [IsClosedImmersion j]
  [SmoothOfRelativeDimension d ft] [HasCompactification ft] [QuasiCompact ft]
  (x' : B ⟶ Pt) [IsClosedImmersion x'] (hx' : x' ≫ ft = 𝟙 B) (hx'j : x' ≫ j = x)
  {k : Type u} [Field k] (aB : B ⟶ Spec (.of k)) [IsSeparated aB] [LocallyOfFiniteType aB]
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q]
  [QuasiSeparatedSpace Q]

omit [SmoothOfRelativeDimension d f] [QuasiCompact f] [HasCompactification (f ≫ g)]
  [QuasiCompact (f ≫ g)] [HasCompactification ft] [QuasiCompact ft] [QuasiSeparatedSpace Q] in
/-- **Nested purity for sections.** The purity isomorphism `Rx^!(Λ(d + e)[2(d + e)]) ≅ Λ_B` of the
section `x` of `f ≫ g` is the product of the purity isomorphism of the section `x'` of the base
change `f_t` of `f` along `t` and of the base change along `f` of the purity isomorphism of `t`:
the fundamental class of `x` is the cup product of those of `x'` and of `t`. -/
theorem rightDerivedUpperShriekTateObjectIsoOfSection_comp :
    (rightDerivedUpperShriekTateObjectIsoOfSection Λ (d + e) (f ≫ g) x hx aB).inv =
      ((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
        (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv)
          ((tateObject Λ P d)⟦2 * (d : ℤ)⟧)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫
        (R(x)^![Λ]).map (tateShiftBaseChangeAddIso Λ d e f).hom := by
  have : HasInvertibleExponent Λ B := .of_hom x
  have := SmoothOfRelativeDimension.smooth (d + e) (f ≫ g)
  refine thomFundamentalClassMap_eq_of_forall_exists_frameRestriction_eq
    (hasThomFrames_of_section Λ (d + e) (f ≫ g) x hx aB)
    (hasRegularZariskiFrames_of_section (d + e) (f ≫ g) x hx) ((f ≫ g) ≫ aB) _
    fun γ hγ z ↦ ?_
  obtain ⟨U, eU, _, k', h', h₀, hh, eP, _, hP, eB, hB, Ft, b, hb, hk, hz⟩ :=
    exists_nestedCoordinates d e t f j x' g ht ft sq hx' z
  have : HasInvertibleExponent Λ U := .of_hom eU
  have : HasInvertibleExponent Λ (U.zeroLocusSubscheme (Set.range k')) := .of_hom eP
  have hBx : IsPullback eB ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
      (Set.range h₀) ≫ U.zeroLocusSubschemeι (Set.range k')) x eU := hx'j ▸ hB.paste_vert hP
  exact exists_etaleFrame_frameRestriction_eq_frameClass x eU hh hBx hz γ
    (restrictSupportedClass_eq_cupWithSupportsTateObject Λ d e g t ht f x j ft sq x' hx' hx'j aB
      eU hh hP hB hBx Ft hb hk γ hγ)

end AlgebraicGeometry.Etale
