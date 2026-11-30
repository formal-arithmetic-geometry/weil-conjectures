/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.NestedCupRestriction
public import WeilConjectures.EtaleCohomology.Purity.Smooth.NestedSectionPurity
public import WeilConjectures.EtaleCohomology.Purity.Smooth.RegularImmersionProduct
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedClassMapBaseChange
public import WeilConjectures.EtaleCohomology.Purity.Smooth.RegularImmersionReduction
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SectionTwistShiftTransport

/-!
# Nested purity for sections: the local computation

In the situation of `AlgebraicGeometry.Etale.rightDerivedUpperShriekTateObjectIsoOfSection_comp`
(`g : Q ⟶ B` smooth with a section `t`, `f : P ⟶ Q` smooth, `x` a section of `f ≫ g` factoring
through the base change `j : P_t ⟶ P` of `t` as `x = x' ≫ j`), let `γ` be the class with supports
on `x` whose adjoint is the product of the class of `x'` and of the base change along `f` of the
class of `t`. Near a point of `B`, choose an affine open `U ⊆ P`, functions `k'` on `U` pulled
back from coordinates of `t` (so that `V(k') = P_t ∩ U`) and functions `h'` on `U` whose
restrictions `h₀` to `V(k')` cut out `x'`. This file shows that the restriction of `γ` to `U` is
the cup product `(∂κ(k'₁) ∪ ⋯ ∪ ∂κ(k'_e)) ∪ (∂κ(h'₁) ∪ ⋯ ∪ ∂κ(h'_d))`: the class of `t` restricts
to the product of the `∂κ(k')`, the class of `x'` to the product of the `∂κ(h₀)`, and the adjoint
of a cup product is computed by the class tensor map of its first factor
(`AlgebraicGeometry.Etale.supportedClassMap_cupWithSupports_eq_tensorMap`).

## Main statements

- `AlgebraicGeometry.Etale.exceptionalBaseChangeClass_baseChange`: the base change of the class of
  `t`, near a frame.
- `AlgebraicGeometry.Etale.rightDerivedUpperShriekTateObjectIsoOfSection_inv_baseChange`: the class
  of `x'`, near a frame.
- `AlgebraicGeometry.Etale.supportedClassMap_cupWithSupports_comp_eq_classTensorMap`: the adjoint
  of a cup product through the class tensor map.
- `AlgebraicGeometry.Etale.restrictSupportedClass_eq_cupWithSupportsTateObject`: the local
  computation.

## Implementation details

The objects `M ⊗ᴸ N` appear both as `M ⊗ N` (in `CategoryTheory.classTensorMap`) and as
`((derivedTensor _ _).obj M).obj N` (in `AlgebraicGeometry.Etale.cupWithSupports`). The two are
identified only in statements about abstract objects
(`AlgebraicGeometry.Etale.supportedClassMap_cupWithSupports_comp_eq_classTensorMap`), where the
definitional unfolding is cheap; the concrete computations rewrite with `simp only`, which avoids
type-checking the large rewrite motives.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance] DerivedCategory.braidedCategory'

variable {Λ : Type (u + 1)} [CommRing Λ]

section TateShift

/-- The pullback identification `Lh^*(Λ(m)[2m]) ≅ Λ(m)[2m]` along an equality of twists. -/
lemma leftDerivedUpperStar_map_eqToHom_comp_tateShiftIso_hom [HasTateTwist Λ] {X Y : Scheme.{u}}
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (h : X ⟶ Y) {m m' : ℤ}
    (hm : m = m') (h₁ : (tateObject Λ Y m)⟦2 * m⟧ = (tateObject Λ Y m')⟦2 * m'⟧)
    (h₂ : (tateObject Λ X m)⟦2 * m⟧ = (tateObject Λ X m')⟦2 * m'⟧) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map (eqToHom h₁) ≫
        (leftDerivedUpperStarTateShiftIso Λ h m').hom =
      (leftDerivedUpperStarTateShiftIso Λ h m).hom ≫ eqToHom h₂ := by
  subst hm
  simp

end TateShift


section Composition

variable [Finite Λ] {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (s : X ⟶ Z) (w : a ≫ b = s)
  [IsClosedImmersion a] [IsClosedImmersion b] [IsClosedImmersion s]

/-- The two composition isomorphisms of `R^!` agree:
`AlgebraicGeometry.Etale.rightDerivedUpperShriekIsoCompOfEq` (by uniqueness of adjoints) is the
inverse of `AlgebraicGeometry.Etale.rightDerivedUpperShriekCompIsoOfEq` (by conjugation). -/
lemma rightDerivedUpperShriekIsoCompOfEq_inv :
    (rightDerivedUpperShriekIsoCompOfEq (Λ := Λ) a b s w).inv =
      (rightDerivedUpperShriekCompIsoOfEq Λ b a s w).hom := by
  subst w
  exact (Adjunction.conjugateIsoEquiv_comp_hom_eq_rightAdjointUniq_inv
    (rightDerivedUpperShriekAdjunction Λ a) (rightDerivedUpperShriekAdjunction Λ b)
    (rightDerivedUpperShriekAdjunction Λ _) (rightDerivedLowerShriekCompIsoOfEq Λ a b _ rfl)).symm

end Composition

section TateShiftAdd

variable (Λ) [HasKummerClass Λ] {P Q U : Scheme.{u}} [HasInvertibleExponent Λ P]
  [HasInvertibleExponent Λ Q] [HasInvertibleExponent Λ U] (d e : ℕ) (f : P ⟶ Q) (eU : U ⟶ P)

/-- The pullback along `eU : U ⟶ P` of `Lf^*(Λ_Q(e)[2e]) ⊗ Λ_P(d)[2d] ≅ Λ_P(d + e)[2(d + e)]`
(`AlgebraicGeometry.Etale.tateShiftBaseChangeAddIso`) is the additivity isomorphism of `U`,
through the pullback identifications. -/
lemma leftDerivedUpperStar_map_tateShiftBaseChangeAddIso_hom :
    (L((eU)^*[ModuleCat.{u + 1} Λ])).map (tateShiftBaseChangeAddIso Λ d e f).hom ≫
        (leftDerivedUpperStarTateShiftIso Λ eU ((d + e : ℕ) : ℤ)).hom =
      (leftDerivedUpperStarTensorIso _ eU _ _).hom ≫
        ((L((eU)^*[ModuleCat.{u + 1} Λ])).mapIso (leftDerivedUpperStarTateShiftIso Λ f e) ≪≫
          leftDerivedUpperStarTateShiftIso Λ eU e).hom ▷ _ ≫
        _ ◁ (leftDerivedUpperStarTateShiftIso Λ eU d).hom ≫
        (shiftTateObjectAddIso Λ U e d).hom ≫ eqToHom (by rw [Nat.cast_add, add_comm (d : ℤ)]) := by
  have h₁ := leftDerivedUpperStar_map_shiftTateObjectAddIso (Λ := Λ) eU e d
  have h₂ := leftDerivedUpperStar_map_eqToHom_comp_tateShiftIso_hom (Λ := Λ) eU
    (m := (e : ℤ) + d) (m' := ((d + e : ℕ) : ℤ)) (by rw [Nat.cast_add, add_comm (d : ℤ)])
    (by rw [Nat.cast_add, add_comm (d : ℤ)]) (by rw [Nat.cast_add, add_comm (d : ℤ)])
  have h₃ := leftDerivedUpperStarTensorIso_hom_naturality_left eU
    (leftDerivedUpperStarTateShiftIso Λ f e).hom ((tateObject Λ P d)⟦2 * (d : ℤ)⟧)
  simp only [tateShiftBaseChangeAddIso, Iso.trans_hom, whiskerRightIso_hom, eqToIso.hom,
    Functor.map_comp, Category.assoc, h₂]
  rw [reassoc_of% h₁]
  simp only [derivedTensor_map_app] at h₃
  rw [reassoc_of% h₃, derivedTensorHom_eq_tensorHom, MonoidalCategory.tensorHom_def]
  simp only [Functor.mapIso_hom, comp_whiskerRight, Category.assoc]

end TateShiftAdd

section BaseChangeClass

variable (Λ) [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ]
  {B Q P Pt : Scheme.{u}} (e : ℕ)
  (g : Q ⟶ B) [SmoothOfRelativeDimension e g]
  (t : B ⟶ Q) [IsClosedImmersion t] (ht : t ≫ g = 𝟙 B)
  (f : P ⟶ Q) (j : Pt ⟶ P) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [IsClosedImmersion j]
  {k : Type u} [Field k] (aB : B ⟶ Spec (.of k)) [IsSeparated aB] [LocallyOfFiniteType aB]
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Q]
  {U : Scheme.{u}} [HasInvertibleExponent Λ U] (eU : U ⟶ P) {k' : Fin e → Γ(U, ⊤)}
  {eP : U.zeroLocusSubscheme (Set.range k') ⟶ Pt}
  (hP : IsPullback eP (U.zeroLocusSubschemeι (Set.range k')) j eU)

/-- **The base change of the class of `t` near a frame.** Let `(F_t, f_t)` be a frame of the
section `t`, and `b : U ⟶ F_t` lie over `eU ≫ f`, with `k' = b^* f_t`. The pullback along
`V(k') ⟶ P_t` of the base change along `f` of the class `Λ_B ⟶ Rt^!(Λ(e)[2e])` of `t`
(`AlgebraicGeometry.Etale.exceptionalBaseChangeClass`) is the adjoint of the product of Kummer
boundaries `∂κ(k'₁) ∪ ⋯ ∪ ∂κ(k'_e)`. -/
theorem exceptionalBaseChangeClass_baseChange (Ft : t.EtaleFrame e) {b : U ⟶ Ft.U}
    (hb : eU ≫ f = b ≫ Ft.e) (hk : ∀ a, b.appTop (Ft.f a) = k' a) :
    (leftDerivedUpperStarConstantComplexIso Λ eP).inv ≫
        (L((eP)^*[ModuleCat.{u + 1} Λ])).map (exceptionalBaseChangeClass Λ t f j ft sq
          (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ hP).app _ ≫
        (R(U.zeroLocusSubschemeι (Set.range k'))^![Λ]).map
          ((L((eU)^*[ModuleCat.{u + 1} Λ])).mapIso (leftDerivedUpperStarTateShiftIso Λ f e) ≪≫
            leftDerivedUpperStarTateShiftIso Λ eU e).hom =
      supportedClassMap Λ (U.zeroLocusSubschemeι (Set.range k')) (kummerBoundaryProduct Λ k') := by
  have : HasInvertibleExponent Λ Ft.U := .of_hom Ft.e
  have : HasInvertibleExponent Λ B := .of_hom t
  have := SmoothOfRelativeDimension.smooth e g
  have hT := hasThomFrames_of_section Λ e g t ht aB
  have hR := hasRegularZariskiFrames_of_section e g t ht
  set θ := thomFundamentalClass Λ hT hR (g ≫ aB)
  have h₁ := supportedClassMap_restrictSupportedClass Λ f t j ft sq.flip _ _
    (leftDerivedUpperStarTateShiftIso Λ f e) θ
  have h₂ := supportedClassMap_restrictSupportedClass Λ eU j _ eP hP _ _
    (leftDerivedUpperStarTateShiftIso Λ eU e)
    (restrictSupportedClass Λ f t j ft sq.flip (leftDerivedUpperStarConstantComplexIso Λ f).inv
      (leftDerivedUpperStarTateShiftIso Λ f e) θ)
  have hnat := (rightDerivedUpperShriekBaseChangeMap Λ hP).naturality
    (leftDerivedUpperStarTateShiftIso Λ f e).hom
  have h₃ := restrictSupportedClass_comp_tateShift Λ eU f (eU ≫ f) rfl t j _ ft sq.flip eP hP
    (eP ≫ ft) (hP.paste_horiz sq.flip) θ
  have hs : b.appTop '' Set.range Ft.f = Set.range k' := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hk)
  obtain ⟨m, hm⟩ : ∃ m, IsPullback m (U.zeroLocusSubschemeι (Set.range k'))
      (Ft.U.zeroLocusSubschemeι (Set.range Ft.f)) b :=
    ⟨_, isPullback_zeroLocusSubschemeι b _ _ hs⟩
  have h₄ := restrictSupportedClass_comp_tateShift Λ b Ft.e (eU ≫ f) hb t _ _ Ft.toZ
    Ft.isPullback m hm (eP ≫ ft) (hP.paste_horiz sq.flip) θ
  have h₅ := frameRestriction_thomFundamentalClass Λ hT hR (g ≫ aB) Ft
  rw [frameRestriction] at h₅
  rw [← restrictSupportedClass_kummerBoundaryProduct Λ b Ft.f k' hk m hm, ← frameClass, ← h₅,
    ← h₄, h₃, h₂, h₁]
  have hcl : (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv =
      supportedClassMap Λ t θ := rfl
  simp only [Functor.comp_map] at hnat
  simp only [exceptionalBaseChangeClass, hcl, Functor.map_comp, Category.assoc, Iso.trans_hom,
    Functor.mapIso_hom]
  rw [reassoc_of% hnat]

end BaseChangeClass

section SectionClass

variable (Λ) [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ]
  {B P Pt : Scheme.{u}} (d : ℕ) (j : Pt ⟶ P) (ft : Pt ⟶ B) [SmoothOfRelativeDimension d ft]
  (x' : B ⟶ Pt) [IsClosedImmersion x'] (hx' : x' ≫ ft = 𝟙 B)
  {k : Type u} [Field k] (aB : B ⟶ Spec (.of k)) [IsSeparated aB] [LocallyOfFiniteType aB]
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Pt]
  {U Z₁U : Scheme.{u}} [HasInvertibleExponent Λ U] [HasInvertibleExponent Λ Z₁U] {eU : U ⟶ P}
  {jU : Z₁U ⟶ U} {eP : Z₁U ⟶ Pt} [AlgebraicGeometry.Etale eP] (hP : IsPullback eP jU j eU)
  {h₀ : Fin d → Γ(Z₁U, ⊤)} {eB : Z₁U.zeroLocusSubscheme (Set.range h₀) ⟶ B}
  (hB : IsPullback eB (Z₁U.zeroLocusSubschemeι (Set.range h₀)) x' eP)

/-- **The class of `x'` near a frame.** Let `eP : Z₁U ⟶ P_t` be étale and `h₀` functions on
`Z₁U` cutting out the base change of the section `x'`. The pullback along `V(h₀) ⟶ B` of the
class `Λ_B ⟶ Rx'^!(Λ(d)[2d]) ≅ Rx'^!(Lj^*(Λ(d)[2d]))` of `x'`, through the base change map and
`LeP^* Lj^* ≅ LjU^* LeU^*`, is the adjoint of the product of Kummer boundaries of `h₀`. -/
theorem rightDerivedUpperShriekTateObjectIsoOfSection_inv_baseChange :
    (leftDerivedUpperStarConstantComplexIso Λ eB).inv ≫
        (L((eB)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
            (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ hB).app _ ≫
        (R(Z₁U.zeroLocusSubschemeι (Set.range h₀))^![Λ]).map
          (((derivedSquareUpperStarIso _ hP.toCommSq).symm.app _).hom ≫
            (L((jU)^*[ModuleCat.{u + 1} Λ])).map (leftDerivedUpperStarTateShiftIso Λ eU d).hom) =
      supportedClassMap Λ (Z₁U.zeroLocusSubschemeι (Set.range h₀)) (kummerBoundaryProduct Λ h₀) ≫
        (R(Z₁U.zeroLocusSubschemeι (Set.range h₀))^![Λ]).map
          (leftDerivedUpperStarTateShiftIso Λ jU d).inv := by
  have : HasInvertibleExponent Λ B := .of_hom x'
  have := SmoothOfRelativeDimension.smooth d ft
  have hT := hasThomFrames_of_section Λ d ft x' hx' aB
  have hR := hasRegularZariskiFrames_of_section d ft x' hx'
  set θ := thomFundamentalClass Λ hT hR (ft ≫ aB)
  let G : x'.EtaleFrame d :=
    { U := Z₁U
      e := eP
      etale := inferInstance
      f := h₀
      toZ := eB
      isPullback := hB }
  have h₁ := frameRestriction_thomFundamentalClass Λ hT hR (ft ≫ aB) G
  have h₂ := supportedClassMap_restrictSupportedClass Λ eP x' _ eB hB _ _
    (leftDerivedUpperStarTateShiftIso Λ eP d) θ
  have hcl : (rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv =
      supportedClassMap Λ x' θ := rfl
  have hnat := (rightDerivedUpperShriekBaseChangeMap Λ hB).naturality
    (leftDerivedUpperStarTateShiftIso Λ j d).inv
  have hsq := leftDerivedUpperStarTateShiftIso_square Λ hP.toCommSq (d : ℤ)
  simp only [Functor.comp_map] at hnat
  have h₁' : restrictSupportedClass Λ eP x' _ eB hB
      (leftDerivedUpperStarConstantComplexIso Λ eP).inv
      (leftDerivedUpperStarTateShiftIso Λ eP d) θ = kummerBoundaryProduct Λ h₀ := h₁
  have hinner : (L((eP)^*[ModuleCat.{u + 1} Λ])).map
        (leftDerivedUpperStarTateShiftIso Λ j d).inv ≫
      ((derivedSquareUpperStarIso _ hP.toCommSq).symm.app _).hom ≫
        (L((jU)^*[ModuleCat.{u + 1} Λ])).map (leftDerivedUpperStarTateShiftIso Λ eU d).hom =
      (leftDerivedUpperStarTateShiftIso Λ eP d).hom ≫
        (leftDerivedUpperStarTateShiftIso Λ jU d).inv := by
    rw [← cancel_epi ((L((eP)^*[ModuleCat.{u + 1} Λ])).map
        (leftDerivedUpperStarTateShiftIso Λ j d).hom),
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% hsq, Iso.hom_inv_id, Category.comp_id]
    rfl
  rw [← h₁', h₂, hcl]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hnat, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hinner]

end SectionClass

section Cup

variable {U : Scheme.{u}} {d e : ℕ} (k' : Fin e → Γ(U, ⊤)) (h' : Fin d → Γ(U, ⊤))
  (h₀ : Fin d → Γ(U.zeroLocusSubscheme (Set.range k'), ⊤))

/-- The zero locus of `h₀` in `V(k')`, for `h₀` the restriction of `h'`, is the intersection
`V(k') ∩ V(h')`. -/
lemma isPullback_zeroLocusSubschemeι_restrict
    (hh : ∀ a, (U.zeroLocusSubschemeι (Set.range k')).appTop (h' a) = h₀ a) :
    IsPullback ((U.zeroLocusSubschemeι (Set.range k')).zeroLocusSubschemeMap (Set.range h')
        (Set.range h₀) ((Set.range_comp _ _).symm.trans (congrArg Set.range (funext hh))))
      ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀))
      (U.zeroLocusSubschemeι (Set.range h')) (U.zeroLocusSubschemeι (Set.range k')) :=
  isPullback_zeroLocusSubschemeι _ _ _ _

/-- The range of the zero locus of `h₀` in `V(k')` is the intersection of `V(k')` and `V(h')`. -/
lemma range_zeroLocusSubschemeι_restrict
    (hh : ∀ a, (U.zeroLocusSubschemeι (Set.range k')).appTop (h' a) = h₀ a) :
    Set.range ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀) ≫
        U.zeroLocusSubschemeι (Set.range k')).base =
      Set.range (U.zeroLocusSubschemeι (Set.range k')).base ∩
        Set.range (U.zeroLocusSubschemeι (Set.range h')).base :=
  Scheme.range_eq_inter_of_isPullback (isPullback_zeroLocusSubschemeι_restrict k' h' h₀ hh).flip rfl

end Cup

section CupAdjoint

variable (Λ) [Finite Λ] {U : Scheme.{u}}

-- the identification `M ⊗ N = ((derivedTensor _ _).obj M).obj N` is deep
set_option maxRecDepth 20000 in
/-- **The adjoint of a cup product through the class tensor map**, followed by a change of
coefficients `φ : M ⊗ᴸ N ⟶ K`: the form of
`AlgebraicGeometry.Etale.supportedClassMap_cupWithSupports_eq_tensorMap` through
`CategoryTheory.classTensorMap`. -/
theorem supportedClassMap_cupWithSupports_comp_eq_classTensorMap {Z₁ Z₂ Z' : Scheme.{u}}
    (i₁ : Z₁ ⟶ U) (i₂ : Z₂ ⟶ U) (i : Z' ⟶ U) (j : Z' ⟶ Z₁) (g : Z' ⟶ Z₂)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] [IsClosedImmersion i] [IsClosedImmersion j]
    (hg : IsPullback g j i₂ i₁) (hi : j ≫ i₁ = i)
    (h : Set.range i.base = Set.range i₁.base ∩ Set.range i₂.base)
    {M N K : _root_.DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (L' : _root_.DerivedCategory (Sheaf Z₁.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (τ : (L((i₁)^*[ModuleCat.{u + 1} Λ])).obj N ≅ L')
    (Δ : constantComplex Λ U ⟶
      ((derivedTensor (ModuleCat.{u + 1} Λ) U).obj (constantComplex Λ U)).obj
        (constantComplex Λ U))
    (hΔ : Δ ≫ (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) U _).hom = 𝟙 _)
    (α : constantComplex Λ U ⟶
      (R(i₁)_![ModuleCat.{u + 1} Λ]).obj ((R(i₁)^![Λ]).obj M))
    (β : constantComplex Λ U ⟶
      (R(i₂)_![ModuleCat.{u + 1} Λ]).obj ((R(i₂)^![Λ]).obj N)) (φ : M ⊗ N ⟶ K) :
    supportedClassMap Λ i (cupWithSupports Λ i₁ i₂ i h Δ α β ≫
        (R(i)_![ModuleCat.{u + 1} Λ]).map ((R(i)^![Λ]).map φ)) =
      supportedClassMap Λ j (restrictSupportedClass Λ i₁ i₂ j g hg
          (leftDerivedUpperStarConstantComplexIso Λ i₁).inv τ β) ≫
        (R(j)^![Λ]).map (τ.inv ≫ classTensorMap
          (fun M N ↦ rightDerivedUpperShriekTensorMap i₁ M N) (supportedClassMap Λ i₁ α) N) ≫
        (rightDerivedUpperShriekCompIsoOfEq Λ i₁ j i hi).hom.app (M ⊗ N) ≫
        (R(i)^![Λ]).map φ := by
  rw [supportedClassMap_comp_map_rightDerivedUpperShriek,
    supportedClassMap_cupWithSupports_eq_tensorMap Λ i₁ i₂ i j g hg hi h L' τ Δ hΔ α β]
  simp only [classTensorMap, Category.assoc]
  rfl

end CupAdjoint

section EqToHom

/-- A cup product of Tate classes followed by an identification of twists, as a cup product
followed by a change of coefficients. -/
lemma cupWithSupportsTateObject_comp_eqToHom [Finite Λ] [HasKummerClass Λ]
    {U Z₁ Z₂ Z : Scheme.{u}} [HasInvertibleExponent Λ U] (i₁ : Z₁ ⟶ U) (i₂ : Z₂ ⟶ U) (i : Z ⟶ U)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] [IsClosedImmersion i]
    (h : Set.range i.base = Set.range i₁.base ∩ Set.range i₂.base) {m m' n : ℤ} (hn : m + m' = n)
    (α : constantComplex Λ U ⟶ (R(i₁)_![ModuleCat.{u + 1} Λ]).obj
      ((R(i₁)^![Λ]).obj ((tateObject Λ U m)⟦2 * m⟧)))
    (β : constantComplex Λ U ⟶ (R(i₂)_![ModuleCat.{u + 1} Λ]).obj
      ((R(i₂)^![Λ]).obj ((tateObject Λ U m')⟦2 * m'⟧))) :
    cupWithSupportsTateObject Λ i₁ i₂ i h α β ≫ (eqToHom (by rw [hn]) : _ ⟶
        (R(i)_![ModuleCat.{u + 1} Λ]).obj ((R(i)^![Λ]).obj ((tateObject Λ U n)⟦2 * n⟧))) =
      cupWithSupports Λ i₁ i₂ i h (constantComplexDiagonal Λ U) α β ≫
        (R(i)_![ModuleCat.{u + 1} Λ]).map ((R(i)^![Λ]).map
          ((shiftTateObjectAddIso Λ U m m').hom ≫
            (eqToHom (by rw [hn]) : _ ⟶ (tateObject Λ U n)⟦2 * n⟧))) := by
  subst hn
  simp [cupWithSupportsTateObject]

end EqToHom

section Local

variable (Λ) [Finite Λ] [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ]
  {B Q P Pt : Scheme.{u}} (d e : ℕ)
  (g : Q ⟶ B) [SmoothOfRelativeDimension e g]
  (t : B ⟶ Q) [IsClosedImmersion t] (ht : t ≫ g = 𝟙 B)
  (f : P ⟶ Q)
  (x : B ⟶ P) [IsClosedImmersion x]
  (j : Pt ⟶ P) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [IsClosedImmersion j]
  [SmoothOfRelativeDimension d ft]
  (x' : B ⟶ Pt) [IsClosedImmersion x'] (hx' : x' ≫ ft = 𝟙 B) (hx'j : x' ≫ j = x)
  {k : Type u} [Field k] (aB : B ⟶ Spec (.of k)) [IsSeparated aB] [LocallyOfFiniteType aB]
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q]

/-- The computational core of
`AlgebraicGeometry.Etale.restrictSupportedClass_eq_cupWithSupportsTateObject`: the pullback to
`V(k') ∩ V(h')` of the adjoint of `γ`, compared with the adjoint of the cup product, once the
class of `V(h₀) ⊆ V(k')` has been identified with the product of Kummer boundaries of `h₀`. -/
lemma supportedClassMap_restrictSupportedClass_eq_aux {U : Scheme.{u}}
    [HasInvertibleExponent Λ U] (eU : U ⟶ P) {k' : Fin e → Γ(U, ⊤)}
    [HasInvertibleExponent Λ (U.zeroLocusSubscheme (Set.range k'))] [HasInvertibleExponent Λ B]
    {h₀ : Fin d → Γ(U.zeroLocusSubscheme (Set.range k'), ⊤)}
    {eP : U.zeroLocusSubscheme (Set.range k') ⟶ Pt} [AlgebraicGeometry.Etale eP]
    (hP : IsPullback eP (U.zeroLocusSubschemeι (Set.range k')) j eU)
    {eB : (U.zeroLocusSubscheme (Set.range k')).zeroLocusSubscheme (Set.range h₀) ⟶ B}
    (hB : IsPullback eB ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
      (Set.range h₀)) x' eP)
    (hBx : IsPullback eB ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
      (Set.range h₀) ≫ U.zeroLocusSubschemeι (Set.range k')) x eU)
    (Ft : t.EtaleFrame e) {b : U ⟶ Ft.U} (hb : eU ≫ f = b ≫ Ft.e)
    (hk : ∀ a, b.appTop (Ft.f a) = k' a) :
    (leftDerivedUpperStarConstantComplexIso Λ eB).inv ≫
        (L((eB)^*[ModuleCat.{u + 1} Λ])).map
          (((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
            (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv ≫
            (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
              (exceptionalBaseChangeClass Λ t f j ft sq
                (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv)
              ((tateObject Λ P d)⟦2 * (d : ℤ)⟧)) ≫
            (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫
            (R(x)^![Λ]).map (tateShiftBaseChangeAddIso Λ d e f).hom) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ hBx).app _ ≫
        (R((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀) ≫
            U.zeroLocusSubschemeι (Set.range k'))^![Λ]).map
          (leftDerivedUpperStarTateShiftIso Λ eU ((d + e : ℕ) : ℤ)).hom =
      supportedClassMap Λ ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
          (Set.range h₀)) (kummerBoundaryProduct Λ h₀) ≫
        (R((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀))^![Λ]).map
          ((leftDerivedUpperStarTateShiftIso Λ (U.zeroLocusSubschemeι (Set.range k')) d).inv ≫
            classTensorMap
              (fun M N ↦
                rightDerivedUpperShriekTensorMap (U.zeroLocusSubschemeι (Set.range k')) M N)
              (supportedClassMap Λ (U.zeroLocusSubschemeι (Set.range k'))
                (kummerBoundaryProduct Λ k'))
              ((tateObject Λ U d)⟦2 * (d : ℤ)⟧)) ≫
        (rightDerivedUpperShriekCompIsoOfEq Λ (U.zeroLocusSubschemeι (Set.range k'))
          ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀)) _ rfl).hom.app
            _ ≫
        (R((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀) ≫
            U.zeroLocusSubschemeι (Set.range k'))^![Λ]).map
          ((shiftTateObjectAddIso Λ U e d).hom ≫
            (eqToHom (by rw [Nat.cast_add, add_comm (d : ℤ)]) : _ ⟶
              (tateObject Λ U ((d + e : ℕ) : ℤ))⟦2 * ((d + e : ℕ) : ℤ)⟧)) := by
  have hnat := (rightDerivedUpperShriekBaseChangeMap Λ hBx).naturality
    (tateShiftBaseChangeAddIso Λ d e f).hom
  simp only [Functor.comp_map] at hnat
  have hT1 := congrArg (R((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
      (Set.range h₀) ≫ U.zeroLocusSubschemeι (Set.range k'))^![Λ]).map
    (leftDerivedUpperStar_map_tateShiftBaseChangeAddIso_hom Λ d e f eU)
  have hbcl := leftDerivedUpperStar_map_classTensorMap_comp_baseChange hx'j hP hB rfl hBx
    ((L((eU)^*[ModuleCat.{u + 1} Λ])).mapIso (leftDerivedUpperStarTateShiftIso Λ f e) ≪≫
      leftDerivedUpperStarTateShiftIso Λ eU e) (leftDerivedUpperStarTateShiftIso Λ eU d)
    (exceptionalBaseChangeClass Λ t f j ft sq
      (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv)
    ((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
      (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv)
  have hA := exceptionalBaseChangeClass_baseChange Λ e g t ht f j ft sq aB eU hP Ft hb hk
  have hB' := rightDerivedUpperShriekTateObjectIsoOfSection_inv_baseChange Λ d j ft x' hx' aB hP hB
  have hE := rightDerivedUpperShriekIsoCompOfEq_inv (Λ := Λ)
    ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι (Set.range h₀))
    (U.zeroLocusSubschemeι (Set.range k')) _ rfl
  simp only [Functor.map_comp, Category.assoc] at hT1 hbcl hB' ⊢
  simp only [reassoc_of% hnat, hT1]
  simp only [reassoc_of% hbcl]
  simp only [← hA, ← reassoc_of% hB', ← hE]

/-- **Nested purity near a frame.** Let `γ` be the class with supports on `x` whose adjoint is the
product of the class of `x'` and of the base change of the class of `t`. On an open `eU : U ⟶ P`
with functions `k'` (pulled back from a frame of `t`) cutting out `P_t ∩ U` and `h'` restricting to
functions `h₀` on `V(k')` cutting out `x'`, the restriction of `γ` to the zero locus of `h₀` in
`V(k')` is the cup product `(∂κ(k'₁) ∪ ⋯ ∪ ∂κ(k'_e)) ∪ (∂κ(h'₁) ∪ ⋯ ∪ ∂κ(h'_d))`. -/
theorem restrictSupportedClass_eq_cupWithSupportsTateObject {U : Scheme.{u}}
    [HasInvertibleExponent Λ U] (eU : U ⟶ P) {k' : Fin e → Γ(U, ⊤)} {h' : Fin d → Γ(U, ⊤)}
    {h₀ : Fin d → Γ(U.zeroLocusSubscheme (Set.range k'), ⊤)}
    (hh : ∀ a, (U.zeroLocusSubschemeι (Set.range k')).appTop (h' a) = h₀ a)
    {eP : U.zeroLocusSubscheme (Set.range k') ⟶ Pt} [AlgebraicGeometry.Etale eP]
    (hP : IsPullback eP (U.zeroLocusSubschemeι (Set.range k')) j eU)
    {eB : (U.zeroLocusSubscheme (Set.range k')).zeroLocusSubscheme (Set.range h₀) ⟶ B}
    (hB : IsPullback eB ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
      (Set.range h₀)) x' eP)
    (hBx : IsPullback eB ((U.zeroLocusSubscheme (Set.range k')).zeroLocusSubschemeι
      (Set.range h₀) ≫ U.zeroLocusSubschemeι (Set.range k')) x eU)
    (Ft : t.EtaleFrame e) {b : U ⟶ Ft.U} (hb : eU ≫ f = b ≫ Ft.e)
    (hk : ∀ a, b.appTop (Ft.f a) = k' a)
    (γ : constantComplex Λ P ⟶ (R(x)_![ModuleCat.{u + 1} Λ]).obj
      ((R(x)^![Λ]).obj ((tateObject Λ P ((d + e : ℕ) : ℤ))⟦2 * ((d + e : ℕ) : ℤ)⟧)))
    (hγ : supportedClassMap Λ x γ =
      ((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
        (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv)
          ((tateObject Λ P d)⟦2 * (d : ℤ)⟧)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫
        (R(x)^![Λ]).map (tateShiftBaseChangeAddIso Λ d e f).hom) :
    restrictSupportedClass Λ eU x _ eB hBx (leftDerivedUpperStarConstantComplexIso Λ eU).inv
        (leftDerivedUpperStarTateShiftIso Λ eU ((d + e : ℕ) : ℤ)) γ =
      cupWithSupportsTateObject Λ (U.zeroLocusSubschemeι (Set.range k'))
          (U.zeroLocusSubschemeι (Set.range h')) _ (range_zeroLocusSubschemeι_restrict k' h' h₀ hh)
          (kummerBoundaryProduct Λ k') (kummerBoundaryProduct Λ h') ≫
        eqToHom (by rw [Nat.cast_add, add_comm (d : ℤ)]) := by
  have : HasInvertibleExponent Λ (U.zeroLocusSubscheme (Set.range k')) := .of_hom eP
  have : HasInvertibleExponent Λ B := .of_hom x
  apply (supportedClassMap_bijective Λ _ _).injective
  rw [supportedClassMap_restrictSupportedClass, hγ]
  conv_rhs => rw [cupWithSupportsTateObject_comp_eqToHom _ _ _ _ (m := e) (m' := d)
      (n := ((d + e : ℕ) : ℤ)) (by rw [Nat.cast_add, add_comm (d : ℤ)]),
    supportedClassMap_cupWithSupports_comp_eq_classTensorMap Λ _ _ _ _ _
      (isPullback_zeroLocusSubschemeι_restrict k' h' h₀ hh) rfl _ _
      (leftDerivedUpperStarTateShiftIso Λ (U.zeroLocusSubschemeι (Set.range k')) d)
      (constantComplexDiagonal Λ U) (constantComplexDiagonal_comp_derivedTensorLeftUnitor_hom Λ U)]
  have hres := restrictSupportedClass_kummerBoundaryProduct Λ _ h' h₀ hh _
    (isPullback_zeroLocusSubschemeι_restrict k' h' h₀ hh)
  simp only [hres]
  exact supportedClassMap_restrictSupportedClass_eq_aux Λ d e g t ht f x j ft sq x' hx' hx'j aB
    eU hP hB hBx Ft hb hk

end Local

end AlgebraicGeometry.Etale
