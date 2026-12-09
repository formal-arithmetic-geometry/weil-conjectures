/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.DualBaseChangeTrace
public import WeilConjectures.SixFunctors.Etale.Derived.Identity
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.PullbackFstIsoCounit
public import WeilConjectures.SixFunctors.Etale.Derived.ProjectionFormula.Unit
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.IdUnit
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethVerdierPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LowerShriekTrace
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.Tactic.HEqCongr
import WeilConjectures.Tactic.TransportExact

/-!
# The exceptional Künneth isomorphism and the trace under proper pushforward to the point

Let `Ω` be a field, `s = Spec Ω`, `Λ` a finite ring of exponent invertible in `Ω`, `a : X ⟶ s`
proper, `p₁, p₂` the projections of `P = X ×_s X`, `π₁, π₂` those of `s ×_s s` and
`q = a × a : P ⟶ s ×_s s`. This file proves that the Künneth map at `(K, ω_X)`, followed by
`Rq_*` of the inverse exceptional Künneth isomorphism `α_X⁻¹ : K ⊠ ω_X ≅ Rp₁^! K` and the
exceptional pushforward map `Rq_* Rp₁^! K ⟶ Rπ₁^! Ra_! K`, is `Ra_* K ≅ Ra_! K` tensored with the
trace `τ_a : Ra_* ω_X ⟶ ω_s`, followed by the inverse exceptional Künneth isomorphism of the point
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethMapOfSquares_comp_map_inv_comp_`
`exceptionalPushforwardMap`).

## Main statements

- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.kunnethMapOfSquares_comp_map_inv_comp_`
  `exceptionalPushforwardMap`: the compatibility above.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_kunnethMapOfSquares_comp_`
  `rightDerivedLowerShriekCompIso_eq`: the Künneth map, pushed forward to the point and read
  through the projection formula of `p₁` and compact-support base change, is the Künneth formula
  for compact supports of the point (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.`
  `pointProjectionMap`).
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointProjectionMap_comp_map_counit`: the
  trace step, `ω_X ⟶ Λ` against `τ_a` and the counit of the point.

## Implementation details

Both sides of the main compatibility are transposed along `Rπ₁_! ⊣ Rπ₁^!`. The transposes of the
two exceptional Künneth isomorphisms are computed by
`AlgebraicGeometry.Etale.map_rightDerivedUpperShriekPullbackFstIso_inv_comp_counit_eq` (projection
formula, compact-support base change and counit), and that of the exceptional pushforward map is
the composition isomorphism `Rπ₁_! Rq_! ≅ Ra_! Rp₁_!` followed by the counit of `p₁`. What remains
is the Künneth step `map_kunnethMapOfSquares_comp_rightDerivedLowerShriekCompIso_eq`, the trace
step `pointProjectionMap_comp_map_counit` (proved from the right unitality of the projection map of
`a`, the unit law of the composition isomorphism and the definition of `R𝟙^! ≅ 𝟭`) and the
naturality of the trace through the point Künneth isomorphism.

The Künneth step is still open. A proof would identify, for the proper maps `q`, `p₁`, `a` and the
isomorphism `π₁`, the compactly supported direct images with the ordinary ones, the projection maps
with the projection maps of the direct images and compact-support base change with the ordinary
base change map; the resulting statement only involves derived pullbacks, their monoidal structure
and the counits of `Lf^* ⊣ Rf_*`, and follows by transposing along `La^* ⊣ Ra_*` and
`Lp₁^* ⊣ Rp₁_*`.

The assembly is done in abstract lemmas over arbitrary categories, instantiated with
`transport_exact`; the instances of the coefficient category are chosen as in the generic lemmas on
the projection map, so that the kernel does not unfold the derived functors to compare them.
-/


@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

attribute [local instance] _root_.DerivedCategory.braidedCategory'

-- The generic lemmas on the projection map build the monoidal structure of `D(X_ét, Λ)` from the
-- symmetric structure of `ModuleCat Λ`; elaborating with the same instances keeps the kernel from
-- unfolding the derived functors to compare defeq instances.
attribute [local instance 10000] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

set_option hygiene false in
local notation "𝔰" => Spec (CommRingCat.of Ω)

set_option hygiene false in
local notation "π₁" => pullback.fst (𝟙 𝔰) (𝟙 𝔰)

set_option hygiene false in
local notation "π₂" => pullback.snd (𝟙 𝔰) (𝟙 𝔰)

set_option hygiene false in
local notation "Rι" => rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)

variable (a K L) in
/-- The comparison `L𝟙^* R𝟙_! Ra_! L ⊗ᴸ L𝟙^* Ra_! K ⟶ Ra_!(La^* Ra_! L ⊗ᴸ L𝟙^* K)` over the point:
the identifications `L𝟙^* ≅ 𝟭`, `R𝟙_! ≅ 𝟭`, the symmetry and the projection map of `a`. -/
noncomputable def pointProjectionMap :
    ((derivedTensor (ModuleCat.{u + 1} Λ) 𝔰).obj
        ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)))).obj
        ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ⟶
      (R(a)_![ModuleCat.{u + 1} Λ]).obj (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj
        ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))).obj
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)) :=
  ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
      ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.app _) ≫
    (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app _) ▷ _ ≫
  _ ◁ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app _ ≫
  (β_ _ _).hom ≫
  ((projectionMap (ModuleCat.{u + 1} Λ) a).app K).app _ ≫
  (R(a)_![ModuleCat.{u + 1} Λ]).map
    ((β_ _ _).hom ≫ _ ◁ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)

variable (a K L) in
/-- **The Künneth map and the Künneth formula for compact supports**: the Künneth map
`Ra_* K ⊠ Ra_* L ⟶ R(a × a)_*(K ⊠ L)`, pushed forward along `π₁ : s ×_s s ⟶ s` and read through
`Rπ₁_! R(a × a)_! ≅ Ra_! Rp₁_!`, the projection map of `p₁` and compact-support base change, is
the Künneth formula for compact supports of the point. -/
theorem map_kunnethMapOfSquares_comp_rightDerivedLowerShriekCompIso_eq :
    (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        (kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
          (pullback.snd a a) π₁ π₂ a a (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) K L) ≫
      (R(π₁)_![ModuleCat.{u + 1} Λ]).map ((Rι (prodMapStructure a)).inv.app _) ≫
      (rightDerivedLowerShriekCompIso Λ (prodMapStructure a) π₁).inv.app _ ≫
      (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst _ _ _)).hom.app _ ≫
      (rightDerivedLowerShriekCompIso Λ (pullback.fst a a) a).hom.app _ ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
            ((((derivedTensorBraiding _ (pullback a a)).app _).app _).inv ≫
              ((derivedTensor _ (pullback a a)).obj _).map (eqToHom (by rw [Category.comp_id])) ≫
              ((derivedTensor _ (pullback a a)).obj _).map
                ((leftDerivedUpperStarComp _ (pullback.fst a a) (𝟙 X)).hom.app K)) ≫
          inv (((projectionMap (ModuleCat.{u + 1} Λ) (pullback.fst a a)).app _).app _) ≫
          (rightDerivedLowerShriekBaseChangeNatIso Λ (IsPullback.of_hasPullback a a).flip).inv.app
            L ▷ _) =
    (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        ((L((π₁)^*[ModuleCat.{u + 1} Λ])).map ((Rι a).inv.app K) ▷ _ ≫
          _ ◁ (L((π₂)^*[ModuleCat.{u + 1} Λ])).map ((Rι a).inv.app L)) ≫
      (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        ((((derivedTensorBraiding _ (pullback (𝟙 𝔰) (𝟙 𝔰))).app _).app _).inv ≫
          ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj _).map
            (eqToHom (by rw [Category.comp_id])) ≫
          ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj _).map
            ((leftDerivedUpperStarComp _ π₁ (𝟙 𝔰)).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
      inv (((projectionMap (ModuleCat.{u + 1} Λ) π₁).app _).app _) ≫
      (rightDerivedLowerShriekBaseChangeNatIso Λ
        (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).inv.app _ ▷ _ ≫
      pointProjectionMap a K L := by
  sorry

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The counit of `Rf_! ⊣ Rf^!` at the unit, transported along `f = f'`. -/
private lemma map_eqToHom_comp_congrIso_inv_app_comp_counit {Y Z : Scheme.{u}} {f f' : Y ⟶ Z}
    [HasCompactification f] [HasCompactification f'] (h : f = f') :
    (R(f')_![ModuleCat.{u + 1} Λ]).map (eqToHom (dualizingComplex_eq_of_eq Λ h.symm)) ≫
      (rightDerivedLowerShriekCongrIso Λ h).inv.app (dualizingComplex Λ f) ≫
      (rightDerivedUpperShriekAdjunction Λ f).counit.app (𝟙_ _) =
    (rightDerivedUpperShriekAdjunction Λ f').counit.app (𝟙_ _) := by
  subst h
  simp [rightDerivedLowerShriekCongrIso]

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The comparison of right adjoints of `F ≅ A ⋙ B`, followed by the counit of the composite
adjunction, is the counit of `F` read through the isomorphism. -/
private lemma map_map_rightAdjointUniq_hom_app_comp_counit {𝒞 𝒟 ℰ : Type*} [Category* 𝒞]
    [Category* 𝒟] [Category* ℰ] {F : 𝒞 ⥤ ℰ} {H : ℰ ⥤ 𝒞} (adj : F ⊣ H) {A : 𝒞 ⥤ 𝒟}
    {B : 𝒟 ⥤ ℰ} {HA : 𝒟 ⥤ 𝒞} {HB : ℰ ⥤ 𝒟} (adjA : A ⊣ HA) (adjB : B ⊣ HB) (c : F ≅ A ⋙ B)
    (x : ℰ) :
    B.map (A.map (((adj.ofNatIsoLeft c).rightAdjointUniq (adjA.comp adjB)).hom.app x)) ≫
      B.map (adjA.counit.app (HB.obj x)) ≫ adjB.counit.app x =
    c.inv.app (H.obj x) ≫ adj.counit.app x := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit (adj.ofNatIsoLeft c) (adjA.comp adjB) x
  rw [Adjunction.comp_counit_app] at h
  exact h

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a) in
/-- The trace of `a` into `ω_s`, followed by the counit of `R𝟙_! ⊣ R𝟙^!`, is the counit of
`Ra_! ⊣ Ra^!` read through `R𝟙_! ≅ 𝟭`. -/
theorem map_lowerShriekDualizingComplexTrace_comp_counit :
    (R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map
        (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a)) ≫
      (rightDerivedUpperShriekAdjunction Λ (𝟙 𝔰)).counit.app (𝟙_ _) =
    (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)) ≫
      (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _) := by
  have h₁' : (R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map ((R(a)_![ModuleCat.{u + 1} Λ]).map
        ((((rightDerivedUpperShriekAdjunction Λ (a ≫ 𝟙 𝔰)).ofNatIsoLeft
          (rightDerivedLowerShriekCompIso Λ a (𝟙 𝔰))).rightAdjointUniq
          ((rightDerivedUpperShriekAdjunction Λ a).comp
            (rightDerivedUpperShriekAdjunction Λ (𝟙 𝔰)))).hom.app (𝟙_ _))) ≫
      (R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ a).counit.app (dualizingComplex Λ (𝟙 𝔰))) ≫
      (rightDerivedUpperShriekAdjunction Λ (𝟙 𝔰)).counit.app (𝟙_ _) =
      (rightDerivedLowerShriekCompIso Λ a (𝟙 𝔰)).inv.app (dualizingComplex Λ (a ≫ 𝟙 𝔰)) ≫
        (rightDerivedUpperShriekAdjunction Λ (a ≫ 𝟙 𝔰)).counit.app (𝟙_ _) :=
    by
      transport_exact map_map_rightAdjointUniq_hom_app_comp_counit
        (rightDerivedUpperShriekAdjunction Λ (a ≫ 𝟙 𝔰)) (rightDerivedUpperShriekAdjunction Λ a)
        (rightDerivedUpperShriekAdjunction Λ (𝟙 𝔰)) (rightDerivedLowerShriekCompIso Λ a (𝟙 𝔰))
        (𝟙_ (DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))))
  have h₂ : (rightDerivedLowerShriekCompIso Λ a (𝟙 𝔰)).inv.app (dualizingComplex Λ (a ≫ 𝟙 𝔰)) =
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ (a ≫ 𝟙 𝔰))) ≫
      (rightDerivedLowerShriekCongrIso Λ (Category.comp_id a)).inv.app
        (dualizingComplex Λ (a ≫ 𝟙 𝔰)) := by
    rw [← cancel_epi ((rightDerivedLowerShriekCompIso Λ a (𝟙 𝔰)).hom.app _),
      Iso.hom_inv_id_app, reassoc_of% (rightDerivedLowerShriekCompIso_id_right_hom_app Λ a _),
      Iso.hom_inv_id_app]
  have h₃ := (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.naturality
    ((R(a)_![ModuleCat.{u + 1} Λ]).map
      (eqToHom (dualizingComplex_eq_of_eq Λ (Category.comp_id a).symm)))
  simp only [lowerShriekDualizingComplexTrace, rightDerivedUpperShriekDualizingComplexIso,
    Functor.map_comp, Category.assoc, Iso.app_inv, Iso.symm_inv]
  rw [h₁', h₂, Category.assoc, reassoc_of% h₃]
  congr 1
  exact map_eqToHom_comp_congrIso_inv_app_comp_counit (Category.comp_id a)

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- Moving an equation `r ≫ ε = t ≫ e` through a functor isomorphic to the identity. -/
private lemma map_comp_hom_app_comp_eq {𝒞 : Type*} [Category* 𝒞] (F : 𝒞 ⥤ 𝒞) (idF : F ≅ 𝟭 𝒞)
    {B Bx T₀ U : 𝒞} (r : Bx ⟶ B) (ε : B ⟶ U) (t : Bx ⟶ T₀) (e : T₀ ⟶ U)
    (h : r ≫ ε = t ≫ e) :
    (F.map r ≫ idF.hom.app B) ≫ ε = (F.map t ≫ F.map e) ≫ idF.hom.app U := by
  have n₁ := idF.hom.naturality r
  have n₂ := idF.hom.naturality (t ≫ e)
  simp only [Functor.id_map, Functor.map_comp, Category.assoc] at n₁ n₂ ⊢
  rw [reassoc_of% n₁, n₂, h]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a) in
/-- The counit of `Ra_! ⊣ Ra^!` read through `L𝟙^* R𝟙_! ≅ 𝟭` is the trace of `a` followed by the
counit of `R𝟙_! ⊣ R𝟙^!`, read through `L𝟙^* Λ ≅ Λ`. -/
theorem map_rightDerivedLowerShriekIdIso_comp_counit :
    ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a))) ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a))) ≫
      (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _) =
    ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map ((R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map
        (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a))) ≫
      (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ (𝟙 𝔰)).counit.app (𝟙_ _))) ≫
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰)).hom := by
  rw [leftDerivedUpperStarUnitIso_id_hom]
  exact map_comp_hom_app_comp_eq _ (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰) _ _ _ _
    (map_lowerShriekDualizingComplexTrace_comp_counit a).symm

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The trace step over abstract braided categories: the projection map followed by the counit is
the counit followed by the unitors, by the naturality and the right unitality of the projection
map. -/
private lemma whiskerRight_comp_projectionMap_comp_map_eq {𝒞 𝒳 : Type*} [Category* 𝒞]
    [Category* 𝒳] [MonoidalCategory 𝒞] [MonoidalCategory 𝒳] [BraidedCategory 𝒞]
    [BraidedCategory 𝒳] {Ra : 𝒳 ⥤ 𝒞} {Fa : 𝒞 ⥤ 𝒳}
    (π : ∀ (K : 𝒳) (N : 𝒞), Ra.obj K ⊗ N ⟶ Ra.obj (K ⊗ Fa.obj N))
    {K J : 𝒳} {B P Q T : 𝒞} (p : P ⟶ B) (q : Q ⟶ Ra.obj K) (j : K ⟶ J) (j' : J ⟶ K)
    (ε : B ⟶ 𝟙_ 𝒞) (unitA : Fa.obj (𝟙_ 𝒞) ≅ 𝟙_ 𝒳) (w : P ⟶ T) (v : T ⟶ 𝟙_ 𝒞)
    (hj : j ≫ j' = 𝟙 K) (hw : p ≫ ε = w ≫ v)
    (hπ : Ra.obj K ◁ ε ≫ π K (𝟙_ 𝒞) = π K B ≫ Ra.map (K ◁ Fa.map ε))
    (hunit : π K (𝟙_ 𝒞) ≫ Ra.map (K ◁ unitA.hom ≫ (ρ_ K).hom) = (ρ_ (Ra.obj K)).hom)
    (L₀ : P ⊗ Q ⟶ Ra.obj (Fa.obj B ⊗ J)) (M₀ : Ra.obj (Fa.obj B ⊗ J) ⟶ Ra.obj K)
    (R₀ : P ⊗ Q ⟶ Ra.obj K)
    (hL : L₀ = p ▷ Q ≫ B ◁ q ≫ (β_ B (Ra.obj K)).hom ≫ π K B ≫
        Ra.map ((β_ K (Fa.obj B)).hom ≫ Fa.obj B ◁ j))
    (hM : M₀ = Ra.map (Fa.map ε ▷ J ≫ unitA.hom ▷ J ≫ (λ_ J).hom ≫ j'))
    (hR : R₀ = w ▷ Q ≫ v ▷ Q ≫ (λ_ Q).hom ≫ q) :
    L₀ ≫ M₀ = R₀ := by
  subst hL hM hR
  have inner : (β_ K (Fa.obj B)).hom ≫ Fa.obj B ◁ j ≫ Fa.map ε ▷ J ≫ unitA.hom ▷ J ≫
      (λ_ J).hom ≫ j' = K ◁ Fa.map ε ≫ K ◁ unitA.hom ≫ (ρ_ K).hom := by
    rw [whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc, hj,
      Category.comp_id, ← BraidedCategory.braiding_naturality_right_assoc,
      ← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]
  simp only [Category.assoc, ← Ra.map_comp]
  rw [inner, Ra.map_comp, ← reassoc_of% hπ, hunit, ← comp_whiskerRight_assoc, ← hw,
    comp_whiskerRight, Category.assoc, ← BraidedCategory.braiding_naturality_left_assoc,
    braiding_rightUnitor, whisker_exchange_assoc, leftUnitor_naturality]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
/-- **The trace and the Künneth formula for compact supports of the point**: the comparison
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointProjectionMap` at `(K, ω_X)`, followed
by the counit `La^* Ra_! ω_X ⟶ La^* Λ` and the unitors, is the trace `Ra_! ω_X ⟶ ω_s` followed by
the counit of `R𝟙_! ⊣ R𝟙^!` and the unitors. -/
theorem pointProjectionMap_comp_map_counit :
    pointProjectionMap a K (dualizingComplex Λ a) ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _)) ▷ _ ≫
          ((derivedTensor _ X).map (leftDerivedUpperStarUnitIso _ a).hom).app _ ≫
          (derivedTensorLeftUnitor _ _ _).hom ≫ (leftDerivedUpperStarId _ X).hom.app K) =
    ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
          ((R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map
            (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a))) ≫
        (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekAdjunction Λ (𝟙 𝔰)).counit.app (𝟙_ _))) ▷ _ ≫
      ((derivedTensor _ 𝔰).map (leftDerivedUpperStarUnitIso _ (𝟙 𝔰)).hom).app _ ≫
      (derivedTensorLeftUnitor _ _ _).hom ≫
      (leftDerivedUpperStarId _ 𝔰).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) := by
  have hπ : (R(a)_![ModuleCat.{u + 1} Λ]).obj K ◁
        (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _) ≫
        ((projectionMap (ModuleCat.{u + 1} Λ) a).app K).app (𝟙_ _) =
      ((projectionMap (ModuleCat.{u + 1} Λ) a).app K).app _ ≫ (R(a)_![ModuleCat.{u + 1} Λ]).map
        (K ◁ (L((a)^*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _))) := by
    transport_exact projectionMap_app_app_naturality_right a K
      ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _))
  refine whiskerRight_comp_projectionMap_comp_map_eq
    (Ra := R(a)_![ModuleCat.{u + 1} Λ]) (Fa := L((a)^*[ModuleCat.{u + 1} Λ])) (K := K)
    (J := (L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)
    (B := (R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a))
    (P := (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).obj
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a))))
    (Q := (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (T := (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _))
    (fun K N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) a).app K).app N)
    ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a))) ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)))
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app K)
    ((rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _))
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a)
    ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map ((R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map
        (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a))) ≫
      (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekAdjunction Λ (𝟙 𝔰)).counit.app (𝟙_ _)))
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (𝟙 𝔰)).hom
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv_hom_id_app K)
    (map_rightDerivedLowerShriekIdIso_comp_counit a)
    ?_ (projectionMap_rightUnitality (ModuleCat.{u + 1} Λ) a K)
    _ _ _ ?_ ?_ ?_
  · transport_exact hπ
  · unfold pointProjectionMap
    heq_congr
  · heq_congr
  · heq_congr

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The transpose of a morphism followed by the transpose of a composite along an adjunction, moved
through natural transformations. -/
private lemma map_comp_map_comp_homEquiv_comp_counit {𝒞 𝒟 𝒜 𝒳 : Type*} [Category* 𝒞]
    [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] {Lπ : 𝒟 ⥤ 𝒞} {Rπ : 𝒞 ⥤ 𝒟} (adj : Lπ ⊣ Rπ)
    {Rq Rq' : 𝒜 ⥤ 𝒟} (ι : Rq ⟶ Rq') {Rh Rh' : 𝒜 ⥤ 𝒞} (c₁ : Rq' ⋙ Lπ ⟶ Rh) (c₂ : Rh ⟶ Rh')
    {Ra : 𝒳 ⥤ 𝒞} {Rp : 𝒜 ⥤ 𝒳} (c₃ : Rh' ⟶ Rp ⋙ Ra) {Gp : 𝒳 ⥤ 𝒜} (adjp : Rp ⊣ Gp)
    {S : 𝒟} {B : 𝒜} {M : 𝒳} (ρ : S ⟶ Rq.obj B) (f : B ⟶ Gp.obj M) :
    Lπ.map (ρ ≫ Rq.map f ≫ adj.homEquiv _ _ (Lπ.map (ι.app _) ≫ c₁.app _ ≫ c₂.app _ ≫
        c₃.app _ ≫ Ra.map (adjp.counit.app M))) ≫ adj.counit.app _ =
      Lπ.map ρ ≫ Lπ.map (ι.app B) ≫ c₁.app B ≫ c₂.app B ≫ c₃.app B ≫
        Ra.map (Rp.map f ≫ adjp.counit.app M) := by
  have h₂ : Lπ.map (Rq'.map f) ≫ c₁.app _ = c₁.app _ ≫ Rh.map f := c₁.naturality f
  have h₄ : Rh'.map f ≫ c₃.app _ = c₃.app _ ≫ Ra.map (Rp.map f) := c₃.naturality f
  have hE : ∀ (Φ : Lπ.obj (Rq.obj (Gp.obj M)) ⟶ Ra.obj ((𝟭 𝒳).obj M)),
      Lπ.map (adj.homEquiv _ _ Φ) ≫ adj.counit.app (Ra.obj ((𝟭 𝒳).obj M)) = Φ := fun Φ ↦
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hE,
    ← Lπ.map_comp_assoc (Rq.map f), ι.naturality, Lπ.map_comp_assoc, reassoc_of% h₂,
    c₂.naturality_assoc, reassoc_of% h₄, Ra.map_comp]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
/-- The exceptional pushforward map, transposed along `Rπ₁_! ⊣ Rπ₁^!` after a morphism into
`R(a × a)_* Rp₁^! K`. -/
theorem map_comp_exceptionalPushforwardMap_comp_counit
    {S : DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {B : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ρ : S ⟶ (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).obj B)
    (f : B ⟶ (R(pullback.fst a a)^![Λ]).obj K) :
    (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        (ρ ≫ (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map f ≫
          exceptionalPushforwardMap a K) ≫
      (rightDerivedUpperShriekAdjunction Λ π₁).counit.app _ =
    (R(π₁)_![ModuleCat.{u + 1} Λ]).map ρ ≫
      (R(π₁)_![ModuleCat.{u + 1} Λ]).map ((Rι (prodMapStructure a)).inv.app _) ≫
      (rightDerivedLowerShriekCompIso Λ (prodMapStructure a) π₁).inv.app _ ≫
      (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst _ _ _)).hom.app _ ≫
      (rightDerivedLowerShriekCompIso Λ (pullback.fst a a) a).hom.app _ ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map f ≫
          (rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).counit.app K) := by
  unfold exceptionalPushforwardMap
  transport_exact map_comp_map_comp_homEquiv_comp_counit
    (rightDerivedUpperShriekAdjunction Λ π₁) (Rι (prodMapStructure a)).inv
    (rightDerivedLowerShriekCompIso Λ (prodMapStructure a) π₁).inv
    (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst (pullback.fst a a ≫ a)
      (pullback.snd a a ≫ a) (by simp))).hom
    (rightDerivedLowerShriekCompIso Λ (pullback.fst a a) a).hom
    (rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)) ρ f

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- Moving a morphism `g` of the second factor through the symmetry, the inverse of a natural
projection map and a natural base change map. -/
private lemma map_whiskerLeft_comp_inv_comp_whiskerRight {𝒞 𝒟 : Type*} [Category* 𝒞]
    [Category* 𝒟] [MonoidalCategory 𝒞] [MonoidalCategory 𝒟] {F : 𝒞 ⥤ 𝒟} {Lπ : 𝒟 ⥤ 𝒞}
    (π : ∀ (M : 𝒟) (N : 𝒞), Lπ.obj M ⊗ N ⟶ Lπ.obj (M ⊗ F.obj N)) [∀ M N, IsIso (π M N)]
    {A₀ A₁ B B' : 𝒟} {N : 𝒞} (g : B ⟶ B') (β : B ⊗ A₀ ≅ A₀ ⊗ B)
    (β' : B' ⊗ A₀ ≅ A₀ ⊗ B') (e₁ : A₀ ⟶ A₁) (e₂ : A₁ ⟶ F.obj N) {U U' : 𝒞}
    (ex : Lπ.obj B ⟶ U) (ex' : Lπ.obj B' ⟶ U') (z : U ⟶ U')
    (hβ : g ▷ A₀ ≫ β'.hom = β.hom ≫ A₀ ◁ g)
    (hπ : Lπ.map g ▷ N ≫ π B' N = π B N ≫ Lπ.map (g ▷ F.obj N))
    (hex : Lπ.map g ≫ ex' = ex ≫ z) :
    Lπ.map (A₀ ◁ g) ≫ Lπ.map (β'.inv ≫ B' ◁ e₁ ≫ B' ◁ e₂) ≫ inv (π B' N) ≫ ex' ▷ N =
      Lπ.map (β.inv ≫ B ◁ e₁ ≫ B ◁ e₂) ≫ inv (π B N) ≫ (ex ≫ z) ▷ N := by
  have h' : Lπ.map (g ▷ F.obj N) ≫ inv (π B' N) = inv (π B N) ≫ Lπ.map g ▷ N := by
    rw [IsIso.eq_inv_comp, ← reassoc_of% hπ, IsIso.hom_inv_id, Category.comp_id]
  have hβ' : A₀ ◁ g ≫ β'.inv = β.inv ≫ g ▷ A₀ := by
    rw [Iso.comp_inv_eq, Category.assoc, hβ, Iso.inv_hom_id_assoc]
  rw [← Lπ.map_comp_assoc, reassoc_of% hβ', ← whisker_exchange_assoc, ← whisker_exchange,
    Functor.map_comp_assoc, Functor.map_comp_assoc, Functor.map_comp_assoc, Functor.map_comp_assoc,
    reassoc_of% h', ← comp_whiskerRight, hex, Functor.map_comp_assoc]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
/-- The trace of `a`, read in the second factor of the external product over the point, moves
through the transpose of the exceptional Künneth isomorphism of the point. -/
theorem map_whiskerLeft_lowerShriekDualizingComplexTrace_comp :
    (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        ((L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
          (L((π₂)^*[ModuleCat.{u + 1} Λ])).map
          (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a))) ≫
      (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        ((((derivedTensorBraiding _ (pullback (𝟙 𝔰) (𝟙 𝔰))).app _).app _).inv ≫
          ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj _).map
            (eqToHom (by rw [Category.comp_id])) ≫
          ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj _).map
            ((leftDerivedUpperStarComp _ π₁ (𝟙 𝔰)).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
      inv (((projectionMap (ModuleCat.{u + 1} Λ) π₁).app _).app _) ≫
      (rightDerivedLowerShriekBaseChangeNatIso Λ
        (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).inv.app (dualizingComplex Λ (𝟙 𝔰)) ▷ _ =
    (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        ((((derivedTensorBraiding _ (pullback (𝟙 𝔰) (𝟙 𝔰))).app _).app _).inv ≫
          ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj _).map
            (eqToHom (by rw [Category.comp_id])) ≫
          ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj _).map
            ((leftDerivedUpperStarComp _ π₁ (𝟙 𝔰)).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
      inv (((projectionMap (ModuleCat.{u + 1} Λ) π₁).app _).app _) ≫
      ((rightDerivedLowerShriekBaseChangeNatIso Λ
          (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).inv.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)) ≫
        (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map ((R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map
          (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a)))) ▷ _ := by
  transport_exact map_whiskerLeft_comp_inv_comp_whiskerRight
    (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) π₁).app M).app N)
    ((L((π₂)^*[ModuleCat.{u + 1} Λ])).map
      (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a)))
    (derivedTensorBraidingIso _ _ _ _) (derivedTensorBraidingIso _ _ _ _)
    (eqToHom (show (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
      (L((π₁ ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) by
        rw [Category.comp_id]))
    ((leftDerivedUpperStarComp _ π₁ (𝟙 𝔰)).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    ((rightDerivedLowerShriekBaseChangeNatIso Λ
      (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).inv.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)))
    ((rightDerivedLowerShriekBaseChangeNatIso Λ
      (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).inv.app (dualizingComplex Λ (𝟙 𝔰)))
    ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map ((R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map
      (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a))))
    (derivedTensorBraidingIso_hom_naturality_left _ _)
    (projectionMap_app_app_naturality_left _ _ _)
    ((rightDerivedLowerShriekBaseChangeNatIso Λ
      (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).inv.naturality
        (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a)))

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- Splitting the second factor of `i ▷ F B ≫ A' ◁ F t` along `t = t₁ ≫ t₂`. -/
private lemma whiskerRight_comp_whiskerLeft_map_eq {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    [MonoidalCategory 𝒟] (F : 𝒞 ⥤ 𝒟) {A A' : 𝒟} {B B' B'' : 𝒞} (i : A ⟶ A') (t₁ : B ⟶ B')
    (t₂ : B' ⟶ B'') {t : B ⟶ B''} (ht : t = t₁ ≫ t₂) :
    i ▷ F.obj B ≫ A' ◁ F.map t = (i ▷ F.obj B ≫ A' ◁ F.map t₁) ≫ A' ◁ F.map t₂ := by
  rw [ht, Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K) in
/-- The trace `τ_a : Ra_* ω_X ⟶ ω_s` in the second factor of the external product over the point
is `Ra_* ≅ Ra_!` followed by the trace along the lower shriek. -/
theorem whiskerRight_comp_whiskerLeft_dualizingComplexTrace :
    (L((π₁)^*[ModuleCat.{u + 1} Λ])).map ((Rι a).inv.app K) ▷
        (L((π₂)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) ≫
      (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
        (L((π₂)^*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a)) =
    ((L((π₁)^*[ModuleCat.{u + 1} Λ])).map ((Rι a).inv.app K) ▷ _ ≫
        _ ◁ (L((π₂)^*[ModuleCat.{u + 1} Λ])).map ((Rι a).inv.app (dualizingComplex Λ a))) ≫
      (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
        (L((π₂)^*[ModuleCat.{u + 1} Λ])).map
          (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a)) := by
  have h : dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a) =
      (Rι a).inv.app _ ≫ lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a) := by
    cast_proofs dualizingComplexTrace_eq_lowerShriekDualizingComplexTrace Λ a (𝟙 _)
      (Category.comp_id a)
  exact whiskerRight_comp_whiskerLeft_map_eq _ _ _ _ h

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The assembly of the exceptional Künneth trace compatibility: both sides are compared after
transposing along an adjunction `Lπ ⊣ Rπ`. -/
private lemma comp_comp_eq_of_comp_counit {𝒞 𝒟 𝒳 : Type*} [Category* 𝒞] [Category* 𝒟]
    [Category* 𝒳] [MonoidalCategory 𝒞] [MonoidalCategory 𝒳] {Lπ : 𝒟 ⥤ 𝒞} {Rπ : 𝒞 ⥤ 𝒟}
    (adj : Lπ ⊣ Rπ) (Ra : 𝒳 ⥤ 𝒞) {S Q Qx S₁ S₂ S₃ : 𝒟} {Kx : 𝒳}
    (ρ : S ⟶ Q) (αX : Q ⟶ Qx) (E : Qx ⟶ Rπ.obj (Ra.obj Kx))
    (r₁ : S ⟶ S₁) (r₂ : S₁ ⟶ S₃) (r₀ : S ⟶ S₂) (g : S₂ ⟶ S₃) (αs : S₃ ⟶ Rπ.obj (Ra.obj Kx))
    {C₁ C₂ C₃ : 𝒞} {X₀ X₁ Y₁ Y₂ Y₃ Mx Z₁ Z₂ : 𝒳}
    (θ₁ : Lπ.obj Q ⟶ C₁) (θ₂ : C₁ ⟶ C₂) (θ₃ : C₂ ⟶ C₃) (θ₄ : C₃ ⟶ Ra.obj X₀)
    (d : X₀ ⟶ Kx) (x₁ : X₀ ⟶ X₁) (x₂ : X₁ ⟶ Y₁ ⊗ Mx) (x₃ : Y₁ ⟶ Y₂) (x₄ : Y₂ ⟶ Y₃)
    (ux₁ : Y₃ ⊗ Mx ⟶ Z₁) (ux₂ : Z₁ ⟶ Z₂) (ux₃ : Z₂ ⟶ Kx)
    {D₁ D₁' T₁ T₁' T₂ M W₁ W₂ : 𝒞} {B₁ B₂ : 𝒟}
    (y : S₂ ⟶ B₁) (ip : Lπ.obj B₁ ⟶ D₁ ⊗ M) (e : D₁ ⟶ T₁) (Ψ : T₁ ⊗ M ⟶ Ra.obj (Y₂ ⊗ Mx))
    (y' : S₃ ⟶ B₂) (ip' : Lπ.obj B₂ ⟶ D₁' ⊗ M) (e' : D₁' ⟶ T₁') (z : T₁ ⟶ T₁')
    (v : T₁' ⟶ T₂) (u₁ : T₂ ⊗ M ⟶ W₁) (u₂ : W₁ ⟶ W₂) (u₃ : W₂ ⟶ Ra.obj Kx)
    (hS : Lπ.map (ρ ≫ αX ≫ E) ≫ adj.counit.app _ =
      Lπ.map ρ ≫ θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ Ra.map d)
    (hD : d = x₁ ≫ x₂ ≫ (x₃ ≫ x₄) ▷ Mx ≫ ux₁ ≫ ux₂ ≫ ux₃)
    (hK : Lπ.map ρ ≫ θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ Ra.map (x₁ ≫ x₂ ≫ x₃ ▷ Mx) =
      Lπ.map r₀ ≫ Lπ.map y ≫ ip ≫ e ▷ M ≫ Ψ)
    (hT : Ψ ≫ Ra.map (x₄ ▷ Mx ≫ ux₁ ≫ ux₂ ≫ ux₃) = (z ≫ v) ▷ M ≫ u₁ ≫ u₂ ≫ u₃)
    (hR : Lπ.map αs ≫ adj.counit.app _ = Lπ.map y' ≫ ip' ≫ (e' ≫ v) ▷ M ≫ u₁ ≫ u₂ ≫ u₃)
    (hG : Lπ.map g ≫ Lπ.map y' ≫ ip' ≫ e' ▷ M = Lπ.map y ≫ ip ≫ (e ≫ z) ▷ M)
    (hr : r₁ ≫ r₂ = r₀ ≫ g) :
    ρ ≫ αX ≫ E = r₁ ≫ r₂ ≫ αs := by
  apply (adj.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit]
  rw [hS, hD, ← Category.assoc r₁, hr, Category.assoc, Lπ.map_comp, Lπ.map_comp,
    Category.assoc, Category.assoc, hR]
  have hL : Ra.map (x₁ ≫ x₂ ≫ (x₃ ≫ x₄) ▷ Mx ≫ ux₁ ≫ ux₂ ≫ ux₃) =
      Ra.map (x₁ ≫ x₂ ≫ x₃ ▷ Mx) ≫ Ra.map (x₄ ▷ Mx ≫ ux₁ ≫ ux₂ ≫ ux₃) := by
    simp only [← Functor.map_comp, Category.assoc, comp_whiskerRight]
  rw [hL, reassoc_of% hK, hT, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, reassoc_of% hG, comp_whiskerRight, Category.assoc]

variable (a K) in
/-- **The exceptional Künneth isomorphism and proper pushforward to the point**: the Künneth map
`Ra_* K ⊠ Ra_* ω_X ⟶ R(a × a)_* (K ⊠ ω_X)`, followed by `R(a × a)_*` of the inverse of the
exceptional Künneth isomorphism `Rp₁^! K ≅ K ⊠ ω_X` and the exceptional pushforward map, is
`Ra_* K ≅ Ra_! K` on the first factor and the trace `τ_a : Ra_* ω_X ⟶ ω_s` on the second,
followed by the inverse of the exceptional Künneth isomorphism of the point. -/
theorem kunnethMapOfSquares_comp_map_inv_comp_exceptionalPushforwardMap :
    kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
        (pullback.snd a a) (pullback.fst (𝟙 𝔰) (𝟙 𝔰)) (pullback.snd (𝟙 𝔰) (𝟙 𝔰)) a a
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) K (dualizingComplex Λ a) ≫
      (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map
        (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv ≫
      exceptionalPushforwardMap a K =
    (L((pullback.fst (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map ((Rι a).inv.app K) ▷ _ ≫
      _ ◁ (L((pullback.snd (𝟙 𝔰) (𝟙 𝔰))^*[ModuleCat.{u + 1} Λ])).map
          (dualizingComplexTrace Λ a (𝟙 _) (Category.comp_id a)) ≫
      (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰)
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).inv := by
  refine comp_comp_eq_of_comp_counit (rightDerivedUpperShriekAdjunction Λ π₁)
    (R(a)_![ModuleCat.{u + 1} Λ]) _ _ _ _ _
    (r₀ := (L((π₁)^*[ModuleCat.{u + 1} Λ])).map ((Rι a).inv.app K) ▷
        (L((π₂)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a)) ≫
      (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
        (L((π₂)^*[ModuleCat.{u + 1} Λ])).map ((Rι a).inv.app (dualizingComplex Λ a)))
    (g := (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
        (L((π₂)^*[ModuleCat.{u + 1} Λ])).map
          (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a)))
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (y := (((derivedTensorBraiding _ (pullback (𝟙 𝔰) (𝟙 𝔰))).app
          ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)))).app
          ((L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).inv ≫
      ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj
          ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)))).map
        (eqToHom (show (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
          (L((π₁ ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) by
            rw [Category.comp_id])) ≫
      ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj
          ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)))).map
        ((leftDerivedUpperStarComp _ π₁ (𝟙 𝔰)).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))
    (ip := inv (((projectionMap (ModuleCat.{u + 1} Λ) π₁).app
      ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)))).app
      ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))
    (e := (rightDerivedLowerShriekBaseChangeNatIso Λ
      (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).inv.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj (dualizingComplex Λ a)))
    (Ψ := pointProjectionMap a K (dualizingComplex Λ a))
    (y' := (((derivedTensorBraiding _ (pullback (𝟙 𝔰) (𝟙 𝔰))).app
          ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))).app
          ((L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).inv ≫
      ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj
          ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))).map
        (eqToHom (show (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
          (L((π₁ ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) by
            rw [Category.comp_id])) ≫
      ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj
          ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))).map
        ((leftDerivedUpperStarComp _ π₁ (𝟙 𝔰)).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))
    (ip' := inv (((projectionMap (ModuleCat.{u + 1} Λ) π₁).app
      ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))).app
      ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))
    (e' := (rightDerivedLowerShriekBaseChangeNatIso Λ
      (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).inv.app (dualizingComplex Λ (𝟙 𝔰)))
    (z := (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map ((R(𝟙 𝔰)_![ModuleCat.{u + 1} Λ]).map
      (lowerShriekDualizingComplexTrace Λ a (𝟙 𝔰) (Category.comp_id a))))
    (v := (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
      ((rightDerivedUpperShriekAdjunction Λ (𝟙 𝔰)).counit.app (𝟙_ _)))
    (u₁ := ((derivedTensor _ 𝔰).map (leftDerivedUpperStarUnitIso _ (𝟙 𝔰)).hom).app
      ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))
    (u₂ := (derivedTensorLeftUnitor _ _
      ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).hom)
    (u₃ := (leftDerivedUpperStarId _ 𝔰).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (map_comp_exceptionalPushforwardMap_comp_counit a K _ _)
    (map_rightDerivedUpperShriekPullbackFstIso_inv_comp_counit_eq Λ a a K) ?_ ?_ ?_ ?_ ?_
  · have h := map_kunnethMapOfSquares_comp_rightDerivedLowerShriekCompIso_eq a K
      (dualizingComplex Λ a)
    dsimp only [Functor.flip_obj_obj, Functor.id_obj] at h ⊢
    transport_exact h
  · transport_exact pointProjectionMap_comp_map_counit a K
  · transport_exact map_rightDerivedUpperShriekPullbackFstIso_inv_comp_counit_eq Λ (𝟙 𝔰) (𝟙 𝔰)
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
  · transport_exact map_whiskerLeft_lowerShriekDualizingComplexTrace_comp a K
  · transport_exact whiskerRight_comp_whiskerLeft_dualizingComplexTrace a K

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
