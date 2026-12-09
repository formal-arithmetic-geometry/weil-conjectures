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
import WeilConjectures.AlgebraicGeometry.ProperRelativeKunnethSupports
import WeilConjectures.AlgebraicGeometry.ProperShriekCompSupports
import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry
import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeIsoMate
import WeilConjectures.SixFunctors.Etale.Derived.ProjectionFormulaCoherence
import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethMapPushforwardPoint
import WeilConjectures.Tactic.ExactModProofs
import WeilConjectures.Tactic.HEqCongr
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.Tactic.TransportModProofs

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

The Künneth step identifies, for the proper maps `q`, `p₁`, `a` and `π₁`, the compactly supported
direct images with the ordinary ones: the composition isomorphisms, the projection maps and
compact-support base change become those of the direct images
(`AlgebraicGeometry.Etale.properShriekComp_comp_forgetSupports`,
`AlgebraicGeometry.Etale.projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar`,
`AlgebraicGeometry.Etale.rightDerivedLowerShriekBaseChangeMap_app_comp_`
`isoRightDerivedLowerStar_hom_app`),
and the compact-support Künneth isomorphism of `X ×_s X` becomes the Künneth map
(`AlgebraicGeometry.Etale.properRelativeKunneth_comp_forgetSupports`). What remains is the
statement for direct images,
`AlgebraicGeometry.Etale.CohomologicalCorrespondence.map_kunnethMapOfSquares_comp_`
`rightDerivedLowerStarCompIsoOfComp_eq`.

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

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The composition isomorphism `R(q ≫ π₁)_! ≅ Rq_! ⋙ Rπ₁_!` of `q = a × a` through the
forget-supports isomorphisms. -/
private lemma compIso_inv_app_comp_isoRightDerivedLowerStar_hom_app
    (E : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekCompIso Λ (prodMapStructure a) π₁).inv.app E ≫
      (Rι (prodMapStructure a ≫ π₁)).hom.app E =
    (R(π₁)_![ModuleCat.{u + 1} Λ]).map ((Rι (prodMapStructure a)).hom.app E) ≫
      (Rι π₁).hom.app _ ≫
      (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) (prodMapStructure a) π₁ _
        rfl).hom.app E := by
  have h := properShriekComp_comp_forgetSupports Λ (prodMapStructure a) π₁ _ rfl E
  simp only [properRouteCompIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    rightDerivedLowerShriekCongrIso_hom_app_self, Category.comp_id] at h
  transport_exact h

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K L) in
/-- The compact-support Künneth isomorphism of `X ×_s X`: the congruence and composition
isomorphisms of the lower shriek, the inverse projection formula of `p₁`, compact-support base
change, the symmetry, the inverse projection formula of `a` and the symmetry. -/
private lemma properSupportedKunnethRoute_prodMapStructure_hom :
    (properSupportedKunnethRoute Λ (IsPullback.of_hasPullback a a).flip (prodMapStructure a ≫ π₁)
      (pullback.lift_fst _ _ _).symm L ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).hom =
    (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst _ _ _)).hom.app _ ≫
      (rightDerivedLowerShriekCompIso Λ (pullback.fst a a) a).hom.app _ ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        (inv (((projectionMap (ModuleCat.{u + 1} Λ) (pullback.fst a a)).app _).app _) ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) X).map ((rightDerivedLowerShriekBaseChangeNatIso Λ
            (IsPullback.of_hasPullback a a).flip).inv.app L)).app _ ≫
          (supportedTensorSwapIso (ModuleCat.{u + 1} Λ) X _ _).hom) ≫
      inv (((projectionMap (ModuleCat.{u + 1} Λ) a).app _).app _) ≫
      (supportedTensorSwapIso (ModuleCat.{u + 1} Λ) _ _ _).hom := by
  have h := properSupportedKunnethRoute_hom_eq Λ (IsPullback.of_hasPullback a a).flip
    (prodMapStructure a ≫ π₁) (pullback.lift_fst _ _ _).symm L
    ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)
  rw [rightDerivedLowerShriekCongrIso_inv] at h
  transport_exact h

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- `L𝟙^*` of `R𝟙_! ≅ 𝟭` followed by `L𝟙^* ≅ 𝟭` is `R𝟙_! ≅ R𝟙_*` followed by the counit of
`L𝟙^* ⊣ R𝟙_*`. -/
private lemma map_rightDerivedLowerShriekIdIso_hom_app_comp
    (Z : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map ((rightDerivedLowerShriekIdIso _ 𝔰).hom.app Z) ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app Z =
    (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map ((Rι (𝟙 𝔰)).hom.app Z) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 𝔰)).counit.app Z := by
  -- the hom-level unfolding times out in the kernel, the iso-level one does not
  have e : rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰 =
      Rι (𝟙 𝔰) ≪≫ rightDerivedLowerStarIdNatIso Λ 𝔰 := rfl
  rw [e, Iso.trans_hom, NatTrans.comp_app, derivedUpperStarLowerStarAdjunction_id_counit_app,
    Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.naturality _)

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K L) in
/-- The compact-support Künneth isomorphism of `X ×_s X` through the forget-supports
isomorphisms is the Künneth map. -/
private lemma properSupportedKunnethRoute_prodMapStructure_inv_comp :
    (properSupportedKunnethRoute Λ (IsPullback.of_hasPullback a a).flip (prodMapStructure a ≫ π₁)
      (pullback.lift_fst _ _ _).symm L ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).inv ≫
      (Rι (prodMapStructure a ≫ π₁)).hom.app _ =
    ((derivedTensor (ModuleCat.{u + 1} Λ) 𝔰).map ((Rι a).hom.app L)).app _ ≫
      ((derivedTensor (ModuleCat.{u + 1} Λ) 𝔰).obj _).map
        ((Rι a).hom.app ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
      kunnethMap (ModuleCat.{u + 1} Λ) (pullback.snd a a) (pullback.fst a a) a a
        (prodMapStructure a ≫ π₁) (by simp) (by simp) L
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  have h := properRelativeKunneth_comp_forgetSupports Λ (IsPullback.of_hasPullback a a).flip
    (prodMapStructure a ≫ π₁) (pullback.lift_fst _ _ _).symm L
    ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)
  rw [properKunnethInput_hom, Category.assoc] at h
  transport_mod_proofs h

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K L) in
/-- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.`
`properSupportedKunnethRoute_prodMapStructure_inv_comp`
with whiskerings. -/
private lemma properSupportedKunnethRoute_prodMapStructure_inv_comp' :
    (properSupportedKunnethRoute Λ (IsPullback.of_hasPullback a a).flip (prodMapStructure a ≫ π₁)
      (pullback.lift_fst _ _ _).symm L ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).inv ≫
      (Rι (prodMapStructure a ≫ π₁)).hom.app _ =
    (Rι a).hom.app L ▷ _ ≫ _ ◁ (Rι a).hom.app ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      kunnethMap (ModuleCat.{u + 1} Λ) (pullback.snd a a) (pullback.fst a a) a a
        (prodMapStructure a ≫ π₁) (by simp) (by simp) L
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  have h := properSupportedKunnethRoute_prodMapStructure_inv_comp a K L
  rw [derivedTensor_map_app, derivedTensor_obj_map] at h
  exact h

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
private lemma projectionMap_comp_isoRightDerivedLowerStar_hom_app_aux
    (E : DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((projectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N ≫
      (Rι π₁).hom.app (((derivedTensor (ModuleCat.{u + 1} Λ) (pullback (𝟙 𝔰) (𝟙 𝔰))).obj E).obj
        ((L((π₁)^*[ModuleCat.{u + 1} Λ])).obj N)) =
    ((derivedTensor (ModuleCat.{u + 1} Λ) 𝔰).map ((Rι π₁).hom.app E)).app N ≫
      ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N := by
  have h := projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
    (ModuleCat.{u + 1} Λ) π₁ E N
  transport_mod_proofs h

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The projection map of `π₁` through `Rπ₁_! ≅ Rπ₁_*`, with whiskerings. -/
private lemma projectionMap_comp_isoRightDerivedLowerStar_hom_app
    (E : DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((projectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N ≫
      (Rι π₁).hom.app (E ⊗ (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj N) =
    (Rι π₁).hom.app E ▷ N ≫
      ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N := by
  transport_exact projectionMap_comp_isoRightDerivedLowerStar_hom_app_aux E N

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- Naturality of the projection map of `Rπ₁_*` in the first variable, with whiskerings. -/
private lemma rightDerivedLowerStarProjectionMap_naturality_left
    {E E' : DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : E ⟶ E')
    (N : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R((π₁)_*[ModuleCat.{u + 1} Λ])).map f ▷ N ≫
      ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).app E').app N =
    ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N ≫
      (R((π₁)_*[ModuleCat.{u + 1} Λ])).map (f ▷ (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj N) := by
  transport_exact NatTrans.congr_app
    ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).naturality f) N

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- Naturality of the projection map of `Rπ₁_*` in the second variable, with whiskerings. -/
private lemma rightDerivedLowerStarProjectionMap_naturality_right
    (E : DerivedCategory (Sheaf (pullback (𝟙 𝔰) (𝟙 𝔰)).smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    {N N' : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : N ⟶ N') :
    (R((π₁)_*[ModuleCat.{u + 1} Λ])).obj E ◁ g ≫
      ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N' =
    ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N ≫
      (R((π₁)_*[ModuleCat.{u + 1} Λ])).map (E ◁ (L((π₁)^*[ModuleCat.{u + 1} Λ])).map g) := by
  transport_exact ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).app E).naturality g

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- Compact-support base change of the square `π₂ ≫ 𝟙 = π₁ ≫ 𝟙` through the forget-supports
isomorphisms. -/
private lemma rightDerivedLowerShriekBaseChangeNatIso_hom_app_comp
    (Z : DerivedCategory (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekBaseChangeNatIso Λ
        (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip).hom.app Z ≫
      (Rι π₁).hom.app ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj Z) =
    (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map ((Rι (𝟙 𝔰)).hom.app Z) ≫
      (derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
        (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq).app Z := by
  transport_exact rightDerivedLowerShriekBaseChangeMap_app_comp_isoRightDerivedLowerStar_hom_app Λ
    (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip Z

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K L) in
/-- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointProjectionMap_comp_braiding_comp_`
`inv_comp_braiding` with the comparison of the point written out. -/
private lemma pointProjectionMap_comp_braiding_comp_inv_comp_braiding_aux :
    (((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ▷
        (L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).obj L ◁
        (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (β_ ((R(a)_![ModuleCat.{u + 1} Λ]).obj L) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).hom ≫
      ((projectionMap (ModuleCat.{u + 1} Λ) a).app K).app ((R(a)_![ModuleCat.{u + 1} Λ]).obj L) ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map ((β_ K ((L((a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))).hom ≫ _ ◁
          (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)) ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map (β_
        ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
      inv (((projectionMap (ModuleCat.{u + 1} Λ) a).app
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).app ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ≫
        (β_ ((R(a)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)).hom =
    ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ▷ _ ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).obj L ◁
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)) := by
  have hπ : (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K) ▷
        (R(a)_![ModuleCat.{u + 1} Λ]).obj L ≫
        ((projectionMap (ModuleCat.{u + 1} Λ) a).app
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).app ((R(a)_![ModuleCat.{u + 1} Λ]).obj L) =
      ((projectionMap (ModuleCat.{u + 1} Λ) a).app K).app ((R(a)_![ModuleCat.{u + 1} Λ]).obj L) ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K ▷
          (L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) := by
    transport_exact projectionMap_app_app_naturality_left a
      ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)
  have h𝒳 : (β_ K ((L((a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))).hom ≫
      (β_ ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) K).hom =
        𝟙 _ := by
    transport_exact (_root_.DerivedCategory.symmetricCategory _).symmetry K
      ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))
  have h𝒮 : (β_ ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))).hom ≫
      (β_ ((R(a)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)).hom = 𝟙 _ := by
    transport_exact (_root_.DerivedCategory.symmetricCategory _).symmetry
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))
  have h₁ : (R(a)_![ModuleCat.{u + 1} Λ]).map ((β_ K ((L((a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))).hom ≫ _ ◁
          (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K) ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map (β_
        ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).hom =
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K ▷
        (L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) := by
    rw [← Functor.map_comp, Category.assoc, BraidedCategory.braiding_naturality_right,
      ← Category.assoc, h𝒳, Category.id_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← reassoc_of% hπ, IsIso.hom_inv_id_assoc,
    ← BraidedCategory.braiding_naturality_right_assoc, h𝒮, Category.comp_id,
    MonoidalCategory.whiskerLeft_comp]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K L) in
/-- The comparison `AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointProjectionMap`,
followed by the braiding, the inverse projection formula of `a` and the braiding, is
`L𝟙^* R𝟙_! ≅ 𝟭` on the first factor and `L𝟙^* ≅ 𝟭` on the second. -/
private lemma pointProjectionMap_comp_braiding_comp_inv_comp_braiding :
    pointProjectionMap a K L ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map (β_
        ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
      inv (((projectionMap (ModuleCat.{u + 1} Λ) a).app
          ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).app ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ≫
        (β_ ((R(a)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)).hom =
    ((L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ▷ _ ≫
      _ ◁ ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).inv.app K)) := by
  unfold pointProjectionMap
  transport_exact pointProjectionMap_comp_braiding_comp_inv_comp_braiding_aux a K L

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The symmetry `AlgebraicGeometry.Etale.supportedTensorSwapIso` is the braiding. -/
private lemma supportedTensorSwapIso_hom_eq {Z : Scheme.{u}}
    (A B : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (supportedTensorSwapIso (ModuleCat.{u + 1} Λ) Z A B).hom = (β_ A B).hom :=
  rfl

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The symmetry `AlgebraicGeometry.Etale.derivedTensorBraiding` is the braiding. -/
private lemma derivedTensorBraiding_app_app_hom_eq {Z : Scheme.{u}}
    (A B : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) Z).app A).app B).hom = (β_ A B).hom :=
  rfl

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
variable (a K L) in
/-- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.properSupportedKunnethRoute_`
`prodMapStructure_hom` with braidings. -/
private lemma properSupportedKunnethRoute_prodMapStructure_hom' :
    (properSupportedKunnethRoute Λ (IsPullback.of_hasPullback a a).flip (prodMapStructure a ≫ π₁)
      (pullback.lift_fst _ _ _).symm L ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).hom =
    (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst _ _ _)).hom.app _ ≫
      (rightDerivedLowerShriekCompIso Λ (pullback.fst a a) a).hom.app _ ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((inv (((projectionMap (ModuleCat.{u + 1} Λ) (pullback.fst a a)).app _).app _) ≫
          (rightDerivedLowerShriekBaseChangeNatIso Λ
            (IsPullback.of_hasPullback a a).flip).inv.app L ▷ _) ≫
          (β_ ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))
            ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).hom) ≫
      (inv (((projectionMap (ModuleCat.{u + 1} Λ) a).app _).app _) ≫
        (β_ ((R(a)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)).hom) := by
  rw [properSupportedKunnethRoute_prodMapStructure_hom, supportedTensorSwapIso_hom_eq,
    supportedTensorSwapIso_hom_eq]
  simp only [Category.assoc]
  transport_rfl

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The reduction of the Künneth step to its version for direct images: both sides, followed by the
compact-support Künneth isomorphism of `X ×_s X` and `R(a × a)_! ≅ R(a × a)_*`, are compared
through the forget-supports isomorphisms. -/
private lemma eq_of_comp_forgetSupports {𝒮 𝒯 𝒰 𝒳 : Type*} [Category* 𝒮] [Category* 𝒯]
    [Category* 𝒰] [Category* 𝒳] [MonoidalCategory 𝒮]
    {Fπ Gπ : 𝒯 ⥤ 𝒮} (ιπ : Fπ ⟶ Gπ) {Fq Gq : 𝒰 ⥤ 𝒯} (ιq : Fq ≅ Gq) {Fh Fh' Gh : 𝒰 ⥤ 𝒮}
    (ιh : Fh ≅ Gh) {Fp : 𝒰 ⥤ 𝒳} {Fa : 𝒳 ⥤ 𝒮} (cq : Fh ≅ Fq ⋙ Fπ) (cg : Fh ≅ Fh')
    (cp : Fh' ≅ Fp ⋙ Fa) (Rc : Gq ⋙ Gπ ⟶ Gh) {T : 𝒯} {Y E : 𝒰} (KMS : T ⟶ Gq.obj Y)
    (σ : Y ⟶ E)
    (hcomp : cq.inv.app Y ≫ ιh.hom.app Y = Fπ.map (ιq.hom.app Y) ≫ ιπ.app _ ≫ Rc.app Y)
    {W W' : 𝒳} {Ll Kl : 𝒮} (j : Fp.obj E ⟶ W) (swX : W ⟶ W') (t : Fa.obj W' ⟶ Ll ⊗ Kl)
    (R : Fh.obj E ≅ Ll ⊗ Kl) (hR : R.hom = cg.hom.app E ≫ cp.hom.app E ≫ Fa.map (j ≫ swX) ≫ t)
    [IsIso (Fa.map swX)] [IsIso t]
    {Tl Es Ul Us Ess : 𝒯} {Pl N' M Ns Bs Ks Ql : 𝒮}
    (ρ : T ⟶ Tl) (σs : Tl ⟶ Es) (is : Fπ.obj Es ⟶ Fπ.obj Ul ⊗ N') (bs : Fπ.obj Ul ⟶ Pl)
    (PPM : Pl ⊗ N' ⟶ Fa.obj W) (φ : Pl ⟶ Ll) (ψl : N' ⟶ Kl)
    (hPPM : PPM ≫ Fa.map swX ≫ t = φ ▷ N' ≫ Ll ◁ ψl)
    (y : Ll ⟶ M) (xK : Kl ⟶ Ks) (KM : M ⊗ Ks ⟶ Gh.obj E)
    (hΘ : R.inv ≫ ιh.hom.app E = y ▷ Kl ≫ M ◁ xK ≫ KM)
    (PFs : Gπ.obj Ul ⊗ N' ⟶ Gπ.obj Es) (hb₁ : is ≫ ιπ.app Ul ▷ N' ≫ PFs = ιπ.app Es)
    (l : Pl ⟶ Ql) (BCs : Ql ⟶ Gπ.obj Ul) (hb₂ : ιπ.app Ul = bs ≫ l ≫ BCs)
    (εl : Ql ⟶ Ll) (hφ : φ = l ≫ εl) (z : Ql ⟶ Bs) (BC : Bs ⟶ Gπ.obj Us) (Δ₂ : Ul ⟶ Us)
    (hBC : BCs ≫ Gπ.map Δ₂ = z ≫ BC) (ε : Bs ⟶ M) (hε : z ≫ ε = εl ≫ y)
    (x : N' ⟶ Ns) (PF : Gπ.obj Us ⊗ Ns ⟶ Gπ.obj Ess) (Δ : Es ⟶ Ess)
    (hPF : Gπ.map Δ₂ ▷ N' ≫ _ ◁ x ≫ PF = PFs ≫ Gπ.map Δ)
    (σs' : T ⟶ Ess) (hσ : σs' = ρ ≫ σs ≫ Δ) (σsinv : Ess ⟶ T) (hσinv : σs' ≫ σsinv = 𝟙 T)
    (ψ : Ns ⟶ Ks) (hψ : x ≫ ψ = ψl ≫ xK)
    (hstar : BC ▷ Ns ≫ PF ≫ Gπ.map (σsinv ≫ KMS) ≫ Rc.app Y ≫ Gh.map σ =
      ε ▷ Ns ≫ M ◁ ψ ≫ KM)
    (LHS RHS : Fπ.obj T ⟶ Fa.obj W)
    (hLHS : LHS = Fπ.map KMS ≫ Fπ.map (ιq.inv.app Y) ≫ cq.inv.app Y ≫ cg.hom.app Y ≫
      cp.hom.app Y ≫ Fa.map (Fp.map σ ≫ j))
    (hRHS : RHS = Fπ.map ρ ≫ Fπ.map σs ≫ is ≫ bs ▷ N' ≫ PPM) :
    LHS = RHS := by
  subst hLHS hRHS
  rw [← cancel_mono (Fa.map swX ≫ t ≫ R.inv ≫ ιh.hom.app E)]
  have hA : cg.hom.app Y ≫ cp.hom.app Y ≫ Fa.map (Fp.map σ ≫ j) ≫ Fa.map swX ≫ t ≫ R.inv =
      Fh.map σ := by
    have n₁ : cg.hom.app Y ≫ cp.hom.app Y ≫ Fa.map (Fp.map σ) =
        Fh.map σ ≫ cg.hom.app E ≫ cp.hom.app E := by
      have h₁ := cp.hom.naturality σ
      have h₂ := cg.hom.naturality σ
      dsimp only [Functor.comp_map] at h₁
      rw [← h₁, reassoc_of% h₂]
    have hR' : cg.hom.app E ≫ cp.hom.app E ≫ Fa.map j ≫ Fa.map swX ≫ t ≫ R.inv = 𝟙 _ := by
      rw [← R.hom_inv_id, hR]
      simp only [Fa.map_comp, Category.assoc]
    rw [Fa.map_comp_assoc, reassoc_of% n₁, hR', Category.comp_id]
  have lhs : (Fπ.map KMS ≫ Fπ.map (ιq.inv.app Y) ≫ cq.inv.app Y ≫ cg.hom.app Y ≫
      cp.hom.app Y ≫ Fa.map (Fp.map σ ≫ j)) ≫ Fa.map swX ≫ t ≫ R.inv ≫ ιh.hom.app E =
      ιπ.app T ≫ Gπ.map KMS ≫ Rc.app Y ≫ Gh.map σ := by
    simp only [Category.assoc]
    rw [reassoc_of% hA, ιh.hom.naturality, reassoc_of% hcomp, ← Fπ.map_comp_assoc,
      ← Fπ.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      ιπ.naturality_assoc]
  rw [lhs]
  have hK : Gπ.map KMS = Gπ.map σs' ≫ Gπ.map (σsinv ≫ KMS) := by
    rw [← Gπ.map_comp, ← Category.assoc, hσinv, Category.id_comp]
  have hU : ιπ.app Ul ▷ N' ≫ Gπ.map Δ₂ ▷ N' = (bs ≫ l ≫ z) ▷ N' ≫ BC ▷ N' := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hb₂, Category.assoc, Category.assoc, hBC]
    simp only [Category.assoc]
  rw [hK]
  simp only [Category.assoc]
  rw [← ιπ.naturality_assoc, hσ, Fπ.map_comp_assoc, Fπ.map_comp_assoc,
    ιπ.naturality_assoc, ← hb₁]
  simp only [Category.assoc]
  rw [← reassoc_of% hPF, reassoc_of% hU, ← whisker_exchange_assoc, hstar]
  simp only [reassoc_of% hPPM, hΘ]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    hψ, whisker_exchange_assoc]
  simp only [Category.assoc, hε]
  rw [← Category.assoc l, ← hφ]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.eq_of_comp_forgetSupports` with the
identifications of compactly supported and ordinary direct images given for all objects. -/
private lemma eq_of_comp_forgetSupports' {𝒮 𝒯 𝒰 𝒳 : Type*} [Category* 𝒮] [Category* 𝒯]
    [Category* 𝒰] [Category* 𝒳] [MonoidalCategory 𝒮] [MonoidalCategory 𝒯] [BraidedCategory 𝒯]
    {Fπ Gπ : 𝒯 ⥤ 𝒮} (ιπ : Fπ ≅ Gπ) {Fq Gq : 𝒰 ⥤ 𝒯} (ιq : Fq ≅ Gq) {Fh Fh' Gh : 𝒰 ⥤ 𝒮}
    (ιh : Fh ≅ Gh) {Fp : 𝒰 ⥤ 𝒳} {Fa Ga : 𝒳 ⥤ 𝒮} (ιa : Fa ≅ Ga) (cq : Fh ≅ Fq ⋙ Fπ)
    (cg : Fh ≅ Fh') (cp : Fh' ≅ Fp ⋙ Fa) (Rc : Gq ⋙ Gπ ⟶ Gh)
    (hcomp : ∀ Y, cq.inv.app Y ≫ ιh.hom.app Y = Fπ.map (ιq.hom.app Y) ≫ ιπ.hom.app _ ≫ Rc.app Y)
    {Lπ₁ Lπ₁' Lπ₂ : 𝒮 ⥤ 𝒯} {L1 F1 G1 : 𝒮 ⥤ 𝒮} {L1X : 𝒳 ⥤ 𝒳} (ι : L1 ≅ 𝟭 𝒮) (ιX : L1X ≅ 𝟭 𝒳)
    (ι1 : F1 ≅ G1) (Id₁ : F1 ≅ 𝟭 𝒮) (ε : G1 ⋙ L1 ⟶ 𝟭 𝒮)
    (hId : ∀ Z, L1.map (Id₁.hom.app Z) ≫ ι.hom.app Z = L1.map (ι1.hom.app Z) ≫ ε.app Z)
    (BCs : F1 ⋙ L1 ≅ Lπ₂ ⋙ Fπ) (BC : G1 ⋙ L1 ⟶ Lπ₂ ⋙ Gπ)
    (hBC : ∀ Z, BCs.hom.app Z ≫ ιπ.hom.app (Lπ₂.obj Z) = L1.map (ι1.hom.app Z) ≫ BC.app Z)
    (PFc : ∀ (E : 𝒯) (N : 𝒮), Fπ.obj E ⊗ N ⟶ Fπ.obj (E ⊗ Lπ₁.obj N)) [∀ E N, IsIso (PFc E N)]
    (PF : ∀ (E : 𝒯) (N : 𝒮), Gπ.obj E ⊗ N ⟶ Gπ.obj (E ⊗ Lπ₁.obj N))
    (hPF : ∀ E N, PFc E N ≫ ιπ.hom.app _ = ιπ.hom.app E ▷ N ≫ PF E N)
    (hPFl : ∀ {E E' : 𝒯} (f : E ⟶ E') (N : 𝒮),
      Gπ.map f ▷ N ≫ PF E' N = PF E N ≫ Gπ.map (f ▷ Lπ₁.obj N))
    (hPFr : ∀ (E : 𝒯) {N N' : 𝒮} (g : N ⟶ N'),
      Gπ.obj E ◁ g ≫ PF E N' = PF E N ≫ Gπ.map (E ◁ Lπ₁.map g))
    (c₁ : ∀ N, Lπ₁.obj N ⟶ Lπ₁'.obj N) (c₂ : ∀ N, Lπ₁'.obj N ⟶ Lπ₁.obj (L1.obj N))
    (c₁' : ∀ N, Lπ₁'.obj N ⟶ Lπ₁.obj N) (c₂' : ∀ N, Lπ₁.obj (L1.obj N) ⟶ Lπ₁'.obj N)
    (hc : ∀ N, c₁ N ≫ c₂ N = Lπ₁.map (ι.inv.app N)) (hc₁ : ∀ N, c₁ N ≫ c₁' N = 𝟙 _)
    (hc₂' : ∀ N, c₂ N ≫ c₂' N = 𝟙 _)
    {Y E : 𝒰} (L K : 𝒳) (KMS : Lπ₁.obj (Ga.obj K) ⊗ Lπ₂.obj (Ga.obj L) ⟶ Gq.obj Y)
    (σ : Y ⟶ E) {W W' : 𝒳} (j : Fp.obj E ⟶ W) (swX : W ⟶ W')
    (t : Fa.obj W' ⟶ Fa.obj L ⊗ Fa.obj (L1X.obj K)) (R : Fh.obj E ≅ Fa.obj L ⊗ Fa.obj (L1X.obj K))
    (hR : R.hom = cg.hom.app E ≫ cp.hom.app E ≫ Fa.map (j ≫ swX) ≫ t)
    [IsIso (Fa.map swX)] [IsIso t]
    (PPM : L1.obj (F1.obj (Fa.obj L)) ⊗ L1.obj (Fa.obj K) ⟶ Fa.obj W)
    (hPPM : PPM ≫ Fa.map swX ≫ t =
      (L1.map (Id₁.hom.app (Fa.obj L)) ≫ ι.hom.app (Fa.obj L)) ▷ _ ≫
        _ ◁ (ι.hom.app (Fa.obj K) ≫ Fa.map (ιX.inv.app K)))
    (KM : Ga.obj L ⊗ Ga.obj (L1X.obj K) ⟶ Gh.obj E)
    (hΘ : R.inv ≫ ιh.hom.app E = ιa.hom.app L ▷ _ ≫ _ ◁ ιa.hom.app (L1X.obj K) ≫ KM)
    (hstar : BC.app (Ga.obj L) ▷ L1.obj (Ga.obj K) ≫ PF _ _ ≫
        Gπ.map (_ ◁ c₂' (Ga.obj K) ≫ _ ◁ c₁' (Ga.obj K) ≫
          (β_ (Lπ₂.obj (Ga.obj L)) (Lπ₁.obj (Ga.obj K))).hom ≫ KMS) ≫ Rc.app Y ≫ Gh.map σ =
      ε.app (Ga.obj L) ▷ _ ≫ _ ◁ (ι.hom.app (Ga.obj K) ≫ Ga.map (ιX.inv.app K)) ≫ KM)
    (LHS RHS : Fπ.obj (Lπ₁.obj (Ga.obj K) ⊗ Lπ₂.obj (Ga.obj L)) ⟶ Fa.obj W)
    (hLHS : LHS = Fπ.map KMS ≫ Fπ.map (ιq.inv.app Y) ≫ cq.inv.app Y ≫ cg.hom.app Y ≫
      cp.hom.app Y ≫ Fa.map (Fp.map σ ≫ j))
    (hRHS : RHS = Fπ.map (Lπ₁.map (ιa.inv.app K) ▷ _ ≫ _ ◁ Lπ₂.map (ιa.inv.app L)) ≫
      Fπ.map ((β_ (Lπ₂.obj (Fa.obj L)) (Lπ₁.obj (Fa.obj K))).inv ≫ _ ◁ c₁ (Fa.obj K) ≫
        _ ◁ c₂ (Fa.obj K)) ≫
      inv (PFc (Lπ₂.obj (Fa.obj L)) (L1.obj (Fa.obj K))) ≫ BCs.inv.app (Fa.obj L) ▷ _ ≫ PPM) :
    LHS = RHS := by
  have hb₁ : inv (PFc (Lπ₂.obj (Fa.obj L)) (L1.obj (Fa.obj K))) ≫
      ιπ.hom.app (Lπ₂.obj (Fa.obj L)) ▷ L1.obj (Fa.obj K) ≫ PF _ _ = ιπ.hom.app _ := by
    rw [← hPF, IsIso.inv_hom_id_assoc]
  have hb₂ : ιπ.hom.app (Lπ₂.obj (Fa.obj L)) =
      BCs.inv.app (Fa.obj L) ≫ L1.map (ι1.hom.app (Fa.obj L)) ≫ BC.app (Fa.obj L) := by
    rw [← hBC, Iso.inv_hom_id_app_assoc]
  have hPF' : Gπ.map (Lπ₂.map (ιa.hom.app L)) ▷ L1.obj (Fa.obj K) ≫
      _ ◁ L1.map (ιa.hom.app K) ≫ PF _ _ =
      PF _ _ ≫ Gπ.map (Lπ₂.map (ιa.hom.app L) ▷ _ ≫ _ ◁ Lπ₁.map (L1.map (ιa.hom.app K))) := by
    rw [hPFr, reassoc_of% (hPFl (Lπ₂.map (ιa.hom.app L))), ← Functor.map_comp]
  have hσ : (β_ (Lπ₂.obj (Ga.obj L)) (Lπ₁.obj (Ga.obj K))).inv ≫ _ ◁ c₁ (Ga.obj K) ≫
      _ ◁ c₂ (Ga.obj K) =
      (Lπ₁.map (ιa.inv.app K) ▷ _ ≫ _ ◁ Lπ₂.map (ιa.inv.app L)) ≫
        ((β_ (Lπ₂.obj (Fa.obj L)) (Lπ₁.obj (Fa.obj K))).inv ≫ _ ◁ c₁ (Fa.obj K) ≫
          _ ◁ c₂ (Fa.obj K)) ≫
        (Lπ₂.map (ιa.hom.app L) ▷ _ ≫ _ ◁ Lπ₁.map (L1.map (ιa.hom.app K))) := by
    have hK : Lπ₁.map (ιa.inv.app K) ≫ (c₁ (Fa.obj K) ≫ c₂ (Fa.obj K)) ≫
        Lπ₁.map (L1.map (ιa.hom.app K)) = c₁ (Ga.obj K) ≫ c₂ (Ga.obj K) := by
      rw [hc, hc, ← Lπ₁.map_comp, ← Lπ₁.map_comp, ← ι.inv.naturality]
      simp only [Functor.id_map, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    have hL : Lπ₂.map (ιa.inv.app L) ≫ Lπ₂.map (ιa.hom.app L) = 𝟙 _ := by
      rw [← Lπ₂.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    symm
    simp only [Category.assoc]
    have n₁ := BraidedCategory.braiding_inv_naturality_right (Lπ₁.obj (Fa.obj K))
      (Lπ₂.map (ιa.inv.app L))
    have n₂ := BraidedCategory.braiding_inv_naturality_left (Lπ₁.map (ιa.inv.app K))
      (Lπ₂.obj (Ga.obj L))
    rw [reassoc_of% n₁, reassoc_of% n₂]
    refine congrArg (_ ≫ ·) ?_
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, hL,
      id_whiskerRight, Category.id_comp]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [← hK]
    simp only [Category.assoc]
  have hσinv : ((β_ (Lπ₂.obj (Ga.obj L)) (Lπ₁.obj (Ga.obj K))).inv ≫ _ ◁ c₁ (Ga.obj K) ≫
      _ ◁ c₂ (Ga.obj K)) ≫ (_ ◁ c₂' (Ga.obj K) ≫ _ ◁ c₁' (Ga.obj K) ≫
        (β_ (Lπ₂.obj (Ga.obj L)) (Lπ₁.obj (Ga.obj K))).hom) = 𝟙 _ := by
    have e₂ : Lπ₂.obj (Ga.obj L) ◁ c₂ (Ga.obj K) ≫ Lπ₂.obj (Ga.obj L) ◁ c₂' (Ga.obj K) = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, hc₂', MonoidalCategory.whiskerLeft_id]
    have e₁ : Lπ₂.obj (Ga.obj L) ◁ c₁ (Ga.obj K) ≫ Lπ₂.obj (Ga.obj L) ◁ c₁' (Ga.obj K) = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, hc₁, MonoidalCategory.whiskerLeft_id]
    simp only [Category.assoc]
    rw [reassoc_of% e₂, reassoc_of% e₁, Iso.inv_hom_id]
  have hψ : L1.map (ιa.hom.app K) ≫ ι.hom.app (Ga.obj K) ≫ Ga.map (ιX.inv.app K) =
      (ι.hom.app (Fa.obj K) ≫ Fa.map (ιX.inv.app K)) ≫ ιa.hom.app (L1X.obj K) := by
    rw [reassoc_of% (ι.hom.naturality (ιa.hom.app K)), Category.assoc,
      ιa.hom.naturality (ιX.inv.app K)]
    rfl
  exact eq_of_comp_forgetSupports ιπ.hom ιq ιh cq cg cp Rc KMS σ (hcomp Y) j swX t R hR
    (Lπ₁.map (ιa.inv.app K) ▷ _ ≫ _ ◁ Lπ₂.map (ιa.inv.app L))
    ((β_ (Lπ₂.obj (Fa.obj L)) (Lπ₁.obj (Fa.obj K))).inv ≫ _ ◁ c₁ (Fa.obj K) ≫
      _ ◁ c₂ (Fa.obj K))
    (inv (PFc (Lπ₂.obj (Fa.obj L)) (L1.obj (Fa.obj K)))) (BCs.inv.app (Fa.obj L)) PPM
    (L1.map (Id₁.hom.app (Fa.obj L)) ≫ ι.hom.app (Fa.obj L))
    (ι.hom.app (Fa.obj K) ≫ Fa.map (ιX.inv.app K)) hPPM (ιa.hom.app L)
    (ιa.hom.app (L1X.obj K)) KM hΘ (PF _ _) hb₁ (L1.map (ι1.hom.app (Fa.obj L)))
    (BC.app (Fa.obj L)) hb₂ (ε.app (Fa.obj L)) (hId _) (L1.map (G1.map (ιa.hom.app L)))
    (BC.app (Ga.obj L)) (Lπ₂.map (ιa.hom.app L)) (BC.naturality (ιa.hom.app L)).symm
    (ε.app (Ga.obj L)) (ε.naturality (ιa.hom.app L)) (L1.map (ιa.hom.app K)) (PF _ _)
    (Lπ₂.map (ιa.hom.app L) ▷ _ ≫ _ ◁ Lπ₁.map (L1.map (ιa.hom.app K))) hPF'
    ((β_ (Lπ₂.obj (Ga.obj L)) (Lπ₁.obj (Ga.obj K))).inv ≫ _ ◁ c₁ (Ga.obj K) ≫
      _ ◁ c₂ (Ga.obj K)) hσ
    (_ ◁ c₂' (Ga.obj K) ≫ _ ◁ c₁' (Ga.obj K) ≫
      (β_ (Lπ₂.obj (Ga.obj L)) (Lπ₁.obj (Ga.obj K))).hom) hσinv
    (ι.hom.app (Ga.obj K) ≫ Ga.map (ιX.inv.app K)) hψ
    (by simp only [Category.assoc] at hstar ⊢; exact hstar)
    LHS RHS hLHS hRHS

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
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
  refine eq_of_comp_forgetSupports' (Rι π₁) (Rι (prodMapStructure a))
    (Rι (prodMapStructure a ≫ π₁)) (Rι a)
    (rightDerivedLowerShriekCompIso Λ (prodMapStructure a) π₁)
    (rightDerivedLowerShriekCongrIso Λ (f := prodMapStructure a ≫ π₁)
      (f' := pullback.fst a a ≫ a) (pullback.lift_fst _ _ _))
    (rightDerivedLowerShriekCompIso Λ (pullback.fst a a) a)
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) (prodMapStructure a) π₁ _ rfl).hom
    compIso_inv_app_comp_isoRightDerivedLowerStar_hom_app
    (Lπ₁ := L((π₁)^*[ModuleCat.{u + 1} Λ])) (Lπ₁' := L((π₁ ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]))
    (Lπ₂ := L((π₂)^*[ModuleCat.{u + 1} Λ]))
    (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰)
    (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X)
    (Rι (𝟙 𝔰)) (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) 𝔰)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (𝟙 𝔰)).counit
    map_rightDerivedLowerShriekIdIso_hom_app_comp
    (rightDerivedLowerShriekBaseChangeNatIso Λ (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip)
    (derivedBaseChangeMap (ModuleCat.{u + 1} Λ)
      (IsPullback.of_hasPullback (𝟙 𝔰) (𝟙 𝔰)).flip.toCommSq)
    rightDerivedLowerShriekBaseChangeNatIso_hom_app_comp
    (fun E N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N)
    (fun E N ↦ ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) π₁).app E).app N)
    projectionMap_comp_isoRightDerivedLowerStar_hom_app
    rightDerivedLowerStarProjectionMap_naturality_left
    rightDerivedLowerStarProjectionMap_naturality_right
    (fun N ↦ eqToHom (show (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj N =
      (L((π₁ ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N by rw [Category.comp_id]))
    (fun N ↦ (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) π₁ (𝟙 𝔰)).hom.app N)
    (fun N ↦ eqToHom (show (L((π₁ ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj N =
      (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj N by rw [Category.comp_id]))
    (fun N ↦ (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) π₁ (𝟙 𝔰)).inv.app N)
    (fun N ↦ eqToHom_comp_leftDerivedUpperStarComp_id_hom_app π₁ N _)
    (fun N ↦ by simp) (fun N ↦ Iso.hom_inv_id_app _ N) L K
    (kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.fst a a)
      (pullback.snd a a) π₁ π₂ a a (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) K L)
    ((((derivedTensorBraiding _ (pullback a a)).app
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj L)).app
        ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)).inv ≫
      ((derivedTensor _ (pullback a a)).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj L)).map
        (eqToHom (show (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K =
          (L((pullback.fst a a ≫ 𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K by rw [Category.comp_id])) ≫
      ((derivedTensor _ (pullback a a)).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj L)).map
        ((leftDerivedUpperStarComp _ (pullback.fst a a) (𝟙 X)).hom.app K))
    (inv (((projectionMap (ModuleCat.{u + 1} Λ) (pullback.fst a a)).app
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj L)).app
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
      (rightDerivedLowerShriekBaseChangeNatIso Λ
        (IsPullback.of_hasPullback a a).flip).inv.app L ▷ (L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)
    (β_ ((L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))
      ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).hom
    (inv (((projectionMap (ModuleCat.{u + 1} Λ) a).app
        ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K)).app ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)) ≫
      (β_ ((R(a)_![ModuleCat.{u + 1} Λ]).obj ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj L)).hom)
    (properSupportedKunnethRoute Λ (IsPullback.of_hasPullback a a).flip (prodMapStructure a ≫ π₁)
      (pullback.lift_fst _ _ _).symm L ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))
    ?_ (pointProjectionMap a K L) ?_
    (kunnethMap (ModuleCat.{u + 1} Λ) (pullback.snd a a) (pullback.fst a a) a a
      (prodMapStructure a ≫ π₁) (by simp) (by simp) L ((L((𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj K))
    ?_ ?_ _ _ ?_ ?_
  · exact properSupportedKunnethRoute_prodMapStructure_hom' a K L
  · transport_exact pointProjectionMap_comp_braiding_comp_inv_comp_braiding a K L
  · transport_exact properSupportedKunnethRoute_prodMapStructure_inv_comp' a K L
  · have h := map_kunnethMapOfSquares_comp_rightDerivedLowerStarCompIsoOfComp_eq a K L
    simp only [derivedTensor_map_app, derivedTensor_obj_map, derivedTensorBraiding_app_app_hom_eq]
      at h
    exact h
  · transport_rfl
  · have e₂ : (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        ((((derivedTensorBraiding _ (pullback (𝟙 𝔰) (𝟙 𝔰))).app
            ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))).app
            ((L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).inv ≫
          ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj
            ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))).map
            (eqToHom (show
                (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
              (L((π₁ ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) by
                rw [Category.comp_id])) ≫
          ((derivedTensor _ (pullback (𝟙 𝔰) (𝟙 𝔰))).obj
            ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))).map
            ((leftDerivedUpperStarComp _ π₁ (𝟙 𝔰)).hom.app ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) =
      (R(π₁)_![ModuleCat.{u + 1} Λ]).map
        ((β_ ((L((π₂)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj L))
            ((L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).inv ≫
          _ ◁ eqToHom (show
                (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
              (L((π₁ ≫ 𝟙 𝔰)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) by
                rw [Category.comp_id]) ≫
          _ ◁ (leftDerivedUpperStarComp _ π₁ (𝟙 𝔰)).hom.app
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) := by
      rfl
    rw [e₂]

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
    (eqToHom (show
                (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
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
        (eqToHom (show
                (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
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
        (eqToHom (show
                (L((π₁)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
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
