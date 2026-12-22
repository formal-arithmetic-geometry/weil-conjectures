/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.OrientationComposition
public import WeilConjectures.SmoothPurity.EtaleReductionUpperShriekComp
public import WeilConjectures.SmoothPurity.EtaleReductionUpperShriekTensorMap
public import WeilConjectures.SmoothPurity.IntegralAffineLineTrace
public import WeilConjectures.SmoothPurity.RationalPurityComposition
public import WeilConjectures.TateTwist.IntegralShiftAddReduction
public import WeilConjectures.WeilSheaf.SmoothPurityOrientationBaseChange

/-!
# Composition of the integral orientations and of the purity isomorphisms

For `f : X ⟶ Y` and `g : Y ⟶ Z` smooth of pure relative dimensions `d` and `e`, this file shows
that the integral orientation of `f ≫ g` is the tensor product of those of `f` and `g`, through
the canonical identification of the Tate twists
`𝒪_{E,X}(d + e)[2(d + e)] ≅ f^*(𝒪_{E,Y}(e)[2e]) ⊗ 𝒪_{E,X}(d)[2d]`
(`ProEtale.CondensedRing.PadicIntegersRingObj.upperStarTateTwistAddIso`), the tensor map of `f`
and the composition isomorphism of the exceptional inverse images
(`ProEtale.CondensedRing.PadicIntegersRingObj.smoothOrientation_comp`). As a consequence, the
smooth purity isomorphisms `γ_f` with coefficients in `𝒪_E` and in `E` are compatible with
composition:

* `ProEtale.CondensedRing.PadicIntegersRingObj.smoothPurityIso_hom_app_comp`;
* `ProEtale.CondensedRing.ContinuousMapRingObj.smoothPurityIso_hom_app_comp`.

## The proof

The integral orientations are the unique lifts of the canonical finite orientations
(`ProEtale.CondensedRing.PadicIntegersRingObj.eq_smoothOrientation_of_isIntegralSmoothOrientation`),
so it suffices to show that modulo `ℓⁿ`, read on the étale site, the composite is the canonical
finite orientation of `f ≫ g`. This is the compatibility of the canonical finite orientations
with composition (`Etale.dualizingComplexTwistShiftIso_comp`), through the reductions of the
identification of the Tate twists
(`ProEtale.CondensedRing.etaleReduction_map_integralTateTwistShiftAddIso_inv`,
`ProEtale.CondensedRing.etaleReduction_map_upperStarIntegralTateTwistShiftIso`), of the braiding
(`ProEtale.CondensedRing.etaleReduction_map_braiding_hom`), of the tensor map
(`ProEtale.CondensedRing.etaleReduction_map_upperShriekTensorMap`) and of the composition
isomorphism (`ProEtale.CondensedRing.etaleReduction_map_upperShriekComp_hom_app`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

open scoped CategoryTheory.Obj

namespace CategoryTheory.MonoidalCategory

/-- Splitting a tensor product of composites through an isomorphism `e`. -/
@[reassoc]
lemma comp_tensorHom_comp_comp_of_iso {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ Y₁ Z₁ X₂ A B W Z₂ : C} (a : X₁ ⟶ Y₁) (b : Y₁ ⟶ Z₁) (s : X₂ ⟶ A) (t : A ⟶ B)
    (m : B ⟶ Z₂) (e : B ≅ W) :
    (a ≫ b) ⊗ₘ (s ≫ t ≫ m) = (a ⊗ₘ (s ≫ t ≫ e.hom)) ≫ (b ⊗ₘ (e.inv ≫ m)) := by
  simp

end CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Etale

open scoped CategoryTheory.Functor

/-- The pullback identification `Le^*(Λ_Y(m)[2m]) ≅ Λ_X(m)[2m]` of the twist-and-shifts of the
constant complexes, read through the left unitors: the commutation of `Le^*` with the shift
followed by the shift of `Le^* Λ_Y(m) ≅ Λ_X(m)`. -/
lemma leftDerivedUpperStar_map_leftUnitor_inv_comp_twistShiftConstantComplexBaseChangeIso_hom
    (Λ : Type (u + 1)) [CommRing Λ] [HasTateTwist Λ] {X Y : Scheme.{u}}
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (e : X ⟶ Y) (m : ℤ) :
    (L((e)^*[ModuleCat.{u + 1} Λ])).map ((λ_ (tateObject Λ Y m)).inv⟦2 * m⟧') ≫
        (twistShiftConstantComplexBaseChangeIso Λ e m).hom =
      ((L((e)^*[ModuleCat.{u + 1} Λ])).commShiftIso (2 * m)).hom.app (tateObject Λ Y m) ≫
        (leftDerivedUpperStarTateObjectIso e m).hom⟦2 * m⟧' ≫
        (λ_ (tateObject Λ X m)).inv⟦2 * m⟧' := by
  rw [twistShiftConstantComplexBaseChangeIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, twistShiftConstantComplexIso, Functor.mapIso_hom, ← Functor.map_comp_assoc,
    ← Functor.map_comp, derivedTensorLeftUnitor, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, leftDerivedUpperStarTateShiftIso,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc, twistShiftConstantComplexIso,
    Functor.mapIso_inv, derivedTensorLeftUnitor]

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

attribute [local instance] PadicIntegersRingObj.boundedConstructibleBraiding

/-- `normalize_precoherent`, run in the local context of the main goal. -/
local elab "normalize_precoherent'" : tactic => Lean.Elab.Tactic.withMainContext do
  Lean.Elab.Tactic.evalTactic (← `(tactic| normalize_precoherent))

/-! ### Reductions of the factors

These statements are elaborated with the monoidal structure of the full subcategory of bounded
constructible complexes, as the statements of the reduction lemmas they use: comparing terms
elaborated through the projection of the monoidal category instance (preferred below, see the
implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`) with such terms is
very slow. Only the final composite is compared, in `smoothOrientation_comp`. -/

section EtaleReduction

open scoped CategoryTheory.Functor

attribute [local instance] DerivedCategory.braidedCategory'

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)
  {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom]

open PadicIntegersRingObj in
attribute [local instance high] HasCompactification.of_over in
/-- An integral orientation lifting the canonical finite orientations, reduced modulo `ℓⁿ⁺¹` and
read on the étale site through the comparisons with `Rf^!` and with the unit, is the inverse of
the canonical finite orientation `Etale.dualizingComplexTwistShiftIso`. -/
theorem etaleReduction_map_comp_upperShriek_of_isIntegralSmoothOrientation (f : X ⟶ Y)
    (d n : ℕ) [SmoothOfRelativeDimension d f.left]
    {φ : PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X d (2 * d) ⟶
      (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _)}
    (hφ : IsIntegralSmoothOrientation ℓ E f d φ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Y.left :=
      HasInvertibleExponent.of_hom Y.hom
    (etaleReduction ℓ E.val (n + 1) X).map φ ≫
      (etaleReductionUpperShriekIso ℓ E.val (n + 1) f).hom.app (𝟙_ _) ≫
      (Etale.rightDerivedUpperShriek _ f.left).map (etaleReductionUnitIso ℓ E.val (n + 1) Y).hom =
    (etaleReductionIntegralTateTwistShiftIso ℓ E.val (n + 1) X d).hom ≫
      (Etale.dualizingComplexTwistShiftIso _ f.left d Y.hom).inv := by
  have h₂ := etaleReductionSmoothOrientationIso_hom_comp_etaleReductionUpperShriekIso_hom_app ℓ E
    f d (n + 1)
  dsimp only at h₂
  have F3 := hφ n
  rw [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at h₂
  rw [etaleReduction_map]
  revert F3 h₂
  normalize_precoherent'
  intro h₂ F3
  rw [F3, Category.assoc, Category.assoc, h₂, etaleReductionIntegralTateTwistShiftIso,
    etaleReductionShiftIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
  normalize_precoherent'
  rw [Functor.mapIso_hom, Iso.app_hom, Functor.mapIso_hom]

omit [NeZero (ℓ : k)] in
attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over in
/-- The reduction of the inverse of the composition isomorphism `Rf^! Rg^! ≅ R(f ≫ g)^!` at the
unit, through the comparisons with `R(f ≫ g)^!` and with the unit. -/
theorem etaleReduction_map_upperShriekComp_inv_app_unit (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (etaleReduction ℓ E.val n X).map
        ((boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _)) ≫
      (etaleReductionUpperShriekIso ℓ E.val n (f ≫ g)).hom.app (𝟙_ _) ≫
      (Etale.rightDerivedUpperShriek _ (f ≫ g).left).map (etaleReductionUnitIso ℓ E.val n Z).hom =
    (etaleReductionUpperShriekIso ℓ E.val n f).hom.app
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
      (Etale.rightDerivedUpperShriek _ f.left).map
        ((etaleReductionUpperShriekIso ℓ E.val n g).hom.app (𝟙_ _) ≫
          (Etale.rightDerivedUpperShriek _ g.left).map (etaleReductionUnitIso ℓ E.val n Z).hom) ≫
      (Etale.rightDerivedUpperShriekCompIsoOfLowerShriek _ f.left g.left
        (Etale.rightDerivedLowerShriekCompIso _ f.left g.left)).hom.app (𝟙_ _) := by
  have h := etaleReduction_map_upperShriekComp_hom_app ℓ E n f g (𝟙_ _)
  have hn := (Etale.rightDerivedUpperShriekCompIsoOfLowerShriek
    (integersModPowCoeff.{u} ℓ E.val n) f.left g.left
    (Etale.rightDerivedLowerShriekCompIso _ f.left g.left)).hom.naturality
      (etaleReductionUnitIso ℓ E.val n Z).hom
  rw [← cancel_epi ((etaleReduction ℓ E.val n X).map
    ((boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app (𝟙_ _))),
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Functor.map_comp, Category.assoc, reassoc_of% h]
  refine congrArg (_ ≫ ·) ?_
  rw [Functor.comp_map] at hn
  rw [hn, Etale.rightDerivedUpperShriekCompIsoOfLowerShriek, Iso.inv_hom_id_app_assoc]
  rfl

/-- The pullback identification `Lf^*(Λ_Y(e)[2e]) ≅ Λ_X(e)[2e]` of the twist-and-shifts of the
constant complexes, `Λ = 𝒪_E ⧸ ℓⁿ`, is the reduction of the pullback identification
`f^*(𝒪_{E,Y}(e)[2e]) ≅ 𝒪_{E,X}(e)[2e]` of the shifted integral Tate twists. -/
theorem etaleReductionUpperStarIso_hom_app_comp_twistShiftConstantComplexBaseChangeIso_hom
    (f : X ⟶ Y) (e n : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
      HasInvertibleExponent.of_hom Y.hom
    (etaleReductionUpperStarIso ℓ E.val n f).hom.app
        ((shiftFunctor _ (2 * e : ℤ)).obj (integralTateTwistBoundedConstructible ℓ E.val Y.hom e)) ≫
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) f.left).map
        (etaleReductionIntegralTateTwistShiftIso ℓ E.val n Y e).hom ≫
      (Etale.twistShiftConstantComplexBaseChangeIso _ f.left e).hom =
    (etaleReduction ℓ E.val n X).map
        (upperStarIntegralTateTwistShiftIso ℓ E.val f e (2 * e)).hom ≫
      (etaleReductionIntegralTateTwistShiftIso ℓ E.val n X e).hom := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
    HasInvertibleExponent.of_hom Y.hom
  have h := etaleReduction_map_upperStarIntegralTateTwistShiftIso ℓ E.val n f e (2 * e)
  have hA :=
    Etale.leftDerivedUpperStar_map_leftUnitor_inv_comp_twistShiftConstantComplexBaseChangeIso_hom
      (integersModPowCoeff.{u} ℓ E.val n) f.left e
  rw [etaleReduction_map, etaleReductionIntegralTateTwistShiftIso,
    etaleReductionIntegralTateTwistShiftIso, etaleReductionShiftIso, etaleReductionShiftIso]
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]
  rw [Functor.map_comp (shiftFunctor _ _), Functor.map_comp (shiftFunctor _ _), Functor.map_comp,
    Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [Functor.map_comp, Functor.map_comp] at h
  simp only [Category.assoc] at h
  rw [hA, reassoc_of% h]

omit [NeZero (ℓ : k)] in
attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over in
/-- The reduction of the tensor map `θ_f(Rg^! 𝒪_E)`, followed by `Rf^!` of the comparison
`red(Rg^! 𝒪_E) ≅ Rg^! Λ`, is the tensor map `θ_f(Rg^! Λ)` of étale complexes. -/
theorem etaleReduction_map_upperShriekTensorMap_upperShriek_unit (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) :
    (etaleReduction ℓ E.val n X).map (PadicIntegersRingObj.upperShriekTensorMap ℓ E f
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _))) ≫
      (etaleReductionUpperShriekIso ℓ E.val n f).hom.app
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
      (Etale.rightDerivedUpperShriek _ f.left).map
        ((etaleReductionUpperShriekIso ℓ E.val n g).hom.app (𝟙_ _) ≫
          (Etale.rightDerivedUpperShriek _ g.left).map (etaleReductionUnitIso ℓ E.val n Z).hom) =
    (etaleReductionTensorIso ℓ E.val n _ _).hom ≫
      (((etaleReductionUpperShriekIso ℓ E.val n f).hom.app (𝟙_ _) ≫
          (Etale.rightDerivedUpperShriek _ f.left).map (etaleReductionUnitIso ℓ E.val n Y).hom) ⊗ₘ
        ((etaleReductionUpperStarIso ℓ E.val n f).hom.app
            ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
          L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) f.left).map
            ((etaleReductionUpperShriekIso ℓ E.val n g).hom.app (𝟙_ _) ≫
              (Etale.rightDerivedUpperShriek _ g.left).map
                (etaleReductionUnitIso ℓ E.val n Z).hom))) ≫
      Etale.dualizingComplexTensorMap _ f.left
        ((Etale.rightDerivedUpperShriek _ g.left).obj (𝟙_ _)) := by
  rw [reassoc_of% etaleReduction_map_upperShriekTensorMap ℓ E n f,
    ← tensorHom_comp_whiskerLeft_assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact (Etale.dualizingComplexTensorMap_naturality' f.left _).symm

/-- The reduction of the identification `𝒪_{E,X}(d + e)[2(d + e)] ≅ f^*(𝒪_{E,Y}(e)[2e]) ⊗
𝒪_{E,X}(d)[2d]` of the Tate twists, through the identifications `red(𝒪_E(m)[2m]) ≅ Λ(m)[2m]` and
the pullback identification of the twist-and-shifts, is the inverse of the additivity of the
twist-and-shifts followed by the reassociation. -/
theorem etaleReduction_map_integralTateTwistShiftAddIso_inv_comp_whiskerRight (f : X ⟶ Y)
    (d e n : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
      HasInvertibleExponent.of_hom Y.hom
    (etaleReduction ℓ E.val n X).map ((integralTateTwistShiftAddIso ℓ E.val X d e).inv ≫
        (upperStarIntegralTateTwistShiftIso ℓ E.val f e (2 * e)).inv ▷ _) ≫
      (etaleReductionTensorIso ℓ E.val n _ _).hom ≫
      (((etaleReductionUpperStarIso ℓ E.val n f).hom.app _ ≫
          L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) f.left).map
            (etaleReductionIntegralTateTwistShiftIso ℓ E.val n Y e).hom ≫
          (Etale.twistShiftConstantComplexBaseChangeIso _ f.left e).hom) ⊗ₘ
        (etaleReductionIntegralTateTwistShiftIso ℓ E.val n X d).hom) =
    (etaleReductionIntegralTateTwistShiftIso ℓ E.val n X (d + e)).hom ≫
      eqToHom (by push_cast; rw [add_comm]) ≫
      (Etale.twistShiftTwistShiftIso (integersModPowCoeff.{u} ℓ E.val n) X.left e d
        (Etale.constantComplex (integersModPowCoeff.{u} ℓ E.val n) X.left)).inv ≫
      (Etale.twistShiftObjIso (integersModPowCoeff.{u} ℓ E.val n) X.left d
        ((Etale.twistShift (integersModPowCoeff.{u} ℓ E.val n) X.left e).obj
          (Etale.constantComplex (integersModPowCoeff.{u} ℓ E.val n) X.left))).hom := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) Y.left :=
    HasInvertibleExponent.of_hom Y.hom
  rw [etaleReductionUpperStarIso_hom_app_comp_twistShiftConstantComplexBaseChangeIso_hom,
    Functor.map_comp_assoc, reassoc_of% etaleReductionTensorIso_hom_natural_left,
    whiskerRight_comp_tensorHom, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp,
    etaleReduction_map_integralTateTwistShiftAddIso_inv]

open PadicIntegersRingObj in
attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over in
/-- **The reduction of the composite orientation.** Modulo `ℓⁿ⁺¹`, read on the étale site and
through the comparisons with `R(f ≫ g)^!` and with the unit, the composite of
`smoothOrientation_comp` is the inverse of the canonical finite orientation of `f ≫ g`
(`Etale.dualizingComplexTwistShiftIso_comp`). -/
theorem etaleReduction_map_smoothOrientationComp (f : X ⟶ Y) (g : Y ⟶ Z) (d e n : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension e g.left]
    [SmoothOfRelativeDimension (d + e) (f ≫ g).left] :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Z.left :=
      HasInvertibleExponent.of_hom Z.hom
    (etaleReduction ℓ E.val (n + 1) X).map (((integralTateTwistShiftAddIso ℓ E.val X d e).inv ≫
        (upperStarIntegralTateTwistShiftIso ℓ E.val f e (2 * e)).inv ▷ _) ≫
      (β_ _ _).hom ≫
      (smoothOrientation ℓ E f d ⊗ₘ
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).map
          (smoothOrientation ℓ E g e)) ≫
      upperShriekTensorMap ℓ E f
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
      (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _)) ≫
      (etaleReductionUpperShriekIso ℓ E.val (n + 1) (f ≫ g)).hom.app (𝟙_ _) ≫
      (Etale.rightDerivedUpperShriek _ (f ≫ g).left).map
        (etaleReductionUnitIso ℓ E.val (n + 1) Z).hom =
    (etaleReductionIntegralTateTwistShiftIso ℓ E.val (n + 1) X (d + e)).hom ≫
      (Etale.dualizingComplexTwistShiftIso _ (f ≫ g).left (d + e) Z.hom).inv := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Y.left :=
    HasInvertibleExponent.of_hom Y.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Z.left :=
    HasInvertibleExponent.of_hom Z.hom
  have hc := etaleReduction_map_upperShriekComp_inv_app_unit ℓ E f g (n + 1)
  have hθ := etaleReduction_map_upperShriekTensorMap_upperShriek_unit ℓ E f g (n + 1)
  simp only [Functor.map_comp, Category.assoc]
  rw [hc, reassoc_of% hθ]
  have hf := etaleReduction_map_comp_upperShriek_of_isIntegralSmoothOrientation ℓ E f d n
    (smoothOrientation_spec ℓ E f d)
  have hg := etaleReduction_map_comp_upperShriek_of_isIntegralSmoothOrientation ℓ E g e n
    (smoothOrientation_spec ℓ E g e)
  have hS := (etaleReductionUpperStarIso ℓ E.val (n + 1) f).hom.naturality
    (smoothOrientation ℓ E g e)
  simp only [Functor.comp_map] at hS
  rw [reassoc_of% etaleReductionTensorIso_hom_natural, reassoc_of% etaleReduction_map_braiding_hom,
    tensorHom_comp_tensorHom_assoc, hf, reassoc_of% hS, ← Functor.map_comp, hg]
  rw [Functor.map_comp, comp_tensorHom_comp_comp_of_iso_assoc
    (e := Etale.twistShiftConstantComplexBaseChangeIso _ f.left e)]
  have hC := etaleReduction_map_integralTateTwistShiftAddIso_inv_comp_whiskerRight ℓ E f d e
    (n + 1)
  have hcomp := Etale.dualizingComplexTwistShiftIso_comp (integersModPowCoeff.{u} ℓ E.val (n + 1))
    f.left g.left d e Y.hom Z.hom
  rw [← BraidedCategory.braiding_naturality_assoc, ← Functor.map_comp_assoc]
  dsimp only [PadicIntegersRingObj.boundedConstructibleTateTwist]
  rw [reassoc_of% hC]
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (hcomp.symm.trans ?_)
  rotate_left
  · rfl
  refine congrArg₂ (· ≫ ·) (by rfl) ?_
  refine congrArg₂ (· ≫ ·) (by rfl) ?_
  refine congrArg₂ (· ≫ ·) (by rfl) ?_
  refine congrArg₂ (· ≫ ·) (by rfl) ?_
  refine congrArg₂ (· ≫ ·) (by rfl) ?_
  refine congrArg₂ (· ≫ ·) (by rfl) ?_
  congr 1

open PadicIntegersRingObj in
attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over in
/-- The composite of `smoothOrientation_comp` lifts the canonical finite orientations of
`f ≫ g`. -/
theorem isIntegralSmoothOrientation_comp (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension e g.left]
    [SmoothOfRelativeDimension (d + e) (f ≫ g).left] :
    IsIntegralSmoothOrientation ℓ E (f ≫ g) (d + e)
      (((integralTateTwistShiftAddIso ℓ E.val X d e).inv ≫
        (upperStarIntegralTateTwistShiftIso ℓ E.val f e (2 * e)).inv ▷ _) ≫
      (β_ _ _).hom ≫
      (smoothOrientation ℓ E f d ⊗ₘ
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).map
          (smoothOrientation ℓ E g e)) ≫
      upperShriekTensorMap ℓ E f
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
      (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _)) := by
  intro n
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) Z.left :=
    HasInvertibleExponent.of_hom Z.hom
  have h := etaleReduction_map_smoothOrientationComp ℓ E f g d e n
  have h₂ := etaleReductionSmoothOrientationIso_hom_comp_etaleReductionUpperShriekIso_hom_app ℓ E
    (f ≫ g) (d + e) (n + 1)
  dsimp only at h₂
  rw [← cancel_mono ((etaleReductionUpperShriekIso ℓ E.val (n + 1) (f ≫ g)).app (𝟙_ _) ≪≫
      (Etale.rightDerivedUpperShriek _ (f ≫ g).left).mapIso
        (etaleReductionUnitIso ℓ E.val (n + 1) Z)).hom]
  conv_rhs => simp only [Category.assoc]
  rw [h₂,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, ← etaleReduction_map, h]
  rw [etaleReductionIntegralTateTwistShiftIso, etaleReductionShiftIso, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, Category.assoc, Functor.mapIso_hom, Iso.app_hom]


end EtaleReduction


-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

set_option hygiene false in
/-- The condensed ring `𝒪̲_E`. -/
local notation "𝐎" => Profinite.padicIntegersRingObj.{u} ℓ E.val

set_option hygiene false in
/-- The condensed ring `E̲`. -/
local notation "𝐄" => Profinite.continuousMapRingObj.{u} E.val

variable {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom]

namespace PadicIntegersRingObj

/-- The canonical identification of the Tate twists in the composition of the purity
isomorphisms: `𝒪_{E,X}(d + e)[2(d + e)] ≅ 𝒪_{E,X}(e)[2e] ⊗ 𝒪_{E,X}(d)[2d]`, the inverse of the
additivity of the shifted integral Tate twists (`integralTateTwistShiftAddIso`), followed by the
inverse of the pullback identification `f^*(𝒪_{E,Y}(e)[2e]) ≅ 𝒪_{E,X}(e)[2e]`
(`upperStarIntegralTateTwistShiftIso`) on the first factor. -/
noncomputable def upperStarTateTwistAddIso (f : X ⟶ Y) (d e : ℕ) :
    boundedConstructibleTateTwist ℓ E X (d + e) (2 * (d + e : ℕ)) ≅
      (boundedConstructibleUpperStar 𝐎 ℓ f).obj (boundedConstructibleTateTwist ℓ E Y e (2 * e)) ⊗
        boundedConstructibleTateTwist ℓ E X d (2 * d) :=
  (integralTateTwistShiftAddIso ℓ E.val X d e).symm ≪≫
    whiskerRightIso (upperStarIntegralTateTwistShiftIso ℓ E.val f e (2 * e)).symm _

/-- **Composition of the integral orientations.** For `f : X ⟶ Y` and `g : Y ⟶ Z` smooth of pure
relative dimensions `d` and `e`, the orientation `𝒪_{E,X}(d + e)[2(d + e)] ⟶ R(f ≫ g)^! 𝒪_E` of
`f ≫ g` is the composite of the identification of the Tate twists
(`upperStarTateTwistAddIso`), the symmetry, the tensor product of the orientation of `f` and of
the pullback of the orientation of `g`, the tensor map `θ_f(Rg^! 𝒪_E)` and the composition
isomorphism `Rf^! Rg^! ≅ R(f ≫ g)^!`. -/
theorem smoothOrientation_comp (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension e g.left]
    [SmoothOfRelativeDimension (d + e) (f ≫ g).left] :
    smoothOrientation ℓ E (f ≫ g) (d + e) = (upperStarTateTwistAddIso ℓ E f d e).hom ≫
      (β_ _ _).hom ≫
      (smoothOrientation ℓ E f d ⊗ₘ
        (boundedConstructibleUpperStar 𝐎 ℓ f).map (smoothOrientation ℓ E g e)) ≫
      upperShriekTensorMap ℓ E f ((boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
      (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _) :=
  (eq_smoothOrientation_of_isIntegralSmoothOrientation ℓ E (f ≫ g) (d + e)
    (isIntegralSmoothOrientation_comp ℓ E f g d e)).symm

/-- **Composition of the integral purity isomorphisms.** For `f : X ⟶ Y` and `g : Y ⟶ Z` smooth
of pure relative dimensions `d` and `e` and `K ∈ Dᵇc(Z)⟦𝒪̲_E⟧`, through the composition
isomorphism `Rf^! Rg^! ≅ R(f ≫ g)^!`, the purity isomorphism `γ_{f ≫ g}(K)` is the composite of
the identification of the sources `(f ≫ g)^* K (d + e)[2(d + e)] ≅ f^*(g^* K (e)[2e])(d)[2d]`
(given by `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`, the canonical identification of the Tate twists
`upperStarTateTwistAddIso` and the tensor structure of `Lf^*`), of `f^*(γ_g(K))(d)[2d]` and of
`γ_f(Rg^! K)`. -/
theorem smoothPurityIso_hom_app_comp (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension e g.left]
    [SmoothOfRelativeDimension (d + e) (f ≫ g).left] (K : Dᵇc(Z.left)⟦𝐎⟧) :
    (smoothPurityIso ℓ E (f ≫ g) (d + e)).hom.app K ≫
        (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app K =
      (boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom.app K ▷ _ ≫
        (boundedConstructibleUpperStar 𝐎 ℓ f).obj ((boundedConstructibleUpperStar 𝐎 ℓ g).obj K) ◁
          (upperStarTateTwistAddIso ℓ E f d e).hom ≫ (α_ _ _ _).inv ≫
        μ (boundedConstructibleUpperStar 𝐎 ℓ f) _ _ ▷ _ ≫
        (boundedConstructibleUpperStar 𝐎 ℓ f).map ((smoothPurityIso ℓ E g e).hom.app K) ▷ _ ≫
        (smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleUpperShriek ℓ E.val g).obj K) :=
  smoothPurityIso_hom_app_comp_of_smoothOrientation ℓ E f g d e _
    (smoothOrientation_comp ℓ E f g d e) K

end PadicIntegersRingObj

namespace ContinuousMapRingObj

/-- **Composition of the purity isomorphisms with coefficients in `E`.** For `f : X ⟶ Y` and
`g : Y ⟶ Z` smooth of pure relative dimensions `d` and `e` and `K ∈ Dᵇc(Z)⟦E̲⟧`, through the
composition isomorphism `Rf^! Rg^! ≅ R(f ≫ g)^!`, the purity isomorphism `γ_{f ≫ g}(K)` is the
composite of the identification of the sources
`(f ≫ g)^* K (d + e)[2(d + e)] ≅ f^*(g^* K (e)[2e])(d)[2d]` (given by
`L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`, the extension of scalars of the canonical identification of the
integral Tate twists `PadicIntegersRingObj.upperStarTateTwistAddIso` and the tensor structure of
`Lf^*`), of `f^*(γ_g(K))(d)[2d]` and of `γ_f(Rg^! K)`. -/
theorem smoothPurityIso_hom_app_comp (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension e g.left]
    [SmoothOfRelativeDimension (d + e) (f ≫ g).left] (K : Dᵇc(Z.left)⟦𝐄⟧) :
    (smoothPurityIso ℓ E (f ≫ g) (d + e)).hom.app K ≫
        (boundedConstructibleUpperShriekComp ℓ E f g).hom.app K =
      (boundedConstructibleUpperStarComp 𝐄 ℓ f g).hom.app K ▷ _ ≫
        (boundedConstructibleUpperStar 𝐄 ℓ f).obj ((boundedConstructibleUpperStar 𝐄 ℓ g).obj K) ◁
          extendScalarsTateTwistCompMap ℓ E f d e
            (PadicIntegersRingObj.upperStarTateTwistAddIso ℓ E f d e).hom ≫
        (α_ _ _ _).inv ≫
        μ (boundedConstructibleUpperStar 𝐄 ℓ f) _ _ ▷ _ ≫
        (boundedConstructibleUpperStar 𝐄 ℓ f).map ((smoothPurityIso ℓ E g e).hom.app K) ▷ _ ≫
        (smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleUpperShriek ℓ E g).obj K) :=
  smoothPurityIso_hom_app_comp_of_smoothOrientation ℓ E f g d e _
    (PadicIntegersRingObj.smoothOrientation_comp ℓ E f g d e) K

end ContinuousMapRingObj

end AlgebraicGeometry.ProEtale.CondensedRing
