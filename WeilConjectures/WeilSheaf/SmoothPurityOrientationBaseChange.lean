/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarShift
public import WeilConjectures.WeilSheaf.SmoothPurityEtaleTateReduction
public import WeilConjectures.TraceFormula.Specialization.NormalizePrecoherent
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalUnique
public import WeilConjectures.SmoothPurity.UpperShriekBaseChangeReduction
public import WeilConjectures.SmoothPurity.EtaleReductionChosenComparison
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationBaseChange
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationTransport
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekBaseChangeMapComparison
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarUnit
public import WeilConjectures.SmoothPurity.IntegralPurityIso

/-!
# Base change of the integral orientations

For a cartesian square `g' ≫ f = f' ≫ g` of separated `k`-schemes of finite type, with `f`, `f'`
smooth of pure relative dimension `d`, this file shows that the integral orientations
`𝒪_{E,X}(d)[2d] ⟶ Rf^! 𝒪_{E,Y}` lifting the canonical finite orientations
(`IsIntegralSmoothOrientation`) are compatible with base change, for the canonical pullback
identification `g'^* 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X'}(d)[2d]`
(`ProEtale.CondensedRing.upperStarIntegralTateTwistShiftIso`):
`ProEtale.CondensedRing.upperStar_map_comp_upperShriekBaseChange_of_isIntegralSmoothOrientation`.
As a consequence, when the canonical finite orientations are compatible with the reduction
transitions, the smooth purity isomorphisms `γ_f` are compatible with base change for the
canonical identification of the Tate twists
(`PadicIntegersRingObj.smoothPurityIso_baseChange_upperStarIntegralTateTwistShiftIso`).

By the uniqueness of the lifts (`eq_of_isIntegralSmoothOrientation`), it suffices to show that
the base change of a lift for `f` is a lift for `f'`. Modulo `ℓⁿ`, read on the étale site, this
is the compatibility of the canonical finite orientations with the exceptional base change
(`Etale.dualizingComplexTwistShiftIso_baseChange`), through:
* the reduction of the canonical pullback of the shifted integral Tate twists
  (`ProEtale.CondensedRing.etaleReduction_map_upperStarIntegralTateTwistShiftIso`);
* the reduction of the exceptional base change map
  (`etaleReduction_map_upperShriekBaseChange_app_comp_etaleReductionUpperShriekIso`);
* the reduction of the unit comparison of the pullback
  (`etaleReduction_map_εIso_inv_comp_etaleReductionUnitIso_hom`).

## Implementation notes

The statements elaborated here and those of the reduction lemmas carry different proofs of
`Precoherent Profinite` inside the `MonObj` instances of the condensed rings; they are identified
by `normalize_precoherent` (run in the local context of the goal, `normalize_precoherent'`)
before rewriting, otherwise the kernel times out. The unit of
`Dᵇc(Y)⟦𝒪̲_E⟧` found by instance search and the one in the type of `η` of the pullback differ in
their monoidal structure instances, so the morphism `Rf'^!(η)` is stated with the source and
target given by the synthesized unit.
-/


@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [NeZero (ℓ : k)] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E]
  [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) {X X' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]

omit [NeZero (ℓ : k)] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The étale reading of the reduction, as the reading of the reduction of the morphism. -/
lemma etaleReduction_map {K L : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (φ : K ⟶ L) :
    (etaleReduction ℓ E n X).map φ =
      (finiteEtaleReading ℓ E n X).map ((boundedConstructibleIntegersModPowReduction X.left ℓ E
        n).map φ) :=
  rfl

/-- The canonical pullback identification `g^* 𝒪_{E,X}(d)[m] ≅ 𝒪_{E,X'}(d)[m]` of the shifted
integral Tate twists: the commutation of the pullback with the shift, followed by the shift of
`upperStarIntegralTateTwistBoundedConstructibleIso`. -/
noncomputable def upperStarIntegralTateTwistShiftIso (g : X' ⟶ X) (d : ℕ) (m : ℤ) :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).obj
        ((shiftFunctor _ m).obj (integralTateTwistBoundedConstructible ℓ E X.hom d)) ≅
      (shiftFunctor _ m).obj (integralTateTwistBoundedConstructible ℓ E X'.hom d) :=
  ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).commShiftIso m).app
      _ ≪≫
    (shiftFunctor _ m).mapIso (upperStarIntegralTateTwistBoundedConstructibleIso ℓ E g d)

/-- **The reduction modulo `ℓⁿ` of the canonical pullback of the shifted integral Tate twists**:
through the commutations of the reductions and of the étale readings with the shifts, the
reductions of the integral Tate twists and the commutation of the reduction with pullback, the
reduction of `g^* 𝒪_{E,X}(d)[m] ≅ 𝒪_{E,X'}(d)[m]` is the shift of the pullback identification
`Lg^* Λ_X(d) ≅ Λ_{X'}(d)` of the étale Tate twists. -/
theorem etaleReduction_map_upperStarIntegralTateTwistShiftIso (g : X' ⟶ X) (d : ℕ) (m : ℤ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X'.left :=
      HasInvertibleExponent.of_hom X'.hom
    (finiteEtaleReading ℓ E n X').map ((boundedConstructibleIntegersModPowReduction X'.left ℓ E
        n).map (upperStarIntegralTateTwistShiftIso ℓ E g d m).hom) ≫
      (finiteEtaleReading ℓ E n X').map (boundedConstructibleIntegersModPowReductionShiftIso ℓ E n
        X'.left (integralTateTwistBoundedConstructible ℓ E X'.hom d) m).hom ≫
      ((finiteEtaleReading ℓ E n X').commShiftIso m).hom.app _ ≫
      (etaleReductionIntegralTateTwistIso ℓ E n X' d).hom⟦m⟧' =
    (etaleReductionUpperStarIso ℓ E n g).hom.app
        ((shiftFunctor _ m).obj (integralTateTwistBoundedConstructible ℓ E X.hom d)) ≫
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left).map
        ((finiteEtaleReading ℓ E n X).map (boundedConstructibleIntegersModPowReductionShiftIso ℓ E
            n X.left (integralTateTwistBoundedConstructible ℓ E X.hom d) m).hom ≫
          ((finiteEtaleReading ℓ E n X).commShiftIso m).hom.app _ ≫
          (etaleReductionIntegralTateTwistIso ℓ E n X d).hom⟦m⟧') ≫
      (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        g.left).commShiftIso m).hom.app _ ≫
      (Etale.leftDerivedUpperStarTateObjectIso g.left d).hom⟦m⟧' := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X'.left :=
    HasInvertibleExponent.of_hom X'.hom
  have hU := etaleReductionUpperStarIso_hom_app_shift ℓ E n g
    (integralTateTwistBoundedConstructible ℓ E X.hom d) m
  have hT := etaleReduction_map_upperStarIntegralTateTwistBoundedConstructibleIso ℓ E n g d
  have hT' : (finiteEtaleReading ℓ E n X').map ((boundedConstructibleIntegersModPowReduction
        X'.left ℓ E n).map (upperStarIntegralTateTwistBoundedConstructibleIso ℓ E g d).hom) ≫
      (etaleReductionIntegralTateTwistIso ℓ E n X' d).hom =
      (etaleReductionUpperStarIso ℓ E n g).hom.app
          (integralTateTwistBoundedConstructible ℓ E X.hom d) ≫
        L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left).map
          (etaleReductionIntegralTateTwistIso ℓ E n X d).hom ≫
        (Etale.leftDerivedUpperStarTateObjectIso g.left d).hom := by
    rw [← hT, Iso.hom_inv_id_app_assoc]
    rfl
  have hN := (boundedConstructibleIntegersModPowReduction X'.left ℓ E n ⋙
    finiteEtaleReading ℓ E n X').commShiftIso_hom_naturality
      (upperStarIntegralTateTwistBoundedConstructibleIso ℓ E g d).hom m
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_map,
    boundedConstructibleIntegersModPowReduction_commShiftIso_hom_app, Category.assoc] at hN
  have hL := (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
    g.left)).commShiftIso_hom_naturality (etaleReductionIntegralTateTwistIso ℓ E n X d).hom m
  simp only [Functor.map_comp, Category.assoc] at hU
  rw [upperStarIntegralTateTwistShiftIso, Iso.trans_hom, Functor.map_comp, Functor.map_comp,
    Functor.mapIso_hom, Iso.app_hom, Category.assoc, reassoc_of% hN,
    ← Functor.map_comp (shiftFunctor _ m), hT', Functor.map_comp, Functor.map_comp,
    reassoc_of% hU]
  erw [← reassoc_of% hL]
  simp only [Functor.map_comp, Category.assoc]

/-- `normalize_precoherent`, run in the local context of the main goal, so that it can be used
after hypotheses have been introduced. -/
local elab "normalize_precoherent'" : tactic => Lean.Elab.Tactic.withMainContext do
  Lean.Elab.Tactic.evalTactic (← `(tactic| normalize_precoherent))

section BaseChange

attribute [local instance] HasCompactification.of_over

variable {ℓ} {Y Y' : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {F : PadicAlgCl.FiniteIntermediateField ℓ}
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (d : ℕ)
  [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension d f'.left]

open Functor.OplaxMonoidal in
/-- **Base change of the integral orientations lifting the canonical finite orientations**: for a
cartesian square `g' ≫ f = f' ≫ g` with `f`, `f'` smooth of pure relative dimension `d` and
orientations `φ : 𝒪_{E,X}(d)[2d] ⟶ Rf^! 𝒪_{E,Y}`, `ψ : 𝒪_{E,X'}(d)[2d] ⟶ Rf'^! 𝒪_{E,Y'}`
lifting the canonical finite orientations (`IsIntegralSmoothOrientation`), the pullback of `φ`
followed by the exceptional base change map `Lg'^* Rf^! ⟶ Rf'^! Lg^*` at the unit and by
`Rf'^!(Lg^* 𝒪_{E,Y} ⟶ 𝒪_{E,Y'})` is `ψ` precomposed with the canonical pullback identification
`g'^* 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X'}(d)[2d]` (`upperStarIntegralTateTwistShiftIso`). -/
theorem upperStar_map_comp_upperShriekBaseChange_of_isIntegralSmoothOrientation
    {φ : (shiftFunctor (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ F.val⟧) (2 * d : ℤ)).obj
        (integralTateTwistBoundedConstructible ℓ F.val X.hom d) ⟶
      (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ F.val f).obj (𝟙_ _)}
    {ψ : (shiftFunctor (Dᵇc(X'.left)⟦Profinite.padicIntegersRingObj ℓ F.val⟧) (2 * d : ℤ)).obj
        (integralTateTwistBoundedConstructible ℓ F.val X'.hom d) ⟶
      (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ F.val f').obj (𝟙_ _)}
    (hφ : IsIntegralSmoothOrientation ℓ F f d φ) (hψ : IsIntegralSmoothOrientation ℓ F f' d ψ) :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g').map φ ≫
        (PadicIntegersRingObj.upperShriekBaseChange ℓ F.val sq).app (𝟙_ _) ≫
        (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ F.val f').map
            (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj
              (𝟙_ _)) (Y := 𝟙_ _)
            (η (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g)) =
      (upperStarIntegralTateTwistShiftIso ℓ F.val g' d (2 * d)).hom ≫ ψ := by
  have key : IsIntegralSmoothOrientation ℓ F f' d
      ((upperStarIntegralTateTwistShiftIso ℓ F.val g' d (2 * d)).inv ≫
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g').map φ ≫
        (PadicIntegersRingObj.upperShriekBaseChange ℓ F.val sq).app (𝟙_ _) ≫
        (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ F.val f').map
            (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj
              (𝟙_ _)) (Y := 𝟙_ _)
            (η (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g))) := by
    intro n
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ F.val (n + 1)) X.left :=
      HasInvertibleExponent.of_hom X.hom
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ F.val (n + 1)) X'.left :=
      HasInvertibleExponent.of_hom X'.hom
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ F.val (n + 1)) Y.left :=
      HasInvertibleExponent.of_hom Y.hom
    have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ F.val (n + 1)) Y'.left :=
      HasInvertibleExponent.of_hom Y'.hom
    have F1 := etaleReduction_map_upperStarIntegralTateTwistShiftIso ℓ F.val (n + 1) g' d (2 * d)
    have F2 := (etaleReductionUpperStarIso ℓ F.val (n + 1) g').hom.naturality φ
    have F3 := hφ n
    have F4 := etaleReduction_map_upperShriekBaseChange_app_comp_etaleReductionUpperShriekIso ℓ
      F.val (n + 1) sq (etaleReductionLowerShriekBaseChangeCompatible_ofCompactification ℓ F
        (n + 1) sq _ _) (𝟙_ _)
    have F5 := (etaleReductionUpperShriekIso ℓ F.val (n + 1) f').hom.naturality
      (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj
        (𝟙_ _)) (Y := 𝟙_ _)
      (η (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g))
    have F6 := etaleReduction_map_εIso_inv_comp_etaleReductionUnitIso_hom ℓ F.val (n + 1) g
    have F7 := (Etale.rightDerivedUpperShriekBaseChangeMap (integersModPowCoeff.{u} ℓ F.val (n + 1))
      sq.overLeft).naturality (etaleReductionUnitIso ℓ F.val (n + 1) Y).hom
    have F8 := Etale.dualizingComplexTwistShiftIso_baseChange
      (integersModPowCoeff.{u} ℓ F.val (n + 1)) d sq.overLeft Y.hom Y'.hom
    have F9 := Etale.twistShiftConstantComplexBaseChangeIso_hom
      (integersModPowCoeff.{u} ℓ F.val (n + 1)) g'.left d
    rw [Etale.upperShriekBaseChangeMap_eq_rightDerivedUpperShriekBaseChangeMap] at F8
    rw [Functor.Monoidal.εIso_inv] at F6
    unfold Etale.constantComplex at F8
    simp only [Functor.comp_map] at F2 F5 F7
    have F6' : (etaleReduction ℓ F.val (n + 1) Y').map
          (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj
            (𝟙_ _)) (Y := 𝟙_ _)
          (η (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g)) ≫
        (etaleReductionUnitIso ℓ F.val (n + 1) Y').hom = _ := F6
    have hE0 : (etaleReductionSmoothOrientationIso ℓ F f d (n + 1)).hom ≫
        ((etaleReductionUpperShriekIso ℓ F.val (n + 1) f).app (𝟙_ _) ≪≫
          (Etale.rightDerivedUpperShriek _ f.left).mapIso
            (etaleReductionUnitIso ℓ F.val (n + 1) Y)).hom =
        ((shiftFunctor _ (2 * (d : ℤ))).mapIso
          (etaleReductionIntegralTateTwistIso ℓ F.val (n + 1) X d ≪≫ (λ_ _).symm)).hom ≫
        (Etale.dualizingComplexTwistShiftIso _ f.left d Y.hom).inv := by
      unfold etaleReductionSmoothOrientationIso
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have hE := (Iso.eq_comp_inv _).1 hE0
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
      at hE
    have hL : (etaleReduction ℓ F.val (n + 1) X).map φ ≫
        (etaleReductionUpperShriekIso ℓ F.val (n + 1) f).hom.app (𝟙_ _) ≫
        (Etale.rightDerivedUpperShriek _ f.left).map (etaleReductionUnitIso ℓ F.val (n + 1) Y).hom ≫
        (Etale.dualizingComplexTwistShiftIso _ f.left d Y.hom).hom =
        (finiteEtaleReading ℓ F.val (n + 1) X).map
            (boundedConstructibleIntegersModPowReductionShiftIso ℓ F.val (n + 1) X.left
              (integralTateTwistBoundedConstructible ℓ F.val X.hom d) (2 * d)).hom ≫
          ((finiteEtaleReading ℓ F.val (n + 1) X).commShiftIso (2 * (d : ℤ))).hom.app _ ≫
          (etaleReductionIntegralTateTwistIso ℓ F.val (n + 1) X d).hom⟦2 * (d : ℤ)⟧' ≫
          (λ_ _).inv⟦2 * (d : ℤ)⟧' := by
      change (finiteEtaleReading ℓ F.val (n + 1) X).map
        ((boundedConstructibleIntegersModPowReduction X.left ℓ F.val (n + 1)).map φ) ≫ _ = _
      revert F3 hE
      normalize_precoherent'
      intro F3 hE
      rw [F3, Category.assoc, Category.assoc, hE, Functor.map_comp]
    have hE0' : (etaleReductionSmoothOrientationIso ℓ F f' d (n + 1)).hom ≫
        ((etaleReductionUpperShriekIso ℓ F.val (n + 1) f').app (𝟙_ _) ≪≫
          (Etale.rightDerivedUpperShriek _ f'.left).mapIso
            (etaleReductionUnitIso ℓ F.val (n + 1) Y')).hom =
        ((shiftFunctor _ (2 * (d : ℤ))).mapIso
          (etaleReductionIntegralTateTwistIso ℓ F.val (n + 1) X' d ≪≫ (λ_ _).symm)).hom ≫
        (Etale.dualizingComplexTwistShiftIso _ f'.left d Y'.hom).inv := by
      unfold etaleReductionSmoothOrientationIso
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_mono ((etaleReductionUpperShriekIso ℓ F.val (n + 1) f').app (𝟙_ _) ≪≫
          (Etale.rightDerivedUpperShriek _ f'.left).mapIso
            (etaleReductionUnitIso ℓ F.val (n + 1) Y')).hom, Category.assoc, Category.assoc, hE0']
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv]
    simp only [Category.assoc, Functor.map_comp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    rw [← Functor.mapIso_inv, ← Functor.mapIso_inv, Iso.inv_comp_eq]
    simp only [Functor.mapIso_hom, Iso.symm_hom]
    revert F1
    normalize_precoherent'
    intro F1
    rw [reassoc_of% F1, ← etaleReduction_map, ← etaleReduction_map, ← etaleReduction_map]
    revert F2 F4 F5 F6' F7 F8 F9 hL
    normalize_precoherent'
    intro F2 F4 F5 F7 F8 F9 F6' hL
    rw [reassoc_of% F5, ← Functor.map_comp_assoc (Etale.rightDerivedUpperShriek _ f'.left), F6',
      Functor.map_comp (Etale.rightDerivedUpperShriek _ f'.left),
      Functor.map_comp (Etale.rightDerivedUpperShriek _ f'.left), Category.assoc, Category.assoc,
      reassoc_of% F4, ← reassoc_of% F7, F8, reassoc_of% F2, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [Category.assoc]
    rw [hL]
    unfold Etale.constantComplex at F9
    rw [← F9]
    simp only [Etale.twistShiftConstantComplexBaseChangeIso, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Etale.twistShiftConstantComplexIso, Etale.leftDerivedUpperStarTateShiftIso,
      Iso.app_hom, Etale.derivedTensorLeftUnitor, Functor.mapIso_inv, Functor.map_comp,
      Category.assoc]
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← eq_of_isIntegralSmoothOrientation ℓ F f' d key hψ, Iso.hom_inv_id_assoc]

end BaseChange

end AlgebraicGeometry.ProEtale.CondensedRing

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Functor.OplaxMonoidal

attribute [local instance] boundedConstructibleBraiding

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)
  {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- **Compatibility of smooth purity with base change, for the canonical identification of the
Tate twists**, with coefficients in `𝒪_E`: for a cartesian square with `f`, `f'` smooth of pure
relative dimension `d` whose canonical finite orientations are compatible with the reduction
transitions (`CanonicalIntegralOrientationCompatible`), the exceptional base change map `β`
satisfies `β ∘ g'^* γ_f(K) = γ_{f'}(g^* K)`, the sources being identified by the tensor structure
of `g'^*`, the comparison `g'^* f^* ≅ f'^* g^*` and the canonical pullback identification
`g'^* 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X'}(d)[2d]` (`upperStarIntegralTateTwistShiftIso`). This makes the
isomorphism `τ` of `smoothPurityIso_baseChange` explicit. -/
theorem smoothPurityIso_baseChange_upperStarIntegralTateTwistShiftIso (sq : IsPullback g' f' f g)
    (d : ℕ) [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension d f'.left]
    (hf : CanonicalIntegralOrientationCompatible ℓ E f d)
    (hf' : CanonicalIntegralOrientationCompatible ℓ E f' d)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g').map
        ((smoothPurityIso ℓ E f d).hom.app K) ≫
      (upperShriekBaseChange ℓ E.val sq).app K =
    δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g')
        ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).obj K)
        (boundedConstructibleTateTwist ℓ E X d (2 * d)) ≫
      ((boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E.val) ℓ
        sq.toCommSq).inv.app K ▷ _) ≫
      ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f').obj
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj K) ◁
        (upperStarIntegralTateTwistShiftIso ℓ E.val g' d (2 * d)).hom) ≫
      (smoothPurityIso ℓ E f' d).hom.app
        ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj K) := by
  have h₁ := map_upperShriekUnitTensorMap_comp_upperShriekBaseChange ℓ E.val sq
    (pfBaseChange_boundedConstructibleExceptionalProjection ℓ E.val sq) K
  have h₂ := smoothPurityIso_hom_app ℓ E f d K
  have h₃ := smoothPurityIso_hom_app ℓ E f' d
    ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj K)
  refine map_whiskerLeft_comp_comp_eq _ _ _ _ _ _ _ _ _ h₂ h₃ h₁ ?_
  exact (upperStar_map_comp_upperShriekBaseChange_of_isIntegralSmoothOrientation sq d
    (isIntegralSmoothOrientation_smoothOrientation ℓ E f d hf)
    (isIntegralSmoothOrientation_smoothOrientation ℓ E f' d hf')).symm

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
