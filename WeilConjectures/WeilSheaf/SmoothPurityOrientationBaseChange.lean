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

/-!
# Base change of the canonical integral orientation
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

section BaseChange

attribute [local instance] HasCompactification.of_over

variable {ℓ} {Y Y' : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {F : PadicAlgCl.FiniteIntermediateField ℓ}
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (d : ℕ)
  [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension d f'.left]

open Functor.OplaxMonoidal in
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
            (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj (𝟙_ _))
            (η (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g)) =
      (upperStarIntegralTateTwistShiftIso ℓ F.val g' d (2 * d)).hom ≫ ψ := by
  have key : IsIntegralSmoothOrientation ℓ F f' d
      ((upperStarIntegralTateTwistShiftIso ℓ F.val g' d (2 * d)).inv ≫
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g').map φ ≫
        (PadicIntegersRingObj.upperShriekBaseChange ℓ F.val sq).app (𝟙_ _) ≫
        (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ F.val f').map
            (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj (𝟙_ _))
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
      (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj (𝟙_ _))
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
          (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj (𝟙_ _))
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
      normalize_precoherent
      intro F3 hE
      rw [F3, Category.assoc, Category.assoc, hE, Functor.map_comp]
    have main : (etaleReduction ℓ F.val (n + 1) X').map
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g').map φ) ≫
        (etaleReduction ℓ F.val (n + 1) X').map
          ((PadicIntegersRingObj.upperShriekBaseChange ℓ F.val sq).app (𝟙_ _)) ≫
        (etaleReduction ℓ F.val (n + 1) X').map
          ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ F.val f').map
              (X := (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g).obj (𝟙_ _))
              (η (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ F.val) ℓ g))) ≫
        (etaleReductionUpperShriekIso ℓ F.val (n + 1) f').hom.app _ ≫
        (Etale.rightDerivedUpperShriek _ f'.left).map
          (etaleReductionUnitIso ℓ F.val (n + 1) Y').hom ≫
        (Etale.dualizingComplexTwistShiftIso _ f'.left d Y'.hom).hom =
      (finiteEtaleReading ℓ F.val (n + 1) X').map ((boundedConstructibleIntegersModPowReduction
          X'.left ℓ F.val (n + 1)).map (upperStarIntegralTateTwistShiftIso ℓ F.val g' d (2 * d)).hom) ≫
        (finiteEtaleReading ℓ F.val (n + 1) X').map
          (boundedConstructibleIntegersModPowReductionShiftIso ℓ F.val (n + 1) X'.left
            (integralTateTwistBoundedConstructible ℓ F.val X'.hom d) (2 * d)).hom ≫
        ((finiteEtaleReading ℓ F.val (n + 1) X').commShiftIso (2 * (d : ℤ))).hom.app _ ≫
        (etaleReductionIntegralTateTwistIso ℓ F.val (n + 1) X' d).hom⟦2 * (d : ℤ)⟧' ≫
        (λ_ (Etale.tateObject (integersModPowCoeff.{u} ℓ F.val (n + 1)) X'.left d)).inv⟦2 * (d : ℤ)⟧' := by
      rw [reassoc_of% F5, ← Functor.map_comp_assoc (Etale.rightDerivedUpperShriek _ f'.left), F6']
      rw [Functor.map_comp (Etale.rightDerivedUpperShriek _ f'.left),
        Functor.map_comp (Etale.rightDerivedUpperShriek _ f'.left), Category.assoc, Category.assoc]
      have F4r := reassoc_of% F4
      revert F4r
      normalize_precoherent
      intro F4r
      rw [F4r, ← reassoc_of% F7, F8]
      have F2r := reassoc_of% F2
      revert F2r
      normalize_precoherent
      intro F2r
      rw [F2r]
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      simp only [Category.assoc]
      revert hL
      normalize_precoherent
      intro hL
      rw [hL]
      unfold Etale.constantComplex at F9
      rw [← F9]
      simp only [Etale.twistShiftConstantComplexBaseChangeIso, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, Etale.twistShiftConstantComplexIso, Etale.leftDerivedUpperStarTateShiftIso,
        Iso.app_hom, Etale.derivedTensorLeftUnitor, Functor.mapIso_inv, Functor.map_comp,
        Category.assoc]
      revert F1
      normalize_precoherent
      intro F1
      rw [reassoc_of% F1]
      simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    sorry
  rw [← eq_of_isIntegralSmoothOrientation ℓ F f' d key hψ, Iso.hom_inv_id_assoc]

end BaseChange

end AlgebraicGeometry.ProEtale.CondensedRing
