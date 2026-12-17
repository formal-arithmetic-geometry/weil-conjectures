/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarShift
public import WeilConjectures.WeilSheaf.SmoothPurityEtaleTateReduction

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

end AlgebraicGeometry.ProEtale.CondensedRing
