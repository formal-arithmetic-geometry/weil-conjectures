/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedTateMapClassFrame

/-!
# The restriction to a frame of the class with supports of a Tate map

Let `i : D ⟶ T` be a closed immersion and `F = (e : U ⟶ T, f)` a frame of `i`, with
`i' : Z' = V(f) ⟶ U`. The restriction to `F` of the class with supports
`AlgebraicGeometry.Etale.supportedTateMapClass` of a morphism `φ : Ri_! Λ_D ⟶ Λ_T(1)[2]` is the
class with supports of the transport of `φ` along the proper base change isomorphism
`Le^* R i_* ≅ R i'_* Lg^*`.

## Main statements

- `AlgebraicGeometry.Etale.frameRestriction_supportedTateMapClass`
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace AlgebraicGeometry.Etale

open Scheme

section SupportedClass

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]
  {T D : Scheme.{u}} [HasInvertibleExponent Λ T] (i : D ⟶ T) [IsClosedImmersion i]

/-- The unfolded restriction to a frame of the class with supports of `φ` is the class with
supports of the transport of `φ`. -/
theorem comp_supportedRestriction_eq_supportedTateMapClass (F : i.EtaleFrame 1)
    (φ : (R(i)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ D) ⟶ (tateObject Λ T 1)⟦(2 : ℤ)⟧) :
    (leftDerivedUpperStarConstantComplexIso Λ F.e).inv ≫
        (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
          (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫
        (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map (supportedDerivedUnit Λ i) ≫
        (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
          (ordinaryFinitePushforwardUnitIso Λ i).hom ≫
        (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
          ((R(i)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekAdjunction Λ i).homEquiv _
            ((tateObject Λ T 1)⟦(2 : ℤ)⟧) φ)) ≫
        supportedRestriction Λ F.e i (F.U.zeroLocusSubschemeι (Set.range F.f)) F.toZ
          F.isPullback ((tateObject Λ T ((1 : ℕ) : ℤ))⟦2 * ((1 : ℕ) : ℤ)⟧)
          ((tateObject Λ F.U ((1 : ℕ) : ℤ))⟦2 * ((1 : ℕ) : ℤ)⟧)
          (leftDerivedUpperStarTateShiftIso Λ F.e ((1 : ℕ) : ℤ)) =
      supportedTateMapClass Λ (F.U.zeroLocusSubschemeι (Set.range F.f))
        ((ordinaryFinitePushforwardUnitIso Λ _).inv ≫
          (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
            (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
          (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) ≫
          (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
            ((ordinaryFinitePushforwardUnitIso Λ i).hom ≫ φ) ≫
          (leftDerivedUpperStarTateShiftIso Λ F.e ((1 : ℕ) : ℤ)).hom) := by
  rw [supportedTateMapClass, reassoc_of% leftDerivedUpperStar_map_supportedDerivedUnit_frame]
  refine congrArg (fun k ↦ _ ≫ _ ≫ k) ?_
  rw [← Iso.inv_comp_eq]
  refine rightDerivedLowerShriek_hom_ext_of_comp_counit Λ _ ?_
  simp only [Functor.map_comp, Category.assoc, supportedRestriction_comp_counit]
  erw [Adjunction.map_map_homEquiv_comp_map_counit, Adjunction.map_homEquiv_comp_counit]

/-- The restriction to a frame of the class with supports of a morphism `φ : Ri_! Λ_D ⟶ Λ_T(1)[2]`
is the class with supports of the transport of `φ` along the proper base change isomorphism
and `Le^* (Λ_T(1)[2]) ≅ Λ_U(1)[2]`. -/
theorem frameRestriction_supportedTateMapClass (F : i.EtaleFrame 1)
    (φ : (R(i)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ D) ⟶ (tateObject Λ T 1)⟦(2 : ℤ)⟧) :
    frameRestriction Λ F (supportedTateMapClass Λ i φ) =
      supportedTateMapClass Λ (F.U.zeroLocusSubschemeι (Set.range F.f))
        ((ordinaryFinitePushforwardUnitIso Λ _).inv ≫
          (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
            (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
          (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) ≫
          (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
            ((ordinaryFinitePushforwardUnitIso Λ i).hom ≫ φ) ≫
          (leftDerivedUpperStarTateShiftIso Λ F.e ((1 : ℕ) : ℤ)).hom) := by
  rw [frameRestriction_supportedTateMapClass_eq_comp,
    comp_supportedRestriction_eq_supportedTateMapClass]

end SupportedClass

end AlgebraicGeometry.Etale
