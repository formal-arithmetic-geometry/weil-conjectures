/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtTateCoreFrame
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedTateMapClassFrameTransport

/-!
# Restricting the class with supports of an Ext class to a frame

Let `i : D ⟶ T` be a closed immersion and `κ ∈ Ext²(i_* Λ_D, μₙ ⊗ Λ)`, with class with supports
`AlgebraicGeometry.Etale.supportedExtClass`. For a frame `F = (e : U ⟶ T, f)` of `i`, with
`i' : Z' = V(f) ⟶ U`, we reduce the restriction of `supportedExtClass Λ i κ` to the frame to a
comparison of the derived maps of the Ext classes: if the derived map of `κ'` is the transport
of the derived map of `κ` along the proper base change isomorphism `Le^* R i_* ≅ R i'_* Lg^*`,
then `frameRestriction Λ F (supportedExtClass Λ i κ) = supportedExtClass Λ i' κ'`.

## Main statements

- `AlgebraicGeometry.Etale.frameRestriction_supportedExtClass_of_derivedMap`
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace AlgebraicGeometry.Etale

open Scheme

section SupportedClass

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]
  {T D : Scheme.{u}} [HasInvertibleExponent Λ T] (i : D ⟶ T) [IsClosedImmersion i]

/-- `Ri_!` of the adjoint of the morphism `Ri_! Λ_D ⟶ Λ_T(1)[2]` of `κ`, followed by the counit,
is that morphism. -/
theorem map_homEquiv_supportedExtTateMap_comp_counit
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    (R(i)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekAdjunction Λ i).homEquiv
      _ _ (supportedExtTateMap Λ i κ)) ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app ((tateObject Λ T 1)⟦(2 : ℤ)⟧) =
      supportedExtTateMap Λ i κ :=
  ((rightDerivedUpperShriekAdjunction Λ i).homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)

-- Elaborated with the instances cached in `DerivedCategoryModule`, like
-- `AlgebraicGeometry.Etale.frameRestriction_derivedMap_of_ext`, whose conclusion is `h`.
attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian in
/-- **Restriction of `AlgebraicGeometry.Etale.supportedExtClass` to a frame.** Let
`F = (e : U ⟶ T, f)` be a frame of `i`, with `i' : Z' ⟶ U` the zero locus of `f` and
`g : Z' ⟶ D`. If the derived map of `κ'` is the transport of the derived map of `κ` along the
proper base change isomorphism `Le^* R i_* ≅ R i'_* Lg^*` and `Le^* (Λ_T(1)[2]) ≅ Λ_U(1)[2]`,
then the class with supports of `κ` restricts on the frame to the class with supports
of `κ'`. -/
theorem frameRestriction_supportedExtClass_of_derivedMap (F : i.EtaleFrame 1)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (κ' : Ext ((lowerStar (ModuleCat.{u + 1} Λ) (F.U.zeroLocusSubschemeι (Set.range F.f))).obj
        (ordinaryFiniteConstant Λ (F.U.zeroLocusSubscheme (Set.range F.f))))
      (Scheme.finiteEtaleTateLine F.U (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (h : (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
          (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
        (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) ≫
        (ordinaryFinitePullback Λ F.e).map
          (supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
            (ordinaryFiniteConstant Λ D) _ κ ≫
            (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧') ≫
        (leftDerivedUpperStarTateShiftIso Λ F.e 1).hom =
      supportedExactDerivedMap
          (lowerStar (ModuleCat.{u + 1} Λ) (F.U.zeroLocusSubschemeι (Set.range F.f)))
          (ordinaryFiniteConstant Λ _) _ κ' ≫
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧') :
    frameRestriction Λ F (supportedExtClass Λ i κ) =
      supportedExtClass Λ (F.U.zeroLocusSubschemeι (Set.range F.f)) κ' := by
  rw [supportedExtClass_eq_supportedTateMapClass, supportedExtClass_eq_supportedTateMapClass,
    frameRestriction_supportedTateMapClass]
  refine congrArg (supportedTateMapClass Λ _) ?_
  rw [frameDerivedMap_eq_cached, supportedExtTateCore_eq_cached] at h
  exact supportedExtTateMap_frame_of_frameDerivedMap Λ i F κ κ' h

end SupportedClass

end AlgebraicGeometry.Etale
