/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedTateMapClassFrame

/-!
# The derived map of an Ext class, transported to a frame

Let `i : D ⟶ T` be a closed immersion and `κ ∈ Ext²(i_* Λ_D, μₙ ⊗ Λ)`. The derived map
`R i_* Λ_D ⟶ Λ_T(1)[2]` of `κ` is `AlgebraicGeometry.Etale.supportedExtTateCore`; for a frame
`F = (e : U ⟶ T, f)` of `i`, its transport along the proper base change isomorphism
`Le^* R i_* ≅ R i'_* Lg^*` and `Le^* (Λ_T(1)[2]) ≅ Λ_U(1)[2]` is
`AlgebraicGeometry.Etale.frameDerivedMap`. Both are recorded as definitions, so that statements
about them are checked without unfolding the derived functors.

## Main statements

- `AlgebraicGeometry.Etale.supportedExtTateMap_frame_of_frameDerivedMap`
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace AlgebraicGeometry.Etale

open Scheme

section SupportedClass

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]
  {T D : Scheme.{u}} [HasInvertibleExponent Λ T] (i : D ⟶ T) [IsClosedImmersion i]

/-- The derived map `R i_* Λ_D ⟶ Λ_T(1)[2]` of an Ext class `κ`, read into the Tate object. -/
noncomputable def supportedExtTateCore
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    (ordinaryFinitePushforward Λ i).obj (ordinaryFiniteUnit Λ D) ⟶ (tateObject Λ T 1)⟦(2 : ℤ)⟧ :=
  supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
    (ordinaryFiniteConstant Λ D) _ κ ≫
    (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧'

omit [Finite Λ] in
/-- `AlgebraicGeometry.Etale.supportedExtTateMap` through `R i_* Λ_D ≅ Ri_! Λ_D`. -/
theorem supportedExtTateMap_eq_supportedExtTateCore
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    supportedExtTateMap Λ i κ =
      (ordinaryFinitePushforwardUnitIso Λ i).inv ≫ supportedExtTateCore Λ i κ :=
  rfl

/-- The derived map of an Ext class `κ`, transported to a frame along the proper base change
isomorphism `Le^* R i_* ≅ R i'_* Lg^*` and `Le^* (Λ_T(1)[2]) ≅ Λ_U(1)[2]`. -/
noncomputable def frameDerivedMap (F : i.EtaleFrame 1)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).obj
        (ordinaryFiniteUnit Λ (F.U.zeroLocusSubscheme (Set.range F.f))) ⟶
      (tateObject Λ F.U 1)⟦(2 : ℤ)⟧ :=
  (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
      (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
    (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) ≫
    (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map (supportedExtTateCore Λ i κ) ≫
    (leftDerivedUpperStarTateShiftIso Λ F.e ((1 : ℕ) : ℤ)).hom

/-- If the transported derived map of `κ` is the derived map of `κ'`, then the transport of
`AlgebraicGeometry.Etale.supportedExtTateMap` of `κ` is that of `κ'`. -/
theorem supportedExtTateMap_frame_of_frameDerivedMap (F : i.EtaleFrame 1)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (κ' : Ext ((lowerStar (ModuleCat.{u + 1} Λ) (F.U.zeroLocusSubschemeι (Set.range F.f))).obj
        (ordinaryFiniteConstant Λ (F.U.zeroLocusSubscheme (Set.range F.f))))
      (Scheme.finiteEtaleTateLine F.U (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (h : frameDerivedMap Λ i F κ = supportedExtTateCore Λ _ κ') :
    (ordinaryFinitePushforwardUnitIso Λ _).inv ≫
        (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
          (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
        (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) ≫
        (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
          ((ordinaryFinitePushforwardUnitIso Λ i).hom ≫ supportedExtTateMap Λ i κ) ≫
        (leftDerivedUpperStarTateShiftIso Λ F.e ((1 : ℕ) : ℤ)).hom =
      supportedExtTateMap Λ _ κ' := by
  rw [supportedExtTateMap_eq_supportedExtTateCore, supportedExtTateMap_eq_supportedExtTateCore,
    Iso.hom_inv_id_assoc, ← h]
  rfl

section Cached

-- Folding lemmas, elaborated with the instances cached in `DerivedCategoryModule`.
attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian

omit [Finite Λ] in
/-- Folding `AlgebraicGeometry.Etale.supportedExtTateCore`, with the instances cached in
`DerivedCategoryModule`. -/
theorem supportedExtTateCore_eq_cached
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
        (ordinaryFiniteConstant Λ D) _ κ ≫
      (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧' =
      supportedExtTateCore Λ i κ :=
  rfl

/-- Folding `AlgebraicGeometry.Etale.frameDerivedMap`, with the instances cached in
`DerivedCategoryModule`. -/
theorem frameDerivedMap_eq_cached (F : i.EtaleFrame 1)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
          (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
        (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) ≫
        (ordinaryFinitePullback Λ F.e).map
          (supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
            (ordinaryFiniteConstant Λ D) _ κ ≫
            (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧') ≫
        (leftDerivedUpperStarTateShiftIso Λ F.e 1).hom =
      frameDerivedMap Λ i F κ :=
  rfl

end Cached

end SupportedClass

end AlgebraicGeometry.Etale
