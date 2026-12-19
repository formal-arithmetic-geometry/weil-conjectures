/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteExtPullbackComparison
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassFrameRestriction

/-!
# The derived-map hypothesis of the frame restriction from an abelian Ext equation

Let `F = (e : U ⟶ T, f)` be a frame of a closed immersion `i : D ⟶ T`, with
`i' : Z' ⟶ U` the zero locus of `f`. Suppose that the Ext classes `κ` and `κ'` satisfy the
abelian equation `E ∘ κ' = ℓ ∘ e^* κ` for morphisms `E : e^* i_* Λ_D ⟶ i'_* Λ_{Z'}` and
`ℓ : e^* μ_T ⊗ Λ ⟶ μ_U ⊗ Λ`. If `E` is the abelian form of the proper base change
`Le^* R i_* ≅ R i'_* Lg^*` on the constant sheaf and `ℓ` is the abelian form of the Tate-twist
identification `Le^* Λ_T(1) ≅ Λ_U(1)`, then the hypothesis of
`AlgebraicGeometry.Etale.frameRestriction_supportedExtClass_of_derivedMap` holds.

## Main statements

- `AlgebraicGeometry.Etale.frameRestriction_derivedMap_of_ext`
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace AlgebraicGeometry.Etale

-- Elaborate with the instances cached in `DerivedCategoryModule`, as `ordinaryFinitePullback`
-- and `ordinaryFiniteSinglePullbackIso` are: the kernel then compares the derived functors term
-- for term instead of unfolding them.
attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]
  {T D : Scheme.{u}} [HasInvertibleExponent Λ T] (i : D ⟶ T) [IsClosedImmersion i]

/-- The derived-map hypothesis of
`AlgebraicGeometry.Etale.frameRestriction_supportedExtClass_of_derivedMap`, from an abelian Ext
equation `E ∘ κ' = ℓ ∘ e^* κ` whose morphisms `E` and `ℓ` are the abelian forms of the proper
base change on the constant sheaf and of the Tate-twist identification. -/
theorem frameRestriction_derivedMap_of_ext (F : i.EtaleFrame 1)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (κ' : Ext ((lowerStar (ModuleCat.{u + 1} Λ) (F.U.zeroLocusSubschemeι (Set.range F.f))).obj
        (ordinaryFiniteConstant Λ (F.U.zeroLocusSubscheme (Set.range F.f))))
      (Scheme.finiteEtaleTateLine F.U (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (E : (upperStar (ModuleCat.{u + 1} Λ) F.e).obj
        ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D)) ⟶
      (lowerStar (ModuleCat.{u + 1} Λ) (F.U.zeroLocusSubschemeι (Set.range F.f))).obj
        (ordinaryFiniteConstant Λ (F.U.zeroLocusSubscheme (Set.range F.f))))
    (ℓ : (upperStar (ModuleCat.{u + 1} Λ) F.e).obj
        (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) ⟶
      Scheme.finiteEtaleTateLine F.U (ringChar Λ) Λ ringChar.Nat.cast_ringChar)
    (hext : (Ext.mk₀ E).comp κ' (zero_add 2) =
      (κ.mapExactFunctor (upperStar (ModuleCat.{u + 1} Λ) F.e)).comp (Ext.mk₀ ℓ) (add_zero 2))
    (hE : (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
          (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
        (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) ≫
        (ordinaryFinitePullback Λ F.e).map
          ((lowerStar (ModuleCat.{u + 1} Λ) i).singleFunctorCompRightDerivedFunctorIso.hom.app
            (ordinaryFiniteConstant Λ D)) ≫
        (ordinaryFiniteSinglePullbackIso Λ F.e).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map E =
      (lowerStar (ModuleCat.{u + 1} Λ)
        (F.U.zeroLocusSubschemeι (Set.range F.f))).singleFunctorCompRightDerivedFunctorIso.hom.app
          (ordinaryFiniteConstant Λ _))
    (hℓ : (ordinaryFinitePullback Λ F.e).map
          (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv ≫
        (leftDerivedUpperStarTateObjectIso F.e 1).hom =
      (ordinaryFiniteSinglePullbackIso Λ F.e).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map ℓ ≫
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv) :
    (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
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
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧' := by
  have hh := congrArg Ext.hom hext
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at hh
  unfold supportedExactDerivedMap
  rw [leftDerivedUpperStarTateShiftIso]
  simp only [Functor.map_comp, Category.assoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  have hn := Functor.commShiftIso_hom_naturality
    (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor
    (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv (2 : ℤ)
  have hs := congrArg (fun k ↦ k⟦(2 : ℤ)⟧') hℓ
  simp only [Functor.map_comp] at hs
  rw [← hE]
  simp only [Category.assoc]
  rw [reassoc_of% hh, ← reassoc_of% (ordinaryFinitePullback_map_ext_hom Λ F.e κ)]
  have key : (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
        ((tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧') ≫
      ((upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.commShiftIso (2 : ℤ)).hom.app
        (tateObject Λ T 1) ≫ (leftDerivedUpperStarTateObjectIso F.e 1).hom⟦(2 : ℤ)⟧' =
      ((upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.commShiftIso (2 : ℤ)).hom.app
          _ ≫ ((ordinaryFiniteSinglePullbackIso Λ F.e).hom.app _)⟦(2 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor _ 0).map ℓ)⟦(2 : ℤ)⟧' ≫
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧' := by
    rw [reassoc_of% hn]
    exact congrArg (_ ≫ ·) hs
  exact congrArg (fun k ↦ _ ≫ _ ≫ _ ≫ _ ≫ k) key

end AlgebraicGeometry.Etale
