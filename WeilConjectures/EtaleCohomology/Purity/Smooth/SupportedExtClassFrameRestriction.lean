/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.CartierKummerChernReduction
public import WeilConjectures.AlgebraicGeometry.OrdinaryProperUnitInverseExchange
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteUnitPullbackNormalization
public import WeilConjectures.SixFunctors.Etale.Derived.LocalizationBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionMonoidal

/-!
# Restricting the class with supports of an Ext class to a frame

Let `i : D ⟶ T` be a closed immersion and `κ ∈ Ext²(i_* Λ_D, μₙ ⊗ Λ)`, with class with supports
`AlgebraicGeometry.Etale.supportedExtClass`. For a frame `F = (e : U ⟶ T, f)` of `i`, with
`i' : Z' = V(f) ⟶ U`, we reduce the restriction of `supportedExtClass Λ i κ` to the frame to a
comparison of the derived maps of the Ext classes: if the derived map of `κ'` is the transport
of the derived map of `κ` along the proper base change isomorphism `Le^* R i_* ≅ R i'_* Lg^*`,
then `frameRestriction Λ F (supportedExtClass Λ i κ) = supportedExtClass Λ i' κ'`.

## Main statements

- `AlgebraicGeometry.Etale.rightDerivedLowerShriek_hom_ext_of_comp_counit`: morphisms
  `Ri_! B ⟶ Ri_! Ri^! L` are determined by their composite with the counit.
- `AlgebraicGeometry.Etale.frameRestriction_supportedExtClass_of_derivedMap`
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace AlgebraicGeometry.Etale

open Scheme

/-- Morphisms `Ri_! B ⟶ Ri_! Ri^! L` out of an object supported on the closed subscheme are
determined by their composite with the counit of `Ri_! ⊣ Ri^!`. -/
theorem rightDerivedLowerShriek_hom_ext_of_comp_counit (Λ : Type (u + 1)) [CommRing Λ]
    [Finite Λ] {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {B : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {φ₁ φ₂ : (R(i)_![ModuleCat.{u + 1} Λ]).obj B ⟶
      (R(i)_![ModuleCat.{u + 1} Λ]).obj ((R(i)^![Λ]).obj L)}
    (h : φ₁ ≫ (rightDerivedUpperShriekAdjunction Λ i).counit.app L =
      φ₂ ≫ (rightDerivedUpperShriekAdjunction Λ i).counit.app L) :
    φ₁ = φ₂ :=
  (existsUnique_comp_counit_of_isZero Λ i i.openComplement.ι
    i.range_eq_compl_range_openComplement_ι
    (isZero_leftDerivedUpperStar_obj_rightDerivedLowerShriek_of_disjoint
      (ModuleCat.{u + 1} Λ) i i.openComplement.ι
      (by rw [i.range_eq_compl_range_openComplement_ι]; exact disjoint_compl_left)
      i.openComplement.ι subset_rfl B) _).unique h rfl

/-- The identification `Λ_U ≅ Le^* Λ_X` of the constant complexes, read through the
single-degree models of the constant complexes. -/
theorem leftDerivedUpperStarConstantComplexIso_inv_comp_ordinaryFiniteUnitPullback
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (leftDerivedUpperStarConstantComplexIso Λ f).inv ≫
        (ordinaryFinitePullback Λ f).map (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) Y).inv ≫
        (ordinaryFiniteUnitPullback Λ f).hom =
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) X).inv := by
  have e : (leftDerivedUpperStarConstantComplexIso Λ f).hom =
      (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom :=
    leftDerivedUpperStarOplaxMonoidal_η (ModuleCat.{u + 1} Λ) f
  rw [Iso.inv_comp_eq, ← cancel_mono (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) X).hom,
    Category.assoc, Category.assoc, ordinaryFiniteUnitPullback_hom_unit, Iso.inv_hom_id,
    Category.comp_id, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, e]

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
  have hu := (Iso.inv_comp_eq _).1
    (SfP1Transport.constantUnit_inverseProperExchange Λ F.isPullback).symm
  have hL : (leftDerivedUpperStarConstantComplexIso Λ F.e).inv ≫
      (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
        (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫
      (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map (supportedDerivedUnit Λ i) =
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) F.U).inv ≫
        supportedDerivedUnit Λ (F.U.zeroLocusSubschemeι (Set.range F.f)) ≫
        (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
          (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
        (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) := by
    rw [← leftDerivedUpperStarConstantComplexIso_inv_comp_ordinaryFiniteUnitPullback Λ F.e,
      Category.assoc, Category.assoc]
    exact congrArg (fun k ↦ (leftDerivedUpperStarConstantComplexIso Λ F.e).inv ≫
      (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
        (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫ k) hu
  rw [frameRestriction, restrictSupportedClass, supportedExtClass, supportedExtClass]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hL]
  refine congrArg (fun k ↦ _ ≫ _ ≫ k) ?_
  rw [← Iso.inv_comp_eq]
  refine rightDerivedLowerShriek_hom_ext_of_comp_counit Λ _ ?_
  have k := congrArg (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
    (map_homEquiv_supportedExtTateMap_comp_counit Λ i κ)
  rw [Functor.map_comp] at k
  simp only [Category.assoc, supportedRestriction_comp_counit]
  erw [reassoc_of% k, map_homEquiv_supportedExtTateMap_comp_counit Λ _ κ']
  rw [supportedExtTateMap, supportedExtTateMap, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
  exact congrArg (fun k ↦ _ ≫ k) h

end SupportedClass

end AlgebraicGeometry.Etale
