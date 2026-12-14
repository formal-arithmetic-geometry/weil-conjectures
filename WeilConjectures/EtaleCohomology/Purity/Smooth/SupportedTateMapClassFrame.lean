/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.KunnethMap
public import WeilConjectures.EtaleCohomology.Purity.Smooth.CartierKummerChernReduction
public import WeilConjectures.AlgebraicGeometry.OrdinaryProperUnitInverseExchange
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteUnitPullbackNormalization
public import WeilConjectures.SixFunctors.Etale.Derived.LocalizationBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionMonoidal

/-!
# Restricting the class with supports of a Tate map to a frame

Let `i : D ⟶ T` be a closed immersion. For a morphism `φ : Ri_! Λ_D ⟶ Λ_T(1)[2]`, its class with
supports `AlgebraicGeometry.Etale.supportedTateMapClass` is the unit `Λ_T ⟶ R i_* Λ_D ≅ Ri_! Λ_D`
followed by `Ri_!` of the adjoint of `φ`. For a frame `F = (e : U ⟶ T, f)` of `i`, with
`i' : Z' = V(f) ⟶ U`, the restriction of this class to the frame is the class with supports of
the transport of `φ` along the proper base change isomorphism `Le^* R i_* ≅ R i'_* Lg^*`.

## Main statements

- `AlgebraicGeometry.Etale.rightDerivedLowerShriek_hom_ext_of_comp_counit`: morphisms
  `Ri_! B ⟶ Ri_! Ri^! L` are determined by their composite with the counit.
- `AlgebraicGeometry.Etale.frameRestriction_supportedTateMapClass`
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

/-- `L.map` of `F.map` of the adjoint of `φ`, followed by `L.map` of the counit, is `L.map φ`. -/
theorem _root_.CategoryTheory.Adjunction.map_map_homEquiv_comp_map_counit {C E B : Type*}
    [Category C] [Category E] [Category B] {F : C ⥤ E} {G : E ⥤ C} (adj : F ⊣ G) (L : E ⥤ B)
    {X : C} {Y : E} (φ : F.obj X ⟶ Y) {Z : B} (t : L.obj Y ⟶ Z) :
    L.map (F.map (adj.homEquiv X Y φ)) ≫ L.map (adj.counit.app Y) ≫ t = L.map φ ≫ t := by
  rw [← L.map_comp_assoc, adj.map_homEquiv_comp_counit]

section SupportedClass

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]
  {T D : Scheme.{u}} [HasInvertibleExponent Λ T] (i : D ⟶ T) [IsClosedImmersion i]

/-- The class with supports `Λ_T ⟶ Ri_! Ri^! (Λ_T(1)[2])` of a morphism
`φ : Ri_! Λ_D ⟶ Λ_T(1)[2]`: the unit `Λ_T ⟶ R i_* Λ_D ≅ Ri_! Λ_D` followed by `Ri_!` of the
adjoint of `φ`. -/
noncomputable def supportedTateMapClass
    (φ : (R(i)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ D) ⟶ (tateObject Λ T 1)⟦(2 : ℤ)⟧) :
    constantComplex Λ T ⟶ (R(i)_![ModuleCat.{u + 1} Λ]).obj
      ((R(i)^![Λ]).obj ((tateObject Λ T 1)⟦2 * ((1 : ℕ) : ℤ)⟧)) :=
  (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫ supportedDerivedUnit Λ i ≫
    (ordinaryFinitePushforwardUnitIso Λ i).hom ≫
      (R(i)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ i).homEquiv _ ((tateObject Λ T 1)⟦(2 : ℤ)⟧) φ)

/-- `AlgebraicGeometry.Etale.supportedExtClass` is the class with supports of the morphism
`AlgebraicGeometry.Etale.supportedExtTateMap`. -/
theorem supportedExtClass_eq_supportedTateMapClass
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    supportedExtClass Λ i κ = supportedTateMapClass Λ i (supportedExtTateMap Λ i κ) :=
  rfl

omit [NeZero (ringChar Λ)] [HasInvertibleExponent Λ T] in
/-- The unit `Λ_T ⟶ R i_* Λ_D`, pulled back along the frame `e`, is the unit of `i'` followed
by the proper base change isomorphism. -/
theorem leftDerivedUpperStar_map_supportedDerivedUnit_frame (F : i.EtaleFrame 1) :
    (leftDerivedUpperStarConstantComplexIso Λ F.e).inv ≫
      (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
        (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫
      (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map (supportedDerivedUnit Λ i) =
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) F.U).inv ≫
        supportedDerivedUnit Λ (F.U.zeroLocusSubschemeι (Set.range F.f)) ≫
        (ordinaryFinitePushforward Λ (F.U.zeroLocusSubschemeι (Set.range F.f))).map
          (ordinaryFiniteUnitPullback Λ F.toZ).inv ≫
        (SfP1Transport.properExchange Λ F.isPullback).inv.app (ordinaryFiniteUnit Λ D) := by
  have hu := (Iso.inv_comp_eq _).1
    (SfP1Transport.constantUnit_inverseProperExchange Λ F.isPullback).symm
  rw [← leftDerivedUpperStarConstantComplexIso_inv_comp_ordinaryFiniteUnitPullback Λ F.e,
    Category.assoc, Category.assoc]
  exact congrArg (fun k ↦ (leftDerivedUpperStarConstantComplexIso Λ F.e).inv ≫
    (upperStar (ModuleCat.{u + 1} Λ) F.e).leftDerivedFunctor.map
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫ k) hu

/-- The restriction to a frame of the class with supports of `φ`, unfolded. -/
theorem frameRestriction_supportedTateMapClass_eq_comp (F : i.EtaleFrame 1)
    (φ : (R(i)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ D) ⟶ (tateObject Λ T 1)⟦(2 : ℤ)⟧) :
    frameRestriction Λ F (supportedTateMapClass Λ i φ) =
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
          (leftDerivedUpperStarTateShiftIso Λ F.e ((1 : ℕ) : ℤ)) := by
  rw [frameRestriction, restrictSupportedClass, supportedTateMapClass]
  simp only [Functor.map_comp, Category.assoc]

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
