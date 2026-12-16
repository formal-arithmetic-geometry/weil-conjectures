/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OrdinarySupportedChernNormalization
public import WeilConjectures.AlgebraicGeometry.SupportedCartierBoundaryExistence
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteComparison

/-!
# Reducing the cycle class of a Cartier divisor to the supported Kummer boundary

Let `i : D ⟶ T` be an effective Cartier divisor. The cycle class
`AlgebraicGeometry.Etale.cartierKummerCycleClass` of `D` (built from Kummer boundaries of local
equations) should be the first Chern class `AlgebraicGeometry.Etale.chernClass` of `𝒪_T(D)`.
On the other hand the normalized supported Kummer boundary `κ ∈ Ext²(i_* Λ_D, μₙ ⊗ Λ)`
(`AlgebraicGeometry.Etale.SupportedKummerBoundary`) forgets supports to the Chern class of
`𝒪_T(D)` (`AlgebraicGeometry.Etale.ordinary_supported_kummer_chern`).

We show that it suffices to compare the cycle class with the composite
`Λ_T ⟶ i_* Λ_D ⟶ (μₙ ⊗ Λ)[2]` of the unit and `κ`
(`AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass_of_supportedKummerBoundary`).
Turning `κ` into a class with supports `Λ_T ⟶ Ri_! Ri^! (Λ_T(1)[2])`
(`AlgebraicGeometry.Etale.supportedExtClass`), it suffices that the Cartier class
`AlgebraicGeometry.Etale.cartierKummerClass` is its negative, and by the uniqueness of classes
with supports glued from Zariski frames, that on every Zariski frame `(U, f)` of `D` it restricts
to `-∂κ(f)` (`AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass_of_frameRestriction`).

## Main definitions

- `AlgebraicGeometry.Etale.supportedExtClass`: the class with supports of an Ext class
  `κ ∈ Ext²(i_* Λ_D, μₙ ⊗ Λ)`.

## Main statements

- `AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass_of_supportedKummerBoundary`
- `AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass_of_cartierKummerClass_eq`
- `AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass_of_frameRestriction`
- `AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass_of_forall_frameRestriction`

## Implementation details

The categorical lemmas `CategoryTheory.eq_of_comp_comp_eq_of_comp_comp_eq` and
`CategoryTheory.comp_eq_comp_of_eq_comp_comp_comp` are stated for arbitrary morphisms, the first
with the common value of both composites, so that applying them to concrete morphisms neither
unfolds them nor compares their sources and targets more than once.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]
  {T D : Scheme.{u}} [CompactSpace T] [QuasiSeparatedSpace T] [HasInvertibleExponent Λ T]

/-- Two morphisms `x y : b ⟶ c` agree if `u ≫ x ≫ m = u ≫ y ≫ m` for an epimorphism `u` and a
monomorphism `m`. -/
theorem _root_.CategoryTheory.eq_of_comp_comp_eq_of_comp_comp_eq {C : Type*} [Category* C]
    {a b c d : C} (u : a ⟶ b) [Epi u] (m : c ⟶ d) [Mono m] {x y : b ⟶ c} {R : a ⟶ d}
    (hx : u ≫ x ≫ m = R) (hy : u ≫ y ≫ m = R) : x = y := by
  rw [← cancel_epi u, ← cancel_mono m, Category.assoc, Category.assoc, hx, hy]

omit [CompactSpace T] [QuasiSeparatedSpace T] in
/-- The composite of the unit `Λ_T ⟶ i_* Λ_D` with the normalized supported Kummer boundary `κ`
of the Cartier divisor `i : D ⟶ T` is the derived Chern arrow of `𝒪_T(D)`. -/
theorem supportedDerivedUnit_comp_supportedExactDerivedMap_eq_ordinaryFiniteFirstChern
    (i : D ⟶ T) [IsClosedImmersion i] (hI : i.ker.IsInvertible)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (hκ : SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar i hI
      (isUnit_ringChar_of_hasInvertibleExponent T) κ) :
    supportedDerivedUnit Λ i ≫ supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
        (ordinaryFiniteConstant Λ D) _ κ =
      ordinaryFiniteFirstChern Λ (ringChar Λ) ringChar.Nat.cast_ringChar T
        (isUnit_ringChar_of_hasInvertibleExponent T)
        (@Scheme.Pic.ofIsInvertible _ (Scheme.Modules.dual i.ker.toModules)
          hI.isInvertible_dual_toModules) :=
  ordinaryFiniteFirstChern_unique _ _ _ _ _ _ _
    ((ordinary_supported_kummer_chern T (ringChar Λ) (Nat.pos_of_ne_zero (NeZero.ne _)) Λ
      ringChar.Nat.cast_ringChar (isUnit_ringChar_of_hasInvertibleExponent T) i hI κ hκ).trans
      (supportedKummerChern.eq_1 _ _ _ _ _ _))

/-- **Reduction of `δ = c₁(𝒪(D))` to the supported Kummer boundary.** Let `κ` be the normalized
supported Kummer boundary of the Cartier divisor `i : D ⟶ T`. If the cycle class of `D`, read
from `Λ[0]` and into `(μₙ ⊗ Λ)[2]`, is the composite of the unit `Λ_T ⟶ i_* Λ_D` with `κ`, then
it is the first Chern class of `𝒪_T(D)`. -/
theorem cartierKummerCycleClass_eq_chernClass_of_supportedKummerBoundary
    (i : D ⟶ T) [IsRegularImmersion 1 i] (hI : i.ker.IsInvertible)
    (hP : SupportedTatePure Λ 1 i)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (hκ : SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar i hI
      (isUnit_ringChar_of_hasInvertibleExponent T) κ)
    (h : (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).hom ≫
        cartierKummerCycleClass Λ i hP ≫
          (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).hom⟦(2 : ℤ)⟧' =
      supportedDerivedUnit Λ i ≫ supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
        (ordinaryFiniteConstant Λ D) _ κ) :
    cartierKummerCycleClass Λ i hP =
      chernClass Λ T (@Scheme.Pic.ofIsInvertible _ (Scheme.Modules.dual i.ker.toModules)
        hI.isInvertible_dual_toModules) :=
  eq_of_comp_comp_eq_of_comp_comp_eq _ _
    (h.trans
      (supportedDerivedUnit_comp_supportedExactDerivedMap_eq_ordinaryFiniteFirstChern Λ i hI κ hκ))
    (singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso Λ T _)

section SupportedClass

variable {T D : Scheme.{u}} [HasInvertibleExponent Λ T] (i : D ⟶ T) [IsClosedImmersion i]

/-- The identification `R i_* (Λ_D[0]) ≅ Ri_! Λ_D` of the derived direct image of the constant
sheaf with the compactly supported direct image of the constant complex. -/
noncomputable def ordinaryFinitePushforwardUnitIso :
    (ordinaryFinitePushforward Λ i).obj (ordinaryFiniteUnit Λ D) ≅
      (R(i)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ D) :=
  (ordinaryFinitePushforward Λ i).mapIso (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) D) ≪≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).symm.app _

/-- The morphism `Ri_! Λ_D ⟶ Λ_T(1)[2]` of a class `κ ∈ Ext²(i_* Λ_D, μₙ ⊗ Λ)`. -/
noncomputable def supportedExtTateMap
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    (R(i)_![ModuleCat.{u + 1} Λ]).obj (constantComplex Λ D) ⟶ (tateObject Λ T 1)⟦(2 : ℤ)⟧ :=
  (ordinaryFinitePushforwardUnitIso Λ i).inv ≫
    supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
      (ordinaryFiniteConstant Λ D) _ κ ≫
    (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧'

/-- The class with supports `Λ_T ⟶ Ri_! Ri^! (Λ_T(1)[2])` of an Ext class
`κ ∈ Ext²(i_* Λ_D, μₙ ⊗ Λ)`: the unit `Λ_T ⟶ R i_* Λ_D ≅ Ri_! Λ_D` followed by `Ri_!` of the
adjoint `Λ_D ⟶ Ri^! (Λ_T(1)[2])` of `κ`. -/
noncomputable def supportedExtClass
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    constantComplex Λ T ⟶ (R(i)_![ModuleCat.{u + 1} Λ]).obj
      ((R(i)^![Λ]).obj ((tateObject Λ T 1)⟦2 * ((1 : ℕ) : ℤ)⟧)) :=
  (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫ supportedDerivedUnit Λ i ≫
    (ordinaryFinitePushforwardUnitIso Λ i).hom ≫
      (R(i)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ i).homEquiv _ ((tateObject Λ T 1)⟦(2 : ℤ)⟧)
          (supportedExtTateMap Λ i κ))

/-- If `A = u ≫ s ≫ P.hom ≫ g`, `g ≫ k = M` and `M = P.inv ≫ N`, then `A ≫ k = u ≫ s ≫ N`. -/
theorem _root_.CategoryTheory.comp_eq_comp_of_eq_comp_comp_comp {C : Type*} [Category* C]
    {a b c d e z : C} {A : a ⟶ e} {u : a ⟶ b} {s : b ⟶ c} {P : c ≅ d} {g : d ⟶ e} {k : e ⟶ z}
    {M : d ⟶ z} {N : c ⟶ z} (hA : A = u ≫ s ≫ P.hom ≫ g) (hg : g ≫ k = M)
    (hM : M = P.inv ≫ N) : A ≫ k = u ≫ s ≫ N := by
  subst hA hM
  simp [hg]

/-- Forgetting the supports of `AlgebraicGeometry.Etale.supportedExtClass`, before unfolding
`AlgebraicGeometry.Etale.supportedExtTateMap`. -/
theorem supportedExtClass_comp_counit_eq_comp_supportedExtTateMap
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    supportedExtClass Λ i κ ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app ((tateObject Λ T 1)⟦(2 : ℤ)⟧) =
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫ supportedDerivedUnit Λ i ≫
        (ordinaryFinitePushforwardUnitIso Λ i).hom ≫ supportedExtTateMap Λ i κ :=
  comp_eq_comp_of_eq_comp_comp_comp (supportedExtClass.eq_1 Λ i κ)
    (((rightDerivedUpperShriekAdjunction Λ i).homEquiv_counit _ _ _).symm.trans
      (Equiv.symm_apply_apply _ _)) (Iso.inv_hom_id_assoc _ _).symm

omit [Finite Λ] in
/-- Unfolding `AlgebraicGeometry.Etale.supportedExtTateMap` after the identification
`AlgebraicGeometry.Etale.ordinaryFinitePushforwardUnitIso`. -/
theorem comp_supportedExtTateMap_eq
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    (ordinaryFinitePushforwardUnitIso Λ i).hom ≫ supportedExtTateMap Λ i κ =
        supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
          (ordinaryFiniteConstant Λ D) _ κ ≫
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧' :=
  (Iso.eq_inv_comp _).1 (supportedExtTateMap.eq_1 Λ i κ)

/-- Forgetting the supports of `AlgebraicGeometry.Etale.supportedExtClass` gives the composite of
the unit `Λ_T ⟶ R i_* Λ_D` with `κ`. -/
theorem supportedExtClass_comp_counit
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    supportedExtClass Λ i κ ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app ((tateObject Λ T 1)⟦(2 : ℤ)⟧) =
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫ supportedDerivedUnit Λ i ≫
        supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) i)
          (ordinaryFiniteConstant Λ D) _ κ ≫
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧' :=
  (supportedExtClass_comp_counit_eq_comp_supportedExtTateMap Λ i κ).trans
    (congrArg (fun t ↦ (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫
      supportedDerivedUnit Λ i ≫ t) (comp_supportedExtTateMap_eq Λ i κ))

end SupportedClass

/-- **Reduction of `δ = c₁(𝒪(D))` to a comparison of classes with supports.** If the class
`AlgebraicGeometry.Etale.cartierKummerClass` of the Cartier divisor `D` is the negative of the
class with supports of the normalized supported Kummer boundary `κ`
(`AlgebraicGeometry.Etale.supportedExtClass`), then the cycle class of `D` is the first Chern
class of `𝒪_T(D)`. -/
theorem cartierKummerCycleClass_eq_chernClass_of_cartierKummerClass_eq
    (i : D ⟶ T) [IsRegularImmersion 1 i] (hI : i.ker.IsInvertible)
    (hP : SupportedTatePure Λ 1 i)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (hκ : SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar i hI
      (isUnit_ringChar_of_hasInvertibleExponent T) κ)
    (h : cartierKummerClass Λ i hP = -supportedExtClass Λ i κ) :
    cartierKummerCycleClass Λ i hP =
      chernClass Λ T (@Scheme.Pic.ofIsInvertible _ (Scheme.Modules.dual i.ker.toModules)
        hI.isInvertible_dual_toModules) := by
  refine cartierKummerCycleClass_eq_chernClass_of_supportedKummerBoundary Λ i hI hP κ hκ ?_
  have e : cartierKummerCycleClass Λ i hP = supportedExtClass Λ i κ ≫
      (rightDerivedUpperShriekAdjunction Λ i).counit.app ((tateObject Λ T 1)⟦(2 : ℤ)⟧) := by
    rw [cartierKummerCycleClass, cartierKummerCycleClassAux, h]
    simp only [Preadditive.neg_comp, neg_neg]
  rw [e, supportedExtClass_comp_counit]
  simp

/-- **Reduction of `δ = c₁(𝒪(D))` to Zariski frames.** If on every Zariski frame `(U, f)` of
the Cartier divisor `D` the class with supports of the normalized supported Kummer boundary
`κ` restricts to `-∂κ(f)`, then the cycle class of `D` is the first Chern class of `𝒪_T(D)`. -/
theorem cartierKummerCycleClass_eq_chernClass_of_frameRestriction
    (i : D ⟶ T) [IsRegularImmersion 1 i] (hI : i.ker.IsInvertible)
    (hP : SupportedTatePure Λ 1 i)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (hκ : SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar i hI
      (isUnit_ringChar_of_hasInvertibleExponent T) κ)
    (h : ∀ F : i.EtaleFrame 1, IsOpenImmersion F.e →
      frameRestriction Λ F (supportedExtClass Λ i κ) = -kummerBoundaryProduct Λ F.f) :
    cartierKummerCycleClass Λ i hP =
      chernClass Λ T (@Scheme.Pic.ofIsInvertible _ (Scheme.Modules.dual i.ker.toModules)
        hI.isInvertible_dual_toModules) := by
  refine cartierKummerCycleClass_eq_chernClass_of_cartierKummerClass_eq Λ i hI hP κ hκ
    (eq_of_frameRestriction_eq_of_pure Λ 1 i hP fun F hF ↦ ?_)
  rw [frameRestriction_cartierKummerClass, ← neg_neg (kummerBoundaryProduct Λ F.f), ← h F hF]
  simp [frameRestriction, restrictSupportedClass]

/-- **Reduction of `δ = c₁(𝒪(D))` to Zariski frames**, with the normalized supported Kummer
boundary of `D` (which exists by
`AlgebraicGeometry.Etale.supported_cartier_boundary_existsUnique`). -/
theorem cartierKummerCycleClass_eq_chernClass_of_forall_frameRestriction
    (i : D ⟶ T) [IsRegularImmersion 1 i] (hI : i.ker.IsInvertible)
    (hP : SupportedTatePure Λ 1 i)
    (h : ∀ κ : Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
        (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2,
      SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar i hI
        (isUnit_ringChar_of_hasInvertibleExponent T) κ →
      ∀ F : i.EtaleFrame 1, IsOpenImmersion F.e →
        frameRestriction Λ F (supportedExtClass Λ i κ) = -kummerBoundaryProduct Λ F.f) :
    cartierKummerCycleClass Λ i hP =
      chernClass Λ T (@Scheme.Pic.ofIsInvertible _ (Scheme.Modules.dual i.ker.toModules)
        hI.isInvertible_dual_toModules) := by
  obtain ⟨κ, hκ, -⟩ := supported_cartier_boundary_existsUnique T (ringChar Λ)
    (Nat.pos_of_ne_zero (NeZero.ne _)) Λ ringChar.Nat.cast_ringChar
    (isUnit_ringChar_of_hasInvertibleExponent T) i hI
  exact cartierKummerCycleClass_eq_chernClass_of_frameRestriction Λ i hI hP κ hκ (h κ hκ)

end AlgebraicGeometry.Etale
