/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassFrameDerivedMap
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassPrincipalBoundary
public import WeilConjectures.EtaleCohomology.Purity.Smooth.KummerBoundaryProductOne
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineTransport
public import WeilConjectures.AlgebraicGeometry.Ordinary.OrdinarySupportedConstantExchangeDerived
public import WeilConjectures.AlgebraicGeometry.Supported.SupportedKummerBoundaryPullback
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible
public import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The cycle class of an effective Cartier divisor is the first Chern class

Let `i : D ⟶ T` be an effective Cartier divisor, regular of codimension one. The cycle class
`AlgebraicGeometry.Etale.cartierKummerCycleClass` of `D`, glued from the Kummer boundaries of
local equations, is the first Chern class `AlgebraicGeometry.Etale.chernClass` of `𝒪_T(D)`
(`AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass`).

By `AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass_of_forall_frameRestriction` it
suffices that on every Zariski frame `(U, f)` of `D` the class with supports of the normalized
supported Kummer boundary `κ` restricts to `-∂κ(f)`. The restriction of `κ` to the frame is the
normalized supported Kummer boundary `κ'` of `V(f) ⊆ U`
(`AlgebraicGeometry.Etale.supported_kummer_boundary_pullback`), and the class with supports of
`κ'` is `-∂κ(f)` by the principal case
(`supportedExtClass_eq_neg_shiftSupportedClass_kummerBoundary_of_principal`).

## Main statements

- `AlgebraicGeometry.Etale.supportedExtClass_eq_neg_kummerBoundaryProduct`
- `AlgebraicGeometry.Etale.frameRestriction_supportedExtClass_eq_neg_kummerBoundaryProduct`
- `AlgebraicGeometry.Etale.cartierKummerCycleClass_eq_chernClass`
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]

/-- The principal case for a one-element tuple `(f₁)`: the class with supports of the normalized
supported Kummer boundary of `V(f₁)` is `-∂κ(f₁)`, read as a product of Kummer boundaries. -/
theorem supportedExtClass_eq_neg_kummerBoundaryProduct {U : Scheme.{u}}
    [HasInvertibleExponent Λ U] (f : Fin 1 → Γ(U, ⊤))
    (hI : (U.zeroLocusSubschemeι (Set.range f)).ker.IsInvertible)
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (U.zeroLocusSubschemeι (Set.range f))).obj
        (ordinaryFiniteConstant Λ (U.zeroLocusSubscheme (Set.range f))))
      (Scheme.finiteEtaleTateLine U (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (hκ : SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar
      (U.zeroLocusSubschemeι (Set.range f)) hI (isUnit_ringChar_of_hasInvertibleExponent U) κ) :
    supportedExtClass Λ (U.zeroLocusSubschemeι (Set.range f)) κ = -kummerBoundaryProduct Λ f := by
  have hs : Set.range f = {f 0} := by rw [Set.range_unique, Fin.default_eq_zero]
  rw [kummerBoundaryProduct_one]
  suffices h : ∀ (s : Set Γ(U, ⊤)) (hs : s = {f 0})
      (hI : (U.zeroLocusSubschemeι s).ker.IsInvertible)
      (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (U.zeroLocusSubschemeι s)).obj
          (ordinaryFiniteConstant Λ (U.zeroLocusSubscheme s)))
        (Scheme.finiteEtaleTateLine U (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2),
      SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar
        (U.zeroLocusSubschemeι s) hI (isUnit_ringChar_of_hasInvertibleExponent U) κ →
      supportedExtClass Λ (U.zeroLocusSubschemeι s) κ =
        -(shiftSupportedClass Λ _ 2 (kummerBoundary Λ (f 0)) ≫
          (eqToHom (by norm_num) :
            (R(U.zeroLocusSubschemeι {f 0})_![ModuleCat.{u + 1} Λ]).obj
                ((R(U.zeroLocusSubschemeι {f 0})^![Λ]).obj ((tateObject Λ U 1)⟦(2 : ℤ)⟧)) ⟶
              (R(U.zeroLocusSubschemeι {f 0})_![ModuleCat.{u + 1} Λ]).obj
                ((R(U.zeroLocusSubschemeι {f 0})^![Λ]).obj
                  ((tateObject Λ U ((1 : ℕ) : ℤ))⟦2 * ((1 : ℕ) : ℤ)⟧))) ≫
          (eqToHom (by rw [hs]) :
            (R(U.zeroLocusSubschemeι {f 0})_![ModuleCat.{u + 1} Λ]).obj
                ((R(U.zeroLocusSubschemeι {f 0})^![Λ]).obj
                  ((tateObject Λ U ((1 : ℕ) : ℤ))⟦2 * ((1 : ℕ) : ℤ)⟧)) ⟶
              (R(U.zeroLocusSubschemeι s)_![ModuleCat.{u + 1} Λ]).obj
                ((R(U.zeroLocusSubschemeι s)^![Λ]).obj
                  ((tateObject Λ U ((1 : ℕ) : ℤ))⟦2 * ((1 : ℕ) : ℤ)⟧)))) from h _ hs hI κ hκ
  rintro s rfl hI κ hκ
  rw [supportedExtClass_eq_neg_shiftSupportedClass_kummerBoundary_of_principal Λ (f 0) hI κ hκ]
  simp

/-- **The restriction of the supported Kummer boundary to a frame.** On every frame `(U, f)` of
`D`, the class with supports of the normalized supported Kummer boundary of `D` restricts to
`-∂κ(f)`. -/
theorem frameRestriction_supportedExtClass_eq_neg_kummerBoundaryProduct {T D : Scheme.{u}}
    [HasInvertibleExponent Λ T] (i : D ⟶ T) [IsClosedImmersion i] (hI : i.ker.IsInvertible)
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ D))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (hκ : SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar i hI
      (isUnit_ringChar_of_hasInvertibleExponent T) κ)
    (F : i.EtaleFrame 1) :
    frameRestriction Λ F (supportedExtClass Λ i κ) = -kummerBoundaryProduct Λ F.f := by
  have : HasInvertibleExponent Λ F.U := .of_hom F.e
  have hN : 0 < ringChar Λ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hI' : (F.U.zeroLocusSubschemeι (Set.range F.f)).ker.IsInvertible := by
    rw [Scheme.Hom.ker_of_isPullback _ _ F.isPullback]
    exact hI.comap_of_flat F.e
  obtain ⟨κ', hκ', -⟩ := supported_cartier_boundary_existsUnique F.U (ringChar Λ) hN Λ
    ringChar.Nat.cast_ringChar (isUnit_ringChar_of_hasInvertibleExponent F.U)
    (F.U.zeroLocusSubschemeι (Set.range F.f)) hI'
  have hext := supported_kummer_boundary_pullback T (ringChar Λ) hN Λ ringChar.Nat.cast_ringChar
    (isUnit_ringChar_of_hasInvertibleExponent T) i hI κ hκ (finiteEtaleTateLineTwistTransport Λ)
    (F.U.zeroLocusSubschemeι (Set.range F.f)) F.e F.toZ F.isPullback hI' κ' hκ'
  rw [frameRestriction_supportedExtClass_of_derivedMap Λ i F κ κ'
    (frameRestriction_derivedMap_of_ext Λ i F κ κ' _ _ hext
      (properExchange_inv_app_comp_supportedConstantExchange_cached Λ F.isPullback)
      (ordinaryFinitePullback_map_tateObjectOneIso_inv_comp Λ F.e _))]
  exact supportedExtClass_eq_neg_kummerBoundaryProduct Λ F.f hI' κ' hκ'

/-- **The cycle class of an effective Cartier divisor is the first Chern class.** For an
effective Cartier divisor `i : D ⟶ T`, regular of codimension one, the cycle class of `D` is
the first Chern class of `𝒪_T(D)`. -/
theorem cartierKummerCycleClass_eq_chernClass {T D : Scheme.{u}} [CompactSpace T]
    [QuasiSeparatedSpace T] [HasInvertibleExponent Λ T]
    (i : D ⟶ T) [IsRegularImmersion 1 i] (hI : i.ker.IsInvertible)
    (hP : SupportedTatePure Λ 1 i) :
    cartierKummerCycleClass Λ i hP =
      chernClass Λ T (@Scheme.Pic.ofIsInvertible _ (Scheme.Modules.dual i.ker.toModules)
        hI.isInvertible_dual_toModules) :=
  cartierKummerCycleClass_eq_chernClass_of_forall_frameRestriction Λ i hI hP fun κ hκ F _ ↦
    frameRestriction_supportedExtClass_eq_neg_kummerBoundaryProduct Λ i hI κ hκ F

end AlgebraicGeometry.Etale
