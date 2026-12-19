/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineLineNormalization
public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassFrameRestriction
public import WeilConjectures.SixFunctors.Etale.Derived.LocalizationBoundaryComparison

/-!
# Classes with supports through the open–closed triangle

Let `i : Z ⟶ X` be a closed immersion with complementary open immersion `j : U ⟶ X`, and let
`j_! j^* M ⟶ M ⟶ Ri_* i^* M --w--> (j_! j^* M)[1]` be the open–closed triangle of `M`. Given
`a : M ⟶ Rj_* Lj^* L` and `a' : j_! j^* M ⟶ L` compatible with the first maps, the class with
supports `a ≫ δ : M ⟶ Ri_! Ri^! (L[1])` obtained from the supported localization boundary `δ` is
the unit `M ⟶ Ri_* i^* M ≅ Ri_! B` followed by `Ri_!` of the adjoint of `-(w ≫ a'[1])`
(`AlgebraicGeometry.Etale.shiftSupportedClass_comp_supportedLocalizationBoundary`).

For a principal divisor `i : V(f) ⟶ T` with complement `j : T_f ⟶ T`, combined with the shift
behaviour of the supported localization boundary, this reduces the identification of the class
with supports `AlgebraicGeometry.Etale.supportedExtClass` of `κ` with `-∂κ(f)` to two comparisons
on the open–closed triangle of `Λ_T`
(`AlgebraicGeometry.Etale.supportedExtClass_eq_neg_shiftSupportedClass_kummerBoundary`).

## Main statements

- `AlgebraicGeometry.Etale.shiftSupportedClass_comp_supportedLocalizationBoundary`
- `AlgebraicGeometry.Etale.shiftSupportedClass_two_shift_supportedLocalizationBoundary`
- `AlgebraicGeometry.Etale.supportedExtClass_eq_neg_shiftSupportedClass_kummerBoundary`
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {U Z X : Scheme.{u}}

/-- **Classes with supports from the supported localization boundary.** Let
`j_! j^* M ⟶ M ⟶ Ri_* i^* M --w--> (j_! j^* M)[1]` be the open–closed triangle of `M`, and let
`a : M ⟶ Rj_* Lj^* L`, `a' : j_! j^* M ⟶ L` be compatible with the first maps. If
`E : Ri_* i^* M ≅ Ri_! B` and `ψ : Ri_! B ⟶ L[1]` satisfy `E ≫ ψ = -(w ≫ a'[1])`, then the class
with supports `a ≫ δ`, read with coefficients `L[1]`, is the unit `M ⟶ Ri_* i^* M`, followed by
`E` and `Ri_!` of the adjoint of `ψ`. -/
theorem shiftSupportedClass_comp_supportedLocalizationBoundary (i : Z ⟶ X) (j : U ⟶ X)
    [IsClosedImmersion i] [IsOpenImmersion j]
    (hij : Set.range i.base = (Set.range j.base)ᶜ)
    {M L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {w : (R((i)_*[ModuleCat.{u + 1} Λ])).obj ((D((i)^*[ModuleCat.{u + 1} Λ])).obj M) ⟶
      ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj ((D((j)^*[ModuleCat.{u + 1} Λ])).obj M))⟦(1 : ℤ)⟧}
    (hw : Triangle.mk
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app M)
      ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app M) w ∈
        distTriang _)
    (a' : (D((j)_!open[ModuleCat.{u + 1} Λ])).obj ((D((j)^*[ModuleCat.{u + 1} Λ])).obj M) ⟶ L)
    (a : M ⟶ (R((j)_*[ModuleCat.{u + 1} Λ])).obj ((L((j)^*[ModuleCat.{u + 1} Λ])).obj L))
    (ha : (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        M ≫ a = a' ≫ (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app L)
    {B : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (E : (R((i)_*[ModuleCat.{u + 1} Λ])).obj ((D((i)^*[ModuleCat.{u + 1} Λ])).obj M) ≅
      (R(i)_![ModuleCat.{u + 1} Λ]).obj B)
    (ψ : (R(i)_![ModuleCat.{u + 1} Λ]).obj B ⟶ L⟦(1 : ℤ)⟧)
    (hψ : E.hom ≫ ψ = -(w ≫ a'⟦(1 : ℤ)⟧')) :
    (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app M ≫ E.hom ≫
        (R(i)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekAdjunction Λ i).homEquiv _ _ ψ) =
      shiftSupportedClass Λ i 1 (a ≫ supportedLocalizationBoundary Λ i j hij L) := by
  have hδ : (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app L ≫
      supportedLocalizationBoundary Λ i j hij L = 0 :=
    comp_distTriang_mor_zero₂₃ _ (supportedLocalizationTriangle_mem_distTriang Λ i j hij L)
  obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hw (a ≫ supportedLocalizationBoundary Λ i j hij L)
    (by rw [Triangle.mk_mor₁, reassoc_of% ha, hδ, Limits.comp_zero])
  have hc' := comp_shift_counit_eq_neg_of_supportedLocalization Λ i j hij hw a' a ha c hc.symm
  have hψ' : (R(i)_![ModuleCat.{u + 1} Λ]).map
      ((rightDerivedUpperShriekAdjunction Λ i).homEquiv _ _ ψ) ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app (L⟦(1 : ℤ)⟧) = ψ :=
    ((rightDerivedUpperShriekAdjunction Λ i).homEquiv_counit _ _ _).symm.trans
      (Equiv.symm_apply_apply _ _)
  have hε := (rightDerivedUpperShriekAdjunction Λ i).commShiftIso_inv_app_counit_app ℤ 1 L
  rw [Functor.commShiftIso_comp_inv_app, Category.assoc] at hε
  rw [hc, Triangle.mk_mor₂, shiftSupportedClass, Category.assoc]
  refine congrArg (fun k ↦ _ ≫ k) ?_
  rw [← Iso.eq_inv_comp]
  refine rightDerivedLowerShriek_hom_ext_of_comp_counit Λ i ?_
  rw [hψ', Category.assoc, Category.assoc, Category.assoc, hε, hc', ← hψ, Iso.inv_hom_id_assoc]

/-- The inverse commutation isomorphism of a functor with the shift by `2`, through
`[1][1] ≅ [2]`. -/
theorem _root_.CategoryTheory.Functor.shiftFunctorAdd'_inv_app_comp_commShiftIso_two_inv_app
    {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D)
    [F.CommShift ℤ] (Y : C) :
    (shiftFunctorAdd' D (1 : ℤ) 1 2 rfl).inv.app (F.obj Y) ≫ (F.commShiftIso (2 : ℤ)).inv.app Y =
      ((F.commShiftIso (1 : ℤ)).inv.app Y)⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app (Y⟦1⟧) ≫
        F.map ((shiftFunctorAdd' C (1 : ℤ) 1 2 rfl).inv.app Y) := by
  rw [F.commShiftIso_add' (a := (1 : ℤ)) (b := 1) (c := 2) rfl, Functor.CommShift.isoAdd'_inv_app,
    Iso.inv_hom_id_app_assoc]

/-- **The supported localization boundary in degree two.** A class with supports of degree `2`
obtained from the shifted supported localization boundary of `L` is the negative of the class
with supports of degree `1` obtained from the supported localization boundary of `L[1]`. -/
theorem shiftSupportedClass_two_shift_supportedLocalizationBoundary (i : Z ⟶ X) (j : U ⟶ X)
    [IsClosedImmersion i] [IsOpenImmersion j]
    (hij : Set.range i.base = (Set.range j.base)ᶜ)
    {K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (α : K ⟶ ((R((j)_*[ModuleCat.{u + 1} Λ])).obj ((L((j)^*[ModuleCat.{u + 1} Λ])).obj L))⟦1⟧) :
    shiftSupportedClass Λ i 2 (α ≫ (supportedLocalizationBoundary Λ i j hij L)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).inv.app _) =
      -(shiftSupportedClass Λ i 1 (α ≫ (((L((j)^*[ModuleCat.{u + 1} Λ])) ⋙
          R((j)_*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).inv.app L ≫
            supportedLocalizationBoundary Λ i j hij (L⟦(1 : ℤ)⟧)) ≫
        (R(i)_![ModuleCat.{u + 1} Λ]).map
          ((R(i)^![Λ]).map ((shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).inv.app L))) := by
  simp only [shiftSupportedClass, Category.assoc, ← Functor.commShiftIso_comp_inv_app]
  rw [supportedLocalizationBoundary_shift_one]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  have h := Functor.shiftFunctorAdd'_inv_app_comp_commShiftIso_two_inv_app
    (R(i)^![Λ] ⋙ R(i)_![ModuleCat.{u + 1} Λ]) L
  simp only [Functor.comp_obj, Functor.comp_map] at h
  rw [h]

section Kummer

attribute [local instance] HasInvertibleExponent.opens

variable [NeZero (ringChar Λ)]

/-- The Kummer boundary `∂κ(f)` is the adjoint of the Kummer class followed by the shifted
boundary of the supported localization triangle. -/
lemma kummerBoundary_eq_kummerClassAdjoint_comp {T : Scheme.{u}} [HasInvertibleExponent Λ T]
    (f : Γ(T, ⊤)) :
    kummerBoundary Λ f = kummerClassAdjoint Λ f ≫
      (supportedLocalizationBoundary Λ _ _ (range_zeroLocusSubschemeι_singleton f)
        (tateObject Λ T 1))⟦(1 : ℤ)⟧' ≫ (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).inv.app _ := by
  rw [kummerBoundary_eq_comp]
  rfl

/-- **Reduction of the principal case to the open–closed triangle.** Let `i : V(f) ⟶ T` and
`j : T_f ⟶ T`, let `j_! j^* Λ_T ⟶ Λ_T ⟶ Ri_* i^* Λ_T --w--> (j_! j^* Λ_T)[1]` be the open–closed
triangle and `a' : j_! j^* Λ_T ⟶ Λ_T(1)[1]` be compatible with the adjoint of the Kummer class of
`f|_{T_f}`. If `E : Ri_* i^* Λ_T ≅ Ri_! Λ_{V(f)}` identifies the unit `Λ_T ⟶ Ri_* i^* Λ_T` with the
unit of `supportedExtClass`, and the morphism `Ri_! Λ_{V(f)} ⟶ Λ_T(1)[2]` of `κ` is
`-(w ≫ a'[1])` through `E`, then the class with supports of `κ` is `-∂κ(f)`. -/
theorem supportedExtClass_eq_neg_shiftSupportedClass_kummerBoundary {T : Scheme.{u}}
    [HasInvertibleExponent Λ T] (f : Γ(T, ⊤))
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).obj
        (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f})))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    {w : (R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).obj
        ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ T)) ⟶
      ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).obj
        ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ T)))⟦(1 : ℤ)⟧}
    (hw : Triangle.mk
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.basicOpen f).ι).counit.app (constantComplex Λ T))
      ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.zeroLocusSubschemeι {f})).unit.app (constantComplex Λ T)) w ∈ distTriang _)
    (a' : (D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).obj
        ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ T)) ⟶
      (tateObject Λ T 1)⟦(1 : ℤ)⟧)
    (ha : (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.basicOpen f).ι).counit.app (constantComplex Λ T) ≫ kummerClassAdjoint Λ f ≫
          (((L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])) ⋙
            R(((T.basicOpen f).ι)_*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).inv.app
              (tateObject Λ T 1) =
      a' ≫ (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.basicOpen f).ι).unit.app ((tateObject Λ T 1)⟦(1 : ℤ)⟧))
    (E : (R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).obj
        ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ T)) ≅
      (R(T.zeroLocusSubschemeι {f})_![ModuleCat.{u + 1} Λ]).obj
        (constantComplex Λ (T.zeroLocusSubscheme {f})))
    (hU : (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫
        supportedDerivedUnit Λ (T.zeroLocusSubschemeι {f}) ≫
          (ordinaryFinitePushforwardUnitIso Λ (T.zeroLocusSubschemeι {f})).hom =
      (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.zeroLocusSubschemeι {f})).unit.app (constantComplex Λ T) ≫ E.hom)
    (hE : E.hom ≫ supportedExtTateMap Λ (T.zeroLocusSubschemeι {f}) κ ≫
        (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.app (tateObject Λ T 1) =
      -(w ≫ a'⟦(1 : ℤ)⟧')) :
    supportedExtClass Λ (T.zeroLocusSubschemeι {f}) κ =
      -shiftSupportedClass Λ _ 2 (kummerBoundary Λ f) := by
  have h1 := shiftSupportedClass_comp_supportedLocalizationBoundary Λ _ _
    (range_zeroLocusSubschemeι_singleton f) hw a' _ ha E _ hE
  rw [Category.assoc] at h1
  rw [kummerBoundary_eq_kummerClassAdjoint_comp,
    shiftSupportedClass_two_shift_supportedLocalizationBoundary, neg_neg, ← h1, supportedExtClass,
    reassoc_of% hU]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [← Adjunction.homEquiv_naturality_right, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end Kummer

end AlgebraicGeometry.Etale
