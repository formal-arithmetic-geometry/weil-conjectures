/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassPrincipal
public import WeilConjectures.AlgebraicGeometry.CartierPoleBoundaryPrincipal
public import WeilConjectures.AlgebraicGeometry.OpenClosedIntegralSections
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineSheafIso
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.ConstantSheafExtendScalarsInt
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IntegralGeneratorExtendScalars
public import WeilConjectures.SixFunctors.Etale.Derived.OpenClosedSingleTriangle
public import WeilConjectures.EtaleCohomology.Purity.Smooth.PrincipalKummerOpenClosed
public import WeilConjectures.EtaleCohomology.Purity.Smooth.PrincipalKummerExtClass

/-!
# The class with supports of the supported Kummer boundary of a principal divisor

For a principal effective Cartier divisor `i : V(f) ⟶ T` with normalized supported Kummer boundary
`κ ∈ Ext²(i_* Λ_{V(f)}, μₙ ⊗ Λ)`, the class with supports of `κ`
(`AlgebraicGeometry.Etale.supportedExtClass`) is minus the Kummer boundary `∂κ(f)` of `f`.

## Main statements

- `AlgebraicGeometry.Etale.supportedExtClass_eq_neg_shiftSupportedClass_kummerBoundary_of_principal`
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]

section Principal

variable {T : Scheme.{u}} [HasInvertibleExponent Λ T] (f : Γ(T, ⊤))

attribute [local instance] HasInvertibleExponent.opens

/-- The boundary `Ri_* i^* Λ_T ⟶ (j_! j^* Λ_T)[1]` of the open–closed triangle of `Λ_T`, from the
open–closed short exact sequence. -/
noncomputable def principalOpenClosedBoundary :
    (R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).obj
        ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ T)) ⟶
      ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).obj
        ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ T)))⟦(1 : ℤ)⟧ :=
  (R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).map
      ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).map
        (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv) ≫
    (openClosedSingleIso₃ Λ (T.zeroLocusSubschemeι {f}) (ordinaryFiniteConstant Λ T)).hom ≫
    (Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
      (T.zeroLocusSubschemeι {f}) (ordinaryFiniteConstant Λ T)
      (range_zeroLocusSubschemeι_singleton f)).singleδ ≫
    ((openClosedSingleIso₁ Λ (T.basicOpen f).ι (ordinaryFiniteConstant Λ T)).inv ≫
      (D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
        ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
          (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).hom))⟦(1 : ℤ)⟧'

/-- The identification `Ri_* i^* Λ_T ≅ Ri_! Λ_{V(f)}`. -/
noncomputable def principalUnitIso :
    (R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).obj
        ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ T)) ≅
      (R(T.zeroLocusSubschemeι {f})_![ModuleCat.{u + 1} Λ]).obj
        (constantComplex Λ (T.zeroLocusSubscheme {f})) :=
  (R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).mapIso
      ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).mapIso
        (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).symm) ≪≫
    openClosedSingleIso₃ Λ (T.zeroLocusSubschemeι {f}) (ordinaryFiniteConstant Λ T) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso ((lowerStar (ModuleCat.{u + 1} Λ) _).mapIso
      ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).app
        (ModuleCat.of Λ Λ))) ≪≫
    ((lowerStar (ModuleCat.{u + 1} Λ) _).singleFunctorCompRightDerivedFunctorIso.app
      (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f}))).symm ≪≫
    ordinaryFinitePushforwardUnitIso Λ (T.zeroLocusSubschemeι {f})

omit [Finite Λ] [NeZero (ringChar Λ)] [HasInvertibleExponent Λ T] in
/-- The open–closed triangle `j_! j^* Λ_T ⟶ Λ_T ⟶ Ri_* i^* Λ_T ⟶ (j_! j^* Λ_T)[1]` of the principal
divisor `V(f)`, with the boundary of the open–closed short exact sequence, is distinguished. -/
theorem principalOpenClosedTriangle_mem_distTriang :
    Triangle.mk
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.basicOpen f).ι).counit.app (constantComplex Λ T))
      ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.zeroLocusSubschemeι {f})).unit.app (constantComplex Λ T))
      (principalOpenClosedBoundary Λ f) ∈ distTriang _ := by
  refine isomorphic_distinguished _ (openClosedTriangle_single_mem_distTriang Λ
    (T.basicOpen f).ι (T.zeroLocusSubschemeι {f}) (range_zeroLocusSubschemeι_singleton f)
    (ordinaryFiniteConstant Λ T)) _ (Triangle.isoMk _ _
      ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).mapIso
        ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).mapIso
          (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).symm))
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).symm
      ((R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).mapIso
        ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).mapIso
          (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).symm)) ?_ ?_ ?_)
  · exact ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
      (T.basicOpen f).ι).counit.naturality _).symm
  · exact ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (T.zeroLocusSubschemeι {f})).unit.naturality _).symm
  · simp only [Triangle.mk_obj₃, Triangle.mk_obj₁, Triangle.mk_mor₃, Functor.mapIso_hom,
      Iso.symm_hom, principalOpenClosedBoundary, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

omit [Finite Λ] [NeZero (ringChar Λ)] [HasInvertibleExponent Λ T] in
/-- The identification `principalUnitIso` is compatible with the units of `Λ_T`. -/
theorem principalUnitIso_spec :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫
        supportedDerivedUnit Λ (T.zeroLocusSubschemeι {f}) ≫
          (ordinaryFinitePushforwardUnitIso Λ (T.zeroLocusSubschemeι {f})).hom =
      (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.zeroLocusSubschemeι {f})).unit.app (constantComplex Λ T) ≫
          (principalUnitIso Λ f).hom := by
  have h := (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (T.zeroLocusSubschemeι {f})).unit.naturality
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [principalUnitIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]
  erw [← reassoc_of% h]
  congr 1
  erw [supportedDerivedUnit_eq_mapDerived_unit_comp]
  simp only [Category.assoc]
  rfl


omit [Finite Λ] in
/-- The identification `principalUnitIso` followed by the morphism of `κ` is `κ` itself, read
on the open–closed triangle. -/
theorem principalUnitIso_hom_comp_supportedExtTateMap_eq
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).obj
        (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f})))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    (principalUnitIso Λ f).hom ≫ supportedExtTateMap Λ (T.zeroLocusSubschemeι {f}) κ =
      (R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).map
          ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv) ≫
        (openClosedSingleIso₃ Λ (T.zeroLocusSubschemeι {f}) (ordinaryFiniteConstant Λ T)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ((lowerStar (ModuleCat.{u + 1} Λ) _).map
          ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).hom.app
            (ModuleCat.of Λ Λ))) ≫ κ.hom ≫
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧' := by
  unfold supportedExtTateMap supportedExactDerivedMap
  simp only [principalUnitIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  erw [Iso.inv_hom_id_assoc]
  rfl

omit [Finite Λ] in
/-- The morphism `Ri_! Λ_{V(f)} ⟶ Λ_T(1)[2]` of `κ` is minus the composite of the open–closed
boundary with the Kummer class, as soon as `κ` is the corresponding composite of extension
classes. -/
theorem principalUnitIso_hom_comp_supportedExtTateMap
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).obj
        (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f})))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (ψ : (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
        (T.zeroLocusSubschemeι {f})
        (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
        (ordinaryFiniteConstant Λ T)).X₁ ⟶ (extendScalars Λ T).obj L)
    (φ : L ⟶ T.gmSheaf)
    (hC : ∀ x : T, Projective ((T.uliftPointSmallEtale x).sheafFiber.obj L))
    (h : (Abelian.Ext.mk₀ ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).hom.app
          (ModuleCat.of Λ Λ)))).comp κ (zero_add 2) =
      -((Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f}) (ordinaryFiniteConstant Λ T)
          (range_zeroLocusSubschemeι_singleton f)).extClass.comp
        ((Abelian.Ext.mk₀ ψ).comp ((shortExact_kummerSequence_pullback_map_extendScalars Λ
          φ hC).extClass.comp
            (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
            (add_zero 1)) (zero_add 1)) (rfl : 1 + 1 = 2))) :
    (principalUnitIso Λ f).hom ≫ supportedExtTateMap Λ (T.zeroLocusSubschemeι {f}) κ ≫
        (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.app (tateObject Λ T 1) =
      -(principalOpenClosedBoundary Λ f ≫ (principalKummerMap Λ f ψ φ hC)⟦(1 : ℤ)⟧') := by
  have hκ := congrArg Abelian.Ext.hom h
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    Abelian.Ext.neg_hom] at hκ
  have hr := tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom (X := T) Λ
  rw [← Iso.eq_comp_inv] at hr
  have key : (DerivedCategory.singleFunctor _ 0).map ((lowerStar (ModuleCat.{u + 1} Λ)
      (T.zeroLocusSubschemeι {f})).map ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ)
        (T.zeroLocusSubschemeι {f})).hom.app (ModuleCat.of Λ Λ))) ≫ κ.hom ≫
      (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv⟦(2 : ℤ)⟧' ≫
        (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.app (tateObject Λ T 1) =
      -((Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f}) (ordinaryFiniteConstant Λ T)
          (range_zeroLocusSubschemeι_singleton f)).singleδ ≫
        ((DerivedCategory.singleFunctor _ 0).map ψ ≫ kummerδ Λ φ hC ≫
          (tateTwistObjectOneIso T Λ).inv⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧') := by
    have hs {X Y : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
        (g : X ⟶ Y) : (shiftFunctorAdd' _ ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ)
          (by norm_num)).inv.app X ≫ g⟦(2 : ℤ)⟧' ≫
            (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.app Y = g⟦(1 : ℤ)⟧'⟦(1 : ℤ)⟧' := by
      erw [(shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.naturality g]
      exact Iso.inv_hom_id_app_assoc _ _ _
    rw [reassoc_of% hκ, Preadditive.neg_comp]
    congr 1
    rw [ShiftedHom.comp, Category.assoc, Category.assoc, hs,
      ShortComplex.ShortExact.extClass_hom, ShortComplex.ShortExact.extClass_hom, hr]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  have hka : ((openClosedSingleIso₁ Λ (T.basicOpen f).ι (ordinaryFiniteConstant Λ T)).inv ≫
      (D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
        ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
          (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).hom)) ≫
        principalKummerMap Λ f ψ φ hC =
      (DerivedCategory.singleFunctor _ 0).map ψ ≫ kummerδ Λ φ hC ≫
        (tateTwistObjectOneIso T Λ).inv⟦(1 : ℤ)⟧' := by
    simp only [principalKummerMap, Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp,
      Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [principalOpenClosedBoundary, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, hka, ← Preadditive.comp_neg, ← Preadditive.comp_neg, ← key,
    reassoc_of% principalUnitIso_hom_comp_supportedExtTateMap_eq]

end Principal

/-- **The supported Kummer boundary of a principal divisor.** If `κ` is the normalized supported
Kummer boundary of the principal Cartier divisor `V(f) ⊆ T`, then its class with supports is
minus the Kummer boundary `∂κ(f)`. -/
theorem supportedExtClass_eq_neg_shiftSupportedClass_kummerBoundary_of_principal
    {T : Scheme.{u}} [HasInvertibleExponent Λ T] (f : Γ(T, ⊤))
    (hI : (T.zeroLocusSubschemeι {f}).ker.IsInvertible)
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).obj
        (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f})))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (hκ : SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar
      (T.zeroLocusSubschemeι {f}) hI (isUnit_ringChar_of_hasInvertibleExponent T) κ) :
    supportedExtClass Λ (T.zeroLocusSubschemeι {f}) κ =
      -shiftSupportedClass Λ _ 2 (kummerBoundary Λ f) := by
  have hW : ((T.basicOpen f : T.Opens) : Set T) =
      (Set.range (T.zeroLocusSubschemeι {f}).base)ᶜ := by
    rw [range_zeroLocusSubschemeι_singleton, compl_compl, Scheme.Opens.range_ι]
  obtain ⟨L, t, htq, hT, η, hη, hηt⟩ :=
    exists_integral_openClosed_sections (T.zeroLocusSubschemeι {f}) (T.basicOpen f) hW
  have := hT.mono_f
  have hC : ∀ x : T, Projective ((T.uliftPointSmallEtale x).sheafFiber.obj L) :=
    projective_sheafFiber_of_mono t
  obtain ⟨ψ, hψ⟩ := exists_openClosedShortComplex_f_lift Λ f t htq hT
  exact supportedExtClass_eq_neg_shiftSupportedClass_kummerBoundary Λ f κ
    (principalOpenClosedTriangle_mem_distTriang Λ f) _
    (principalKummerMap_spec Λ f t htq hT η hη hηt ψ hψ hC) (principalUnitIso Λ f)
    (principalUnitIso_spec Λ f)
    (principalUnitIso_hom_comp_supportedExtTateMap Λ f κ ψ _ hC
      (principal_extClass_eq Λ f hI κ hκ t htq hT η hη hηt ψ hψ hC))

end AlgebraicGeometry.Etale
