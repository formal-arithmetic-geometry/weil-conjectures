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

## Implementation notes

The boundary of the open–closed triangle and the identification `R i_* Λ_{V(f)} ≅ Ri_! Λ_{V(f)}` are
written out as composites rather than introduced as definitions, and their factors are restated
with the objects they are composed along (`AlgebraicGeometry.Etale.openClosedSingleδ`,
`AlgebraicGeometry.Etale.openClosedShortComplexX₃Iso`,
`AlgebraicGeometry.Etale.principalPushforwardUnitIso`, `AlgebraicGeometry.Etale.principalTateIso`).
The compatibilities are then instances of lemmas about abstract categories. This keeps the objects
of consecutive factors syntactically equal, so that the kernel does not have to unfold derived
functors to identify them.
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Functor

/-- A triangle `F₂ F₁ Y ⟶ Y ⟶ G₂ G₁ Y ⟶ (F₂ F₁ Y)[1]` formed by natural transformations
`α : F₁ ⋙ F₂ ⟶ 𝟭` and `β : 𝟭 ⟶ G₁ ⋙ G₂` is distinguished if the triangle at an isomorphic object
`Y₀` is, the third morphism being transported along the isomorphism. -/
theorem CategoryTheory.Pretriangulated.mk_app_comp_mem_distTriang_of_iso {C C₁ C₂ : Type*}
    [Category C] [Category C₁] [Category C₂] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {F₁ : C ⥤ C₁} {F₂ : C₁ ⥤ C} {G₁ : C ⥤ C₂} {G₂ : C₂ ⥤ C} (α : F₁ ⋙ F₂ ⟶ 𝟭 C)
    (β : 𝟭 C ⟶ G₁ ⋙ G₂) {Y₀ Y : C} (u : Y₀ ≅ Y)
    (c₀ : G₂.obj (G₁.obj Y₀) ⟶ (F₂.obj (F₁.obj Y₀))⟦(1 : ℤ)⟧)
    (h : Triangle.mk (α.app Y₀) (β.app Y₀) c₀ ∈ distTriang C) :
    Triangle.mk (α.app Y) (β.app Y)
      (G₂.map (G₁.map u.inv) ≫ c₀ ≫ (F₂.map (F₁.map u.hom))⟦(1 : ℤ)⟧') ∈ distTriang C := by
  refine isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (F₂.mapIso (F₁.mapIso u.symm))
    u.symm (G₂.mapIso (G₁.mapIso u.symm)) ?_ ?_ ?_)
  · exact (α.naturality u.inv).symm
  · exact (β.naturality u.inv).symm
  · simp only [Triangle.mk_obj₃, Triangle.mk_obj₁, Triangle.mk_mor₃, Functor.mapIso_hom,
      Iso.symm_hom, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- If `d = β_{Y₀} ≫ e₂ ≫ e₃ ≫ e₄⁻¹` for a natural transformation `β : 𝟭 ⟶ G₁ ⋙ G₂`, then
`d` read through an isomorphism `u : Y₀ ≅ Y` and followed by `e₅` is `β_Y` followed by the
composite isomorphism `G₂ G₁ Y ≅ G₂ G₁ Y₀ ≅ ⋯`. -/
theorem CategoryTheory.Iso.inv_comp_comp_hom_eq_app_comp_trans_hom {C C₂ : Type*} [Category C]
    [Category C₂] {G₁ : C ⥤ C₂} {G₂ : C₂ ⥤ C} (β : 𝟭 C ⟶ G₁ ⋙ G₂) {Y₀ Y A B B' D : C}
    (u : Y₀ ≅ Y) (e₂ : G₂.obj (G₁.obj Y₀) ≅ A) (e₃ : A ≅ B) (e₄ : B' ≅ B) (e₅ : B' ≅ D)
    (d : Y₀ ⟶ B') (hd : d = β.app Y₀ ≫ e₂.hom ≫ e₃.hom ≫ e₄.inv) :
    u.inv ≫ d ≫ e₅.hom =
      β.app Y ≫ (G₂.mapIso (G₁.mapIso u.symm) ≪≫ e₂ ≪≫ e₃ ≪≫ e₄.symm ≪≫ e₅).hom := by
  have h := β.naturality u.inv
  simp only [Functor.id_map, Functor.comp_map] at h
  simp only [hd, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, reassoc_of% h,
    Category.assoc]

/-- The composite isomorphism `G₂ G₁ Y ≅ G₂ G₁ Y₀ ≅ A ≅ B ≅ B' ≅ D` followed by
`M = e₅⁻¹ ≫ e₄ ≫ k ≫ t` and `s` is minus the composite of
`G₂ G₁ Y ⟶ G₂ G₁ Y₀ ≅ A ⟶ S X₁ ≅ S F₂ F₁ Y₀ ⟶ S F₂ F₁ Y` with
`S (F₂ F₁ Y ⟶ F₂ F₁ Y₀ ≅ X₁ ⟶ Q)`, as soon as `e₃ ≫ k ≫ t ≫ s = -(δ ≫ S q)`. -/
theorem CategoryTheory.Iso.trans_hom_comp_comp_eq_neg {C C₁ C₂ : Type*} [Category C]
    [Preadditive C] [Category C₁] [Category C₂] {F₁ : C ⥤ C₁} {F₂ : C₁ ⥤ C} {G₁ : C ⥤ C₂}
    {G₂ : C₂ ⥤ C} (S : C ⥤ C) {Y₀ Y A B B' D X₁ K K' Q : C} (u : Y₀ ≅ Y)
    (e₂ : G₂.obj (G₁.obj Y₀) ≅ A) (e₃ : A ≅ B) (e₄ : B' ≅ B) (e₅ : B' ≅ D)
    (g : F₂.obj (F₁.obj Y₀) ≅ X₁) (δ : A ⟶ S.obj X₁) (q : X₁ ⟶ Q) (k : B ⟶ K) (t : K ⟶ K')
    (s : K' ⟶ S.obj Q) (M : D ⟶ K') (hM : M = e₅.inv ≫ e₄.hom ≫ k ≫ t)
    (hk : e₃.hom ≫ k ≫ t ≫ s = -(δ ≫ S.map q)) :
    (G₂.mapIso (G₁.mapIso u.symm) ≪≫ e₂ ≪≫ e₃ ≪≫ e₄.symm ≪≫ e₅).hom ≫ M ≫ s =
      -((G₂.map (G₁.map u.inv) ≫ (e₂.hom ≫ δ ≫ S.map g.inv) ≫ S.map (F₂.map (F₁.map u.hom))) ≫
        S.map (F₂.map (F₁.map u.inv) ≫ g.hom ≫ q)) := by
  simp only [hM, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← S.map_comp, ← F₂.map_comp_assoc,
    ← F₁.map_comp, Iso.hom_inv_id, Functor.map_id, Category.id_comp]
  rw [hk, Preadditive.comp_neg, Preadditive.comp_neg]

namespace AlgebraicGeometry.Etale

open CategoryTheory.Abelian in
/-- `supportedExactDerivedMap`, unfolded. -/
theorem supportedExactDerivedMap_eq {C : Type*} {E : Type*} [Category C] [Category E] [Abelian C]
    [Abelian E] [HasDerivedCategory C] [HasDerivedCategory E] [HasExt E]
    [HasKInjectiveResolutions C] (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (X : C) (Y : E) (c : Ext (F.obj X) Y 2) :
    supportedExactDerivedMap F X Y c =
      (F.singleFunctorCompRightDerivedFunctorIso.app X).hom ≫ c.hom := by
  unfold supportedExactDerivedMap
  rfl

open Scheme

section OpenClosed

variable (Λ : Type (u + 1)) [CommRing Λ] {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
  [IsOpenImmersion j] [IsClosedImmersion i] (hij : Set.range i.base = (Set.range j.base)ᶜ)

/-- The third object `i_* i^* Λ_X` of the open–closed short complex of the constant sheaf is
`i_* Λ_Z`. -/
noncomputable def openClosedShortComplexX₃Iso :
    (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) j i
        (disjoint_range_of_range_eq_compl _ _ hij) (ordinaryFiniteConstant Λ X)).X₃ ≅
      (lowerStar (ModuleCat.{u + 1} Λ) i).obj (ordinaryFiniteConstant Λ Z) :=
  (lowerStar (ModuleCat.{u + 1} Λ) i).mapIso
    ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).app (ModuleCat.of Λ Λ))

/-- The boundary `i_* i^* P[0] ⟶ (j_! j^* P[0])[1]` of the open–closed short exact sequence, with
source and target read on the open–closed short complex. -/
noncomputable def openClosedSingleδ (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (DerivedCategory.singleFunctor _ 0).obj (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ)
        j i (disjoint_range_of_range_eq_compl _ _ hij) P).X₃ ⟶
      ((DerivedCategory.singleFunctor _ 0).obj (Etale.openClosedShortComplex
        (ModuleCat.{u + 1} Λ) j i (disjoint_range_of_range_eq_compl _ _ hij) P).X₁)⟦(1 : ℤ)⟧ :=
  (Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) j i P hij).singleδ

/-- The extension class of the open–closed short exact sequence is its boundary. -/
theorem extClass_hom_eq_openClosedSingleδ
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) j i P hij).extClass.hom =
      openClosedSingleδ Λ j i hij P :=
  ShortComplex.ShortExact.extClass_hom _

/-- The open–closed triangle of the constant sheaf, with its objects read on the open–closed
short complex. -/
theorem openClosedTriangle_single_ordinaryFiniteConstant_mem_distTriang
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    Triangle.mk
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        ((DerivedCategory.singleFunctor _ 0).obj P))
      ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj P))
      ((openClosedSingleIsoX₃ Λ j i hij P).hom ≫
        openClosedSingleδ Λ j i hij P ≫
          (openClosedSingleIsoX₁ Λ j i hij P).inv⟦(1 : ℤ)⟧') ∈ distTriang _ :=
  openClosedTriangle_single_mem_distTriang Λ j i hij P

end OpenClosed

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]

section Principal

variable {T : Scheme.{u}} [HasInvertibleExponent Λ T] (f : Γ(T, ⊤))

attribute [local instance] HasInvertibleExponent.opens

omit [Finite Λ] [NeZero (ringChar Λ)] in
/-- The identification `R i_* Λ_{V(f)}[0] ≅ Ri_! Λ_{V(f)}`, stated with the right derived functor
of `i_*`. -/
noncomputable def principalPushforwardUnitIso :
    (lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).rightDerivedFunctor.obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f}))) ≅
      (R(T.zeroLocusSubschemeι {f})_![ModuleCat.{u + 1} Λ]).obj
        (constantComplex Λ (T.zeroLocusSubscheme {f})) :=
  ordinaryFinitePushforwardUnitIso Λ (T.zeroLocusSubschemeι {f})

omit [Finite Λ] [NeZero (ringChar Λ)] [HasInvertibleExponent Λ T] in
/-- `principalPushforwardUnitIso` is `ordinaryFinitePushforwardUnitIso`. -/
theorem principalPushforwardUnitIso_hom :
    (principalPushforwardUnitIso Λ f).hom =
      (ordinaryFinitePushforwardUnitIso Λ (T.zeroLocusSubschemeι {f})).hom :=
  rfl

/-- The identification `Λ_T(1) ≅ μₙ ⊗ Λ` with the finite étale Tate line of `κ`. -/
noncomputable def principalTateIso :
    tateObject Λ T 1 ≅ (DerivedCategory.singleFunctor _ 0).obj
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) :=
  tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)

omit [Finite Λ] [NeZero (ringChar Λ)] [HasInvertibleExponent Λ T] in
/-- The open–closed triangle `j_! j^* Λ_T ⟶ Λ_T ⟶ Ri_* i^* Λ_T ⟶ (j_! j^* Λ_T)[1]` of the principal
divisor `V(f)`, with the boundary of the open–closed short exact sequence, is distinguished. -/
theorem principalOpenClosedTriangle_mem_distTriang :
    Triangle.mk
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.basicOpen f).ι).counit.app (constantComplex Λ T))
      ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.zeroLocusSubschemeι {f})).unit.app (constantComplex Λ T))
      ((R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).map
          ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv) ≫
        ((openClosedSingleIsoX₃ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
            (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
          openClosedSingleδ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
            (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T) ≫
          (openClosedSingleIsoX₁ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
            (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).inv⟦(1 : ℤ)⟧') ≫
        ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
          ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).hom))⟦(1 : ℤ)⟧') ∈ distTriang _ :=
  mk_app_comp_mem_distTriang_of_iso _ _ _ _
    (openClosedTriangle_single_ordinaryFiniteConstant_mem_distTriang Λ (T.basicOpen f).ι
      (T.zeroLocusSubschemeι {f}) (range_zeroLocusSubschemeι_singleton f)
      (ordinaryFiniteConstant Λ T))

omit [Finite Λ] [NeZero (ringChar Λ)] [HasInvertibleExponent Λ T] in
/-- The unit `Λ_T ⟶ R i_* Λ_{V(f)}` through the open–closed triangle, read on the open–closed short
complex. -/
theorem principal_supportedDerivedUnit_eq :
    supportedDerivedUnit Λ (T.zeroLocusSubschemeι {f}) =
      (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (T.zeroLocusSubschemeι {f})).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj (ordinaryFiniteConstant Λ T)) ≫
        (openClosedSingleIsoX₃ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map (openClosedShortComplexX₃Iso Λ (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f}) (range_zeroLocusSubschemeι_singleton f)).hom ≫
        ((lowerStar (ModuleCat.{u + 1} Λ)
          (T.zeroLocusSubschemeι {f})).singleFunctorCompRightDerivedFunctorIso.app
          (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f}))).inv :=
  supportedDerivedUnit_eq_mapDerived_unit_comp Λ (T.zeroLocusSubschemeι {f})

omit [Finite Λ] [NeZero (ringChar Λ)] [HasInvertibleExponent Λ T] in
/-- The unit `Λ_T ⟶ R i_* Λ_{V(f)} ≅ Ri_! Λ_{V(f)}` through the open–closed triangle. -/
theorem principalUnitIso_spec :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv ≫
        supportedDerivedUnit Λ (T.zeroLocusSubschemeι {f}) ≫
          (ordinaryFinitePushforwardUnitIso Λ (T.zeroLocusSubschemeι {f})).hom =
      (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.zeroLocusSubschemeι {f})).unit.app (constantComplex Λ T) ≫
          ((R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).mapIso
              ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).mapIso
                (singleFunctorObjOrdinaryFiniteConstantIso Λ T).symm) ≪≫
            openClosedSingleIsoX₃ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
              (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T) ≪≫
            (DerivedCategory.singleFunctor _ 0).mapIso (openClosedShortComplexX₃Iso Λ
              (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
              (range_zeroLocusSubschemeι_singleton f)) ≪≫
            ((lowerStar (ModuleCat.{u + 1} Λ)
          (T.zeroLocusSubschemeι {f})).singleFunctorCompRightDerivedFunctorIso.app
              (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f}))).symm ≪≫
            principalPushforwardUnitIso Λ f).hom := by
  rw [← singleFunctorObjOrdinaryFiniteConstantIso_inv, ← principalPushforwardUnitIso_hom]
  exact Iso.inv_comp_comp_hom_eq_app_comp_trans_hom _ _ _ _ _ _ _
    (principal_supportedDerivedUnit_eq Λ f)

omit [Finite Λ] in
/-- The identification `Λ_T(1) ≅ T(1)[0]` of the Tate twist with the sheaf of roots of unity,
read through `principalTateIso`. -/
theorem tateTwistObjectOneIso_inv_eq_principalTateIso :
    (tateTwistObjectOneIso T Λ).inv =
      (DerivedCategory.singleFunctor _ 0).map
          (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom ≫
        (principalTateIso Λ (T := T)).inv :=
  (Iso.eq_comp_inv _).2
    (tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom (X := T) Λ)

omit [Finite Λ] in
/-- The morphism `Ri_! Λ_{V(f)} ⟶ Λ_T(1)[2]` of `κ`, unfolded. -/
theorem principal_supportedExtTateMap_eq_supportedExactDerivedMap
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).obj
        (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f})))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    supportedExtTateMap Λ (T.zeroLocusSubschemeι {f}) κ =
      (principalPushforwardUnitIso Λ f).inv ≫
        supportedExactDerivedMap (lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f}))
          (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f})) _ κ ≫
        (principalTateIso Λ (T := T)).inv⟦(2 : ℤ)⟧' :=
  supportedExtTateMap.eq_1 _ _ _

omit [Finite Λ] in
/-- The morphism `Ri_! Λ_{V(f)} ⟶ Λ_T(1)[2]` of `κ`, unfolded. -/
theorem principal_supportedExtTateMap_eq
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).obj
        (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f})))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2) :
    supportedExtTateMap Λ (T.zeroLocusSubschemeι {f}) κ =
      (principalPushforwardUnitIso Λ f).inv ≫
        ((lowerStar (ModuleCat.{u + 1} Λ)
          (T.zeroLocusSubschemeι {f})).singleFunctorCompRightDerivedFunctorIso.app
            (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f}))).hom ≫ κ.hom ≫
        (principalTateIso Λ (T := T)).inv⟦(2 : ℤ)⟧' := by
  rw [principal_supportedExtTateMap_eq_supportedExactDerivedMap, supportedExactDerivedMap_eq,
    Category.assoc]

omit [Finite Λ] in
/-- The Kummer boundary of `φ`, read through `Λ_T(1) ≅ T(1)[0]` and shifted, as it comes out of the
composition of extension classes. -/
theorem principal_extClass_hom_shift_eq {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (ψ : (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
        (T.zeroLocusSubschemeι {f})
        (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
        (ordinaryFiniteConstant Λ T)).X₁ ⟶ (extendScalars Λ T).obj L)
    (φ : L ⟶ T.gmSheaf)
    (hC : ∀ x : T, Projective ((T.uliftPointSmallEtale x).sheafFiber.obj L)) :
    ((DerivedCategory.singleFunctor _ 0).map ψ ≫
        (shortExact_kummerSequence_pullback_map_extendScalars Λ φ hC).extClass.hom ≫
          ((DerivedCategory.singleFunctor _ 0).map
            (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)⟦((1 : ℕ) : ℤ)⟧')⟦((1 : ℕ) :
          ℤ)⟧' ≫
      (principalTateIso Λ (T := T)).inv⟦(1 : ℤ)⟧'⟦(1 : ℤ)⟧' =
    ((DerivedCategory.singleFunctor _ 0).map ψ ≫ kummerδ Λ φ hC ≫
      (tateTwistObjectOneIso T Λ).inv⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' := by
  rw [ShortComplex.ShortExact.extClass_hom, tateTwistObjectOneIso_inv_eq_principalTateIso]
  simp only [Functor.map_comp, Category.assoc]
  rfl

omit [Finite Λ] in
/-- The Kummer class with supports `κ`, read on the open–closed triangle, is minus the composite of
the open–closed boundary with the Kummer class, as soon as `κ` is the corresponding composite of
extension classes. -/
theorem principal_extClass_hom_eq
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
    (DerivedCategory.singleFunctor _ 0).map (openClosedShortComplexX₃Iso Λ (T.basicOpen f).ι
        (T.zeroLocusSubschemeι {f}) (range_zeroLocusSubschemeι_singleton f)).hom ≫ κ.hom ≫
      (principalTateIso Λ (T := T)).inv⟦(2 : ℤ)⟧' ≫
        (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.app (tateObject Λ T 1) =
      -(openClosedSingleδ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T) ≫
        ((DerivedCategory.singleFunctor _ 0).map ψ ≫ kummerδ Λ φ hC ≫
          (tateTwistObjectOneIso T Λ).inv⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧') := by
  have h' : (Abelian.Ext.mk₀ (openClosedShortComplexX₃Iso Λ (T.basicOpen f).ι
        (T.zeroLocusSubschemeι {f}) (range_zeroLocusSubschemeι_singleton f)).hom).comp κ
          (zero_add 2) =
      -((Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f}) (ordinaryFiniteConstant Λ T)
          (range_zeroLocusSubschemeι_singleton f)).extClass.comp
        ((Abelian.Ext.mk₀ ψ).comp ((shortExact_kummerSequence_pullback_map_extendScalars Λ
          φ hC).extClass.comp
            (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
            (add_zero 1)) (zero_add 1)) (rfl : 1 + 1 = 2)) := h
  have hκ := congrArg Abelian.Ext.hom h'
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    Abelian.Ext.neg_hom] at hκ
  have hs {X Y : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (g : X ⟶ Y) : (shiftFunctorAdd' _ ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ)
        (by norm_num)).inv.app X ≫ g⟦(2 : ℤ)⟧' ≫
          (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.app Y = g⟦(1 : ℤ)⟧'⟦(1 : ℤ)⟧' := by
    erw [(shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.naturality g]
    exact Iso.inv_hom_id_app_assoc _ _ _
  rw [reassoc_of% hκ, Preadditive.neg_comp]
  congr 1
  rw [ShiftedHom.comp, Category.assoc, Category.assoc, hs,
    extClass_hom_eq_openClosedSingleδ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
      (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T),
    principal_extClass_hom_shift_eq]

omit [Finite Λ] in
/-- The morphism `Ri_! Λ_{V(f)} ⟶ Λ_T(1)[2]` of `κ`, read on the open–closed triangle, is minus
the composite of the open–closed boundary with the Kummer class, as soon as `κ` is the
corresponding composite of extension classes. -/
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
    ((R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).mapIso
          ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).mapIso
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).symm) ≪≫
        openClosedSingleIsoX₃ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T) ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso (openClosedShortComplexX₃Iso Λ
          (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f)) ≪≫
        ((lowerStar (ModuleCat.{u + 1} Λ)
          (T.zeroLocusSubschemeι {f})).singleFunctorCompRightDerivedFunctorIso.app
          (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f}))).symm ≪≫
        principalPushforwardUnitIso Λ f).hom ≫
        supportedExtTateMap Λ (T.zeroLocusSubschemeι {f}) κ ≫
          (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).hom.app (tateObject Λ T 1) =
      -(((R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])).map
          ((D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv) ≫
        ((openClosedSingleIsoX₃ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
            (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
          openClosedSingleδ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
            (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T) ≫
          (openClosedSingleIsoX₁ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
            (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).inv⟦(1 : ℤ)⟧') ≫
        ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
          ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).hom))⟦(1 : ℤ)⟧') ≫
        ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
          ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv) ≫
        (openClosedSingleIsoX₁ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ψ ≫
        kummerδ Λ φ hC ≫
        (tateTwistObjectOneIso T Λ).inv⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧') :=
  Iso.trans_hom_comp_comp_eq_neg (F₁ := D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ]))
    (F₂ := D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ]))
    (G₁ := D((T.zeroLocusSubschemeι {f})^*[ModuleCat.{u + 1} Λ]))
    (G₂ := R((T.zeroLocusSubschemeι {f})_*[ModuleCat.{u + 1} Λ])) (shiftFunctor _ (1 : ℤ))
    (singleFunctorObjOrdinaryFiniteConstantIso Λ T) _ _ _ _ _ _ _ _ _ _ _
    (principal_supportedExtTateMap_eq Λ f κ) (principal_extClass_hom_eq Λ f κ ψ φ hC h)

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
    (principalKummerMap_spec Λ f t htq hT η hη hηt ψ hψ hC) _ (principalUnitIso_spec Λ f)
    (principalUnitIso_hom_comp_supportedExtTateMap Λ f κ ψ _ hC
      (principal_extClass_eq Λ f hI κ hκ t htq hT η hη hηt ψ hψ hC))

end AlgebraicGeometry.Etale
