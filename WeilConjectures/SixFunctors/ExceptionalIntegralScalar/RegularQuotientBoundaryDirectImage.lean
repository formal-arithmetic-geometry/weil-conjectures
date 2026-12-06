/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.RegularQuotientReverseCounit
public import WeilConjectures.SmoothPurity.PurCompactSupport.FiniteProperComparisonIso
import WeilConjectures.SixFunctors.Regular.RegularQuotientDirectImageScalar
import WeilConjectures.SixFunctors.Regular.RegularQuotientInjectiveKernel
import WeilConjectures.SixFunctors.Regular.RegularQuotientDirectImageShortExact
import WeilConjectures.AlgebraicGeometry.ProEtale.Ring.ProEtaleRingDirectImageDerivedUnit
import WeilConjectures.CategoryTheory.Adjunction.MateSymmCounit

/-! # Derived direct image preserves the regular-quotient Koszul boundary

For a morphism `g : U ⟶ V`, derived direct image `Rg_*` carries the Koszul boundary
`Res (Ext K) ⟶ K[1]` of the regular quotient `A → A/π^(n+1)` at `K` to the Koszul boundary at
`Rg_* K`, through the proper coefficient comparison `Rg_* ⋙ Ext ⟶ Ext ⋙ Rg_*`, the
restriction/direct image isomorphism and the shift isomorphism of `Rg_*`
(`regularQuotientBoundary_directImage`).

## Implementation details

Both sides are natural in `K`, so it suffices to compare them on `K = Z[-1]` for a K-injective
complex `Z` with injective terms. There the boundary is computed by the short exact sequence
`0 ⟶ Coind Z[-1] ⟶ Z[-1] ⟶ Z[-1] ⟶ 0` of multiplication by `π^(n+1)`
(`Augmentation.boundary_app_Q_of_shortExact`), and `g_*` carries this sequence to the
corresponding sequence for `g_* Z`: `g_*` preserves injectives, commutes with multiplication by
`π^(n+1)` (`complexScalar_directImage`) and with restriction of scalars, and computes `Rg_*` on
K-injective complexes.

The objects of this comparison live in several definitionally equal presentations of the module
categories, and the unifier is slow to identify them inside large terms. The individual
compatibilities are therefore proved as separate lemmas whose statements share one family of
`let`-bound data, and they are combined by the abstract diagram chases `boundary_chase` and
`cone_chase`.

## References

* [Stacks, Tag 0A70], [Stacks, Tag 0A71], [Stacks, Tag 07A6]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralScalar
open ConstructibleExceptionalCoefficients

attribute [-instance] PrincipalKoszulStrictReplacement.siteSmall
  PrincipalKoszulStrictReplacement.abSheafify PrincipalKoszulStrictReplacement.abLocallyBijective
  integralCoefficientAbSheafify integralCoefficientAbLocallyBijective
  scalarReductionSourceDerived scalarReductionTargetDerived
  GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local instance] HasDerivedCategory.standard
attribute [local irreducible] HasDerivedCategory.standard

private local instance (T : Scheme.{u}) : EssentiallySmall.{u + 1} T.ProEt :=
  essentiallySmallSelf.{0, u, u + 1} _
private local instance (T : Scheme.{u}) :
    HasSheafify (Scheme.ProEt.topology T) AddCommGrpCat.{u + 1} :=
  integralCoefficientAbSheafify.{u, u} T
private local instance (T : Scheme.{u}) :
    (Scheme.ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  integralCoefficientAbLocallyBijective.{u, u} T
attribute [local instance] scalarReductionRestrictionLimits scalarReductionRestrictionColimits

variable (l : ℕ) [Fact l.Prime] (E : FieldStage.{u} l) (n : ℕ) {U V : Scheme.{u}} (g : U ⟶ V)

private theorem descShortComplex_congr {C : Type*} [Category* C] [Abelian C]
    {A X : CochainComplex C ℤ} (f : A ⟶ X) {g₁ g₂ : X ⟶ X} (h : g₁ = g₂) (h₁ : f ≫ g₁ = 0)
    (h₂ : f ≫ g₂ = 0) :
    CochainComplex.mappingCone.descShortComplex (ShortComplex.mk f g₁ h₁) =
      CochainComplex.mappingCone.descShortComplex (ShortComplex.mk f g₂ h₂) := by
  subst h
  rfl

/-- Every object of the derived category is `Q (Z[-1])` for a K-injective complex `Z` with
injective terms. -/
private theorem exists_iso_Q_shift
    (N : DerivedCategory (scalarReductionSource.{u, u} l E.carrier U)) :
    ∃ Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ, Z.IsKInjective ∧
      (∀ i, Injective (Z.X i)) ∧ Nonempty (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧) ≅ N) := by
  obtain ⟨_, _, Rf, η, hRf⟩ :=
    SheafOfModules.grothendieckAbelian_and_functorial_kInjective_resolutionsOfUniverses.{
      u + 1, u, u + 1} (Scheme.ProEt.topology U)
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
  let K := DerivedCategory.Q.objPreimage (N⟦(1 : ℤ)⟧)
  obtain ⟨hq, hK, hinj⟩ := hRf K
  refine ⟨Rf.obj K, hK, hinj, ⟨?_⟩⟩
  have : IsIso (DerivedCategory.Q.map (η.app K)) := by
    have : QuasiIso (η.app K) := hq
    infer_instance
  exact (DerivedCategory.Q.commShiftIso (-1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso ((asIso (DerivedCategory.Q.map (η.app K))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso (N⟦(1 : ℤ)⟧)) ≪≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).app N

/-- The diagram chase behind `regularQuotientBoundary_directImage_Q`, in an arbitrary pair of
preadditive categories: the formulas `hV` and `hU` for the two boundaries, together with the
compatibilities `h₁`–`h₇`, determine `bV` after composing with the epimorphism `d`. -/
private theorem boundary_chase {C C' : Type*} [Category* C] [Category* C'] [Preadditive C]
    [Preadditive C'] (F : C' ⥤ C) [F.Additive]
    {P Q₁ W M A₁ A₂ A₃ A₅ B₁ E₁ E₂ F₁ F₃ : C} {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : C'}
    (d : P ⟶ Q₁) [Epi d] (bV : Q₁ ⟶ W) (bV' : P ⟶ M) (dsh : M ⟶ W)
    (v₁ : P ⟶ A₁) (v₂ : A₁ ⟶ A₂) (v₃ : A₂ ⟶ A₃) (v₄ : A₃ ⟶ A₅) (v₅ : A₅ ⟶ M)
    (pc : Q₁ ⟶ B₁) (ρ₁ : B₁ ⟶ F.obj Y₀) (cs : F.obj Y₅ ⟶ W) (bU : Y₀ ⟶ Y₅)
    (u₁ : Y₀ ⟶ Y₁) (u₂ : Y₁ ⟶ Y₂) (u₃ : Y₂ ⟶ Y₃) (u₄ : Y₃ ⟶ Y₄) (u₅ : Y₄ ⟶ Y₅)
    (s₁ : B₁ ⟶ E₁) (ρ₂ : E₁ ⟶ F.obj Y₁) (s₂ : E₁ ⟶ E₂) (ρ₃ : E₂ ⟶ F.obj Y₂) (w : A₂ ⟶ E₂)
    (q₁ : A₃ ⟶ F₁) (t₁ : F₁ ⟶ F.obj Y₃) (q₂ : F₁ ⟶ F₃) (t₂ : F₃ ⟶ F.obj Y₄)
    (q₄ : F₃ ⟶ A₅)
    (hL : d ≫ bV = bV' ≫ dsh) (hV : bV' = -(v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅))
    (hU : bU = -(u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅))
    (h₁ : s₁ ≫ ρ₂ = ρ₁ ≫ F.map u₁) (h₂ : s₂ ≫ ρ₃ = ρ₂ ≫ F.map u₂)
    (h₃ : d ≫ pc ≫ s₁ ≫ s₂ = v₁ ≫ v₂ ≫ w) (h₄ : w ≫ ρ₃ ≫ F.map u₃ = v₃ ≫ q₁ ≫ t₁)
    (h₅ : t₁ ≫ F.map u₄ = q₂ ≫ t₂) (h₆ : t₂ ≫ F.map u₅ ≫ cs = q₄ ≫ v₅ ≫ dsh)
    (h₇ : q₁ ≫ q₂ ≫ q₄ = v₄) :
    bV = pc ≫ ρ₁ ≫ F.map bU ≫ cs := by
  rw [← cancel_epi d, hL, hV, hU]
  simp only [Functor.map_neg, Functor.map_comp, Preadditive.neg_comp, Preadditive.comp_neg,
    neg_inj, Category.assoc]
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅, h₆,
    ← reassoc_of% h₇]

/-- Moving the inverses of `q` and `q'` in an equation `q' ≫ d = x ≫ d' ≫ F.map q`. -/
private theorem comp_map_inv_eq_of_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B : C} {X Y W : D} (q : A ⟶ B) [IsIso q] (q' : X ⟶ Y) [IsIso q'] (d : Y ⟶ F.obj B)
    (x : X ⟶ W) (d' : W ⟶ F.obj A) (h : q' ≫ d = x ≫ d' ≫ F.map q) :
    d ≫ F.map (inv q) = inv q' ≫ x ≫ d' := by
  rw [IsIso.eq_inv_comp, reassoc_of% h, ← F.map_comp, IsIso.hom_inv_id, F.map_id,
    Category.comp_id]

/-- Inverting the isomorphisms in an equation `w ≫ b ≫ c = d ≫ e ≫ f`. -/
private theorem comp_inv_eq_of_hom_eq {C : Type*} [Category* C] {A A' A'' B B' B'' : C}
    (w : A ⟶ B) (b : B ≅ B') (c : B' ≅ B'') (d : A ≅ A') (e : A' ≅ A'') (f : A'' ⟶ B'')
    (h : w ≫ b.hom ≫ c.hom = d.hom ≫ e.hom ≫ f) : f ≫ c.inv ≫ b.inv = e.inv ≫ d.inv ≫ w := by
  rw [← cancel_epi (d.hom ≫ e.hom), Category.assoc, ← reassoc_of% h]
  simp

/-- The diagram chase behind `regularQuotientBoundary_directImage_cone`. -/
private theorem cone_chase {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    (F : C₁ ⥤ C₂) (H : C₂ ⥤ C₃) {X₀ X₁ X₂ X₃ X₄ : C₁} {Y₁ Y₂ Y₃ W : C₂}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₀ ⟶ X₃) (x : X₃ ⟶ X₄) (y : X₄ ⟶ X₂)
    (P₁ : F.obj X₁ ⟶ Y₁) (P₂ : F.obj X₂ ⟶ Y₂) (r : Y₁ ⟶ Y₂) (s : Y₂ ⟶ Y₃) (σ : F.obj X₃ ⟶ W)
    (w : W ⟶ Y₃) (h₁ : a ≫ b = c ≫ x ≫ y) (h₂ : F.map b ≫ P₂ = P₁ ≫ r)
    (h₃ : F.map (x ≫ y) ≫ P₂ ≫ s = σ ≫ w) :
    H.map (F.map a) ≫ H.map P₁ ≫ H.map r ≫ H.map s = H.map (F.map c) ≫ H.map σ ≫ H.map w := by
  simp only [← H.map_comp]
  congr 1
  rw [← reassoc_of% h₂, ← F.map_comp_assoc, h₁, F.map_comp_assoc, h₃]

/-- Naturality of the restriction/direct image isomorphism, with both restrictions written as
`scalarReductionDerivedRestriction`. -/
private theorem restrictionDerivedDirectImage_hom_naturality
    {M M' : DerivedCategory (U.proEtaleRingModules
      ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U))} (x : M ⟶ M') :
    let R := PurCompactSupport.completed l E.carrier
    let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let RgS := proEtaleRingDerivedDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let ResV := scalarReductionDerivedRestriction.{u, u} l E.carrier V n
    let ρ := proEtaleRingRestrictionDerivedDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    ResV.map (RgS.map x) ≫ ρ.hom.app M' =
      ρ.hom.app M ≫ Rg.map ((scalarReductionDerivedRestriction.{u, u} l E.carrier U n).map x) :=
  (proEtaleRingRestrictionDerivedDirectImage g _ _ _ _ _ _ _ _ _).hom.naturality x

/-- `proEtaleRingRestrictionDerivedDirectImage_hom_app_Q`, with the restrictions written as
`scalarReductionDerivedRestriction` and `scalarReductionRestriction`. -/
private theorem restrictionDerivedDirectImage_hom_app_Q
    (C : CochainComplex (scalarReductionTarget.{u, u} l E.carrier U n) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let GS := proEtaleRingModuleDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let GSc := GS.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let resDI := proEtaleRingRestrictionDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let du := proEtaleRingDirectImageDerivedUnit g (R.ring V) (R.ring U) (R.pull g)
    let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let ResV := scalarReductionDerivedRestriction.{u, u} l E.carrier V n
    let ρ := proEtaleRingRestrictionDerivedDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let rfU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapDerivedCategoryFactors
    let rfV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapDerivedCategoryFactors
    ResV.map (proEtaleRingDirectImageDerivedUnit g (S.ring V) (S.ring U) (S.pull g) C) ≫
        ρ.hom.app (DerivedCategory.Q.obj C) ≫ Rg.map (rfU.hom.app C) =
      rfV.hom.app (GSc.obj C) ≫
        DerivedCategory.Q.map (((NatIso.mapHomologicalComplex resDI (.up ℤ)).app C).hom) ≫
        du (VcU.obj C) :=
  proEtaleRingRestrictionDerivedDirectImage_hom_app_Q _ _ _ _ _ _ _ _ _ _ C

/-- The inverse form of `restrictionDerivedDirectImage_hom_app_Q`. -/
private theorem directImageDerivedUnit_comp_restrictionDerivedDirectImage_inv_app
    (C : CochainComplex (scalarReductionTarget.{u, u} l E.carrier U n) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let GS := proEtaleRingModuleDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let GSc := GS.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let resDI := proEtaleRingRestrictionDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let du := proEtaleRingDirectImageDerivedUnit g (R.ring V) (R.ring U) (R.pull g)
    let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let ResV := scalarReductionDerivedRestriction.{u, u} l E.carrier V n
    let ρ := proEtaleRingRestrictionDerivedDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let rfU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapDerivedCategoryFactors
    let rfV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapDerivedCategoryFactors
    du (VcU.obj C) ≫ Rg.map (rfU.inv.app C) ≫ ρ.inv.app (DerivedCategory.Q.obj C) =
      DerivedCategory.Q.map (((NatIso.mapHomologicalComplex resDI (.up ℤ)).app C).inv) ≫
        rfV.inv.app (GSc.obj C) ≫
        ResV.map (proEtaleRingDirectImageDerivedUnit g (S.ring V) (S.ring U) (S.pull g) C) := by
  intro R S a GS GSc VcU resDI du Rg ResV ρ rfU rfV
  have h : ResV.map (proEtaleRingDirectImageDerivedUnit g (S.ring V) (S.ring U) (S.pull g) C) ≫
        ρ.hom.app (DerivedCategory.Q.obj C) ≫ Rg.map (rfU.hom.app C) =
      rfV.hom.app (GSc.obj C) ≫
        DerivedCategory.Q.map (((NatIso.mapHomologicalComplex resDI (.up ℤ)).app C).hom) ≫
        du (VcU.obj C) :=
    restrictionDerivedDirectImage_hom_app_Q l E n g C
  rw [← cancel_epi (rfV.hom.app (GSc.obj C) ≫
      DerivedCategory.Q.map (((NatIso.mapHomologicalComplex resDI (.up ℤ)).app C).hom)),
    Category.assoc, Category.assoc, ← reassoc_of% h]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

/-- Naturality of the derived unit of the direct image, for complexes written over
`scalarReductionSource`. -/
private theorem directImageDerivedUnit_naturality
    {K K' : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ} (h : K ⟶ K') :
    let R := PurCompactSupport.completed l E.carrier
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let du := proEtaleRingDirectImageDerivedUnit g (R.ring V) (R.ring U) (R.pull g)
    let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
    du K ≫ Rg.map (DerivedCategory.Q.map h) = DerivedCategory.Q.map (Gc.map h) ≫ du K' :=
  (proEtaleRingDirectImageDerivedUnit_naturality g _ _ _ h).symm

/-- Compatibility of the derived unit of the direct image with the shift by `1`, for complexes
written over `scalarReductionSource`. -/
private theorem directImageDerivedUnit_commShift
    (K : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let du := proEtaleRingDirectImageDerivedUnit g (R.ring V) (R.ring U) (R.pull g)
    let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
    du (K⟦(1 : ℤ)⟧) ≫
        Rg.map (((DerivedCategory.Q (C := scalarReductionSource.{u, u} l E.carrier U)).commShiftIso
          (1 : ℤ)).hom.app K) ≫
        (Rg.commShiftIso (1 : ℤ)).hom.app
          (DerivedCategory.Q.obj K : DerivedCategory (scalarReductionSource.{u, u} l E.carrier U)) =
      DerivedCategory.Q.map ((Gc.commShiftIso (1 : ℤ)).hom.app K) ≫
        ((DerivedCategory.Q (C := scalarReductionSource.{u, u} l E.carrier V)).commShiftIso
          (1 : ℤ)).hom.app (Gc.obj K) ≫
        (shiftFunctor (DerivedCategory (scalarReductionSource.{u, u} l E.carrier V)) (1 : ℤ)).map
          (du K) :=
  proEtaleRingDirectImageDerivedUnit_commShift g _ _ _ K 1

/-- The counit of restriction/coinduction, shifted by `-1`, is killed by `π^(n+1)`. -/
private theorem regularQuotientCounit_comp_scalar_eq_zero
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tU := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
      (reductionScalarSection l E.carrier U n)
    ε ≫ tU.app Z₁ = 0 := by
  intro _ _ _ _ _ _
  ext i : 1
  exact SheafOfModules.RegularQuotientCone.counit_scalar_zero _ _
    (reductionScalar_zero l E.carrier U n)
    (scalarReductionCoinductionAdjunction.{u} l E.carrier U n) (Z.X (i + -1))

/-- The shifted counit of restriction/coinduction and multiplication by `π^(n+1)` form a short
exact sequence. -/
private theorem regularQuotientCounit_shortExact
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ)
    (hZ : ∀ i, Injective (Z.X i)) :
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tU := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
      (reductionScalarSection l E.carrier U n)
    ∀ (hε : ε ≫ tU.app Z₁ = 0), (ShortComplex.mk ε (tU.app Z₁) hε).ShortExact := by
  intro _ _ _ _ _ _ _
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  have := hZ (i + -1)
  exact scalarReductionCoinduction_counit_shortExact l E.carrier U n (Z.X (i + -1))

/-- The image under `g_*` of the shifted counit is killed by `π^(n+1)`. -/
private theorem regularQuotientCounit_directImage_comp_scalar_eq_zero
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tU := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
      (reductionScalarSection l E.carrier U n)
    let tV := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier V)
      (reductionScalarSection l E.carrier V n)
    let ε' := Gc.map ε
    ε ≫ tU.app Z₁ = 0 → ε' ≫ tV.app (Gc.obj Z₁) = 0 := by
  intro _ _ _ _ _ _ _ _ _ _ _ hε
  exact directImage_map_comp_scalar_eq_zero l E.carrier g n _ hε

/-- For `Z` with injective terms, the image under `g_*` of the short exact sequence of the
shifted counit is short exact. -/
private theorem regularQuotientCounit_directImage_shortExact
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ)
    (hZ : ∀ i, Injective (Z.X i)) :
    let R := PurCompactSupport.completed l E.carrier
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tU := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
      (reductionScalarSection l E.carrier U n)
    let tV := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier V)
      (reductionScalarSection l E.carrier V n)
    ∀ (hε : ε ≫ tU.app Z₁ = 0), (ShortComplex.mk ε (tU.app Z₁) hε).ShortExact →
    let ε' := Gc.map ε
    ∀ (hε' : ε' ≫ tV.app (Gc.obj Z₁) = 0),
    (ShortComplex.mk ε' (tV.app (Gc.obj Z₁)) hε').ShortExact := by
  intro _ _ _ _ _ Z₁ _ _ _ _ hε hS _ _
  refine shortExact_directImage_scalar l E.carrier g n _ hε hS (fun i ↦ ?_)
  simp only [Z₁]
  exact hZ (i + -1)

/-- The Koszul boundary at `Z[-1]`, computed by the short exact sequence of the shifted
counit. -/
private theorem regularQuotientBoundary_app_Q_shift
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tU := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
      (reductionScalarSection l E.carrier U n)
    ∀ (hε : ε ≫ tU.app Z₁ = 0) (hS : (ShortComplex.mk ε (tU.app Z₁) hε).ShortExact),
    let e := (shiftFunctorCompIsoId
      (CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) (-1 : ℤ) 1 (by omega)).app
        (VcU.obj (Cc.obj Z))
    let ExtU := pbcDerivedExtend.{u} (a.map U)
    let rfU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapDerivedCategoryFactors
    let p := CochainComplex.mappingCone.descShortComplex (ShortComplex.mk ε (tU.app Z₁) hε)
    haveI : QuasiIso p := CochainComplex.mappingCone.quasiIso_descShortComplex hS
    let σU := ((pbcDerivedScalarAdjunction (a.map U)).homEquiv _ _).symm
      (DerivedCategory.Q.map ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom) ≫
        rfU.inv.app (Cc.obj Z))
    (regularQuotientBoundary l E n U).app (DerivedCategory.Q.obj Z₁) =
      -((scalarReductionDerivedRestriction.{u, u} l E.carrier U n).map
          (ExtU.map (inv (DerivedCategory.Q.map p))) ≫
        (scalarReductionDerivedRestriction.{u, u} l E.carrier U n).map σU ≫
        rfU.hom.app (Cc.obj Z) ≫ DerivedCategory.Q.map (e.inv ≫ ε⟦(1 : ℤ)⟧') ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app Z₁) := by
  intro _ _ _ _ _ ε _ hε hS e _ _ _ _
  exact regularQuotientBoundary_app_Q_of_shortExact l E n U ε hε hS e

/-- The Koszul boundary at `g_* Z[-1]`, computed by the image under `g_*` of the short exact
sequence of the shifted counit. -/
private theorem regularQuotientBoundary_app_Q_directImage_shift
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let GS := proEtaleRingModuleDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let GSc := GS.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let VcV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tV := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier V)
      (reductionScalarSection l E.carrier V n)
    let e := (shiftFunctorCompIsoId
      (CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) (-1 : ℤ) 1 (by omega)).app
        (VcU.obj (Cc.obj Z))
    let resDI := proEtaleRingRestrictionDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let ρc := (NatIso.mapHomologicalComplex resDI (.up ℤ)).app (Cc.obj Z)
    let e' : (Gc.obj A₁)⟦(1 : ℤ)⟧ ≅ VcV.obj (GSc.obj (Cc.obj Z)) :=
      ((Gc.commShiftIso (1 : ℤ)).app _).symm ≪≫ Gc.mapIso e ≪≫ ρc.symm
    let ε' := Gc.map ε
    ∀ (hε' : ε' ≫ tV.app (Gc.obj Z₁) = 0)
      (hS' : (ShortComplex.mk ε' (tV.app (Gc.obj Z₁)) hε').ShortExact),
    let ResV := scalarReductionDerivedRestriction.{u, u} l E.carrier V n
    let ExtV := pbcDerivedExtend.{u} (a.map V)
    let rfV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapDerivedCategoryFactors
    let p' := CochainComplex.mappingCone.descShortComplex
      (ShortComplex.mk ε' (tV.app (Gc.obj Z₁)) hε')
    haveI : QuasiIso p' := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
    let σV := ((pbcDerivedScalarAdjunction (a.map V)).homEquiv _ _).symm
      (DerivedCategory.Q.map ((CochainComplex.mappingCone.triangle ε').mor₃ ≫ e'.hom) ≫
        rfV.inv.app (GSc.obj (Cc.obj Z)))
    (regularQuotientBoundary l E n V).app (DerivedCategory.Q.obj (Gc.obj Z₁)) =
      -(ResV.map (ExtV.map (inv (DerivedCategory.Q.map p'))) ≫ ResV.map σV ≫
        rfV.hom.app (GSc.obj (Cc.obj Z)) ≫ DerivedCategory.Q.map (e'.inv ≫ ε'⟦(1 : ℤ)⟧') ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (Gc.obj Z₁)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e' ε' hε' hS' _ _ _ _ _
  exact regularQuotientBoundary_app_Q_of_shortExact l E n V ε' hε' hS' e'

/-- `g_*` carries the cone quasi-isomorphism of `Z[-1]` to that of `g_* Z[-1]`. -/
private theorem mapHomologicalComplexIso_inv_comp_descShortComplex
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tU := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
      (reductionScalarSection l E.carrier U n)
    let tV := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier V)
      (reductionScalarSection l E.carrier V n)
    ∀ (hε : ε ≫ tU.app Z₁ = 0),
    let ε' := Gc.map ε
    ∀ (hε' : ε' ≫ tV.app (Gc.obj Z₁) = 0),
    let p := CochainComplex.mappingCone.descShortComplex (ShortComplex.mk ε (tU.app Z₁) hε)
    let p' := CochainComplex.mappingCone.descShortComplex
      (ShortComplex.mk ε' (tV.app (Gc.obj Z₁)) hε')
    (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫ Gc.map p = p' := by
  intro _ G Gc _ _ Z₁ _ ε tU _ hε ε' _ p p'
  have hp' : p' = CochainComplex.mappingCone.descShortComplex
      ((ShortComplex.mk ε (tU.app Z₁) hε).map Gc) :=
    descShortComplex_congr ε' (complexScalar_directImage l E.carrier g n Z₁) _ _
  have h₀ := CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex G
    (ShortComplex.mk ε (tU.app Z₁) hε)
  rw [hp']
  exact (Iso.inv_comp_eq _).2 h₀.symm

/-- The derived unit of `g_*` intertwines the cone presentations of `Z[-1]` and `g_* Z[-1]`. -/
private theorem directImageDerivedUnit_comp_inv_descShortComplex
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tU := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
      (reductionScalarSection l E.carrier U n)
    let tV := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier V)
      (reductionScalarSection l E.carrier V n)
    ∀ (hε : ε ≫ tU.app Z₁ = 0) (hS : (ShortComplex.mk ε (tU.app Z₁) hε).ShortExact),
    let ε' := Gc.map ε
    ∀ (hε' : ε' ≫ tV.app (Gc.obj Z₁) = 0)
      (hS' : (ShortComplex.mk ε' (tV.app (Gc.obj Z₁)) hε').ShortExact),
    let du := proEtaleRingDirectImageDerivedUnit g (R.ring V) (R.ring U) (R.pull g)
    let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let p := CochainComplex.mappingCone.descShortComplex (ShortComplex.mk ε (tU.app Z₁) hε)
    let p' := CochainComplex.mappingCone.descShortComplex
      (ShortComplex.mk ε' (tV.app (Gc.obj Z₁)) hε')
    haveI : QuasiIso p := CochainComplex.mappingCone.quasiIso_descShortComplex hS
    haveI : QuasiIso p' := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
    (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫ Gc.map p = p' →
    du Z₁ ≫ Rg.map (inv (DerivedCategory.Q.map p)) =
      inv (DerivedCategory.Q.map p') ≫
        DerivedCategory.Q.map (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫
        du (CochainComplex.mappingCone ε) := by
  intro R G Gc _ _ Z₁ _ ε _ _ _ hS _ _ hS' du Rg p p' hL1
  have : QuasiIso p := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have : QuasiIso p' := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
  have hnat : DerivedCategory.Q.map (Gc.map p) ≫ du Z₁ =
      du (CochainComplex.mappingCone ε) ≫ Rg.map (DerivedCategory.Q.map p) :=
    proEtaleRingDirectImageDerivedUnit_naturality g (R.ring V) (R.ring U) (R.pull g) p
  exact comp_map_inv_eq_of_eq Rg _ _ _ _ _ ((congrArg (· ≫ du Z₁)
    ((congrArg DerivedCategory.Q.map hL1).symm.trans (Functor.map_comp _ _ _))).trans
    ((Category.assoc _ _ _).trans (congrArg
      (DerivedCategory.Q.map (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫ ·)
      hnat)))

/-- `g_*` carries the cone triangle of `ε` to the cone triangle of `g_* ε`. -/
private theorem mappingCone_triangle_mor₃_directImage
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let GS := proEtaleRingModuleDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let GSc := GS.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let VcV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let e := (shiftFunctorCompIsoId
      (CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) (-1 : ℤ) 1 (by omega)).app
        (VcU.obj (Cc.obj Z))
    let resDI := proEtaleRingRestrictionDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let ρc := (NatIso.mapHomologicalComplex resDI (.up ℤ)).app (Cc.obj Z)
    let e' : (Gc.obj A₁)⟦(1 : ℤ)⟧ ≅ VcV.obj (GSc.obj (Cc.obj Z)) :=
      ((Gc.commShiftIso (1 : ℤ)).app _).symm ≪≫ Gc.mapIso e ≪≫ ρc.symm
    let ε' := Gc.map ε
    DerivedCategory.Q.map (CochainComplex.mappingCone.triangle ε').mor₃ ≫
        DerivedCategory.Q.map e'.hom =
      DerivedCategory.Q.map (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫
        DerivedCategory.Q.map (Gc.map ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom)) ≫
        DerivedCategory.Q.map ρc.inv := by
  intro _ _ _ G _ Gc _ _ _ _ _ _ ε e _ ρc e' ε'
  have h₃ : (CochainComplex.mappingCone.triangle ε').mor₃ =
      (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫
      Gc.map (CochainComplex.mappingCone.triangle ε).mor₃ ≫
        (Gc.commShiftIso (1 : ℤ)).hom.app _ :=
    (Iso.eq_inv_comp _).2 (CochainComplex.mappingCone.map_δ ε G).symm
  simp only [← Functor.map_comp]
  congr 1
  rw [h₃]
  simp only [e', Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Category.assoc,
    Functor.map_comp]
  erw [Iso.hom_inv_id_app_assoc]

/-- The adjoint transposes of the cone boundaries at `Z[-1]` and `g_* Z[-1]` are compatible with
the derived units of `g_*` and the proper coefficient comparison. -/
private theorem pbcDerivedScalarAdjunction_homEquiv_symm_directImage
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let GS := proEtaleRingModuleDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let GSc := GS.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let VcV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let e := (shiftFunctorCompIsoId
      (CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) (-1 : ℤ) 1 (by omega)).app
        (VcU.obj (Cc.obj Z))
    let resDI := proEtaleRingRestrictionDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let ρc := (NatIso.mapHomologicalComplex resDI (.up ℤ)).app (Cc.obj Z)
    let e' : (Gc.obj A₁)⟦(1 : ℤ)⟧ ≅ VcV.obj (GSc.obj (Cc.obj Z)) :=
      ((Gc.commShiftIso (1 : ℤ)).app _).symm ≪≫ Gc.mapIso e ≪≫ ρc.symm
    let ε' := Gc.map ε
    let du := proEtaleRingDirectImageDerivedUnit g (R.ring V) (R.ring U) (R.pull g)
    let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let RgS := proEtaleRingDerivedDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let ResV := scalarReductionDerivedRestriction.{u, u} l E.carrier V n
    let ExtV := pbcDerivedExtend.{u} (a.map V)
    let ρ := proEtaleRingRestrictionDerivedDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let rfU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapDerivedCategoryFactors
    let rfV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapDerivedCategoryFactors
    let σU := ((pbcDerivedScalarAdjunction (a.map U)).homEquiv _ _).symm
      (DerivedCategory.Q.map ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom) ≫
        rfU.inv.app (Cc.obj Z))
    let σV := ((pbcDerivedScalarAdjunction (a.map V)).homEquiv _ _).symm
      (DerivedCategory.Q.map ((CochainComplex.mappingCone.triangle ε').mor₃ ≫ e'.hom) ≫
        rfV.inv.app (GSc.obj (Cc.obj Z)))
    let duS := proEtaleRingDirectImageDerivedUnit g (S.ring V) (S.ring U) (S.pull g) (Cc.obj Z)
    du (VcU.obj (Cc.obj Z)) ≫ Rg.map (rfU.inv.app (Cc.obj Z)) ≫
        ρ.inv.app (DerivedCategory.Q.obj (Cc.obj Z)) =
      DerivedCategory.Q.map ρc.inv ≫ rfV.inv.app (GSc.obj (Cc.obj Z)) ≫ ResV.map duS →
    DerivedCategory.Q.map (CochainComplex.mappingCone.triangle ε').mor₃ ≫
        DerivedCategory.Q.map e'.hom =
      DerivedCategory.Q.map (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫
        DerivedCategory.Q.map (Gc.map ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom)) ≫
        DerivedCategory.Q.map ρc.inv →
    ExtV.map (DerivedCategory.Q.map (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫
        du (CochainComplex.mappingCone ε)) ≫
      (PurCompactSupport.properComparison a g).app
        (DerivedCategory.Q.obj (CochainComplex.mappingCone ε)) ≫ RgS.map σU = σV ≫ duS := by
  intro R _ a _ _ _ _ _ _ _ _ _ ε e _ _ _ _ _ _ _ _ _ ρ _ _ σU _ _ step₄' L2'
  have hnat₂ := proEtaleRingDirectImageDerivedUnit_naturality g (R.ring V) (R.ring U) (R.pull g)
    ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom)
  apply ((pbcDerivedScalarAdjunction (a.map V)).homEquiv _ _).injective
  have hm := homEquiv_mateEquiv_symm_app_comp (pbcDerivedScalarAdjunction (a.map U))
    (pbcDerivedScalarAdjunction (a.map V)) (TwoSquare.mk _ _ _ _ ρ.inv) σU
  rw [Adjunction.homEquiv_naturality_left]
  erw [hm]
  rw [Adjunction.homEquiv_naturality_right]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% L2', ← step₄', reassoc_of% hnat₂]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- The compatibility of the cone presentations of the Koszul boundaries at `Z[-1]` and at
`g_* Z[-1]` with the derived units of `g_*`. -/
private theorem regularQuotientBoundary_directImage_cone
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let GS := proEtaleRingModuleDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let GSc := GS.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let VcV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let tU := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
      (reductionScalarSection l E.carrier U n)
    let tV := SheafOfModules.RegularQuotientCone.complexScalar
      (completedIntegralCommRingSheafUnrestricted l E.carrier V)
      (reductionScalarSection l E.carrier V n)
    ∀ (hε : ε ≫ tU.app Z₁ = 0) (hS : (ShortComplex.mk ε (tU.app Z₁) hε).ShortExact),
    let e := (shiftFunctorCompIsoId
      (CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) (-1 : ℤ) 1 (by omega)).app
        (VcU.obj (Cc.obj Z))
    let resDI := proEtaleRingRestrictionDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let ρc := (NatIso.mapHomologicalComplex resDI (.up ℤ)).app (Cc.obj Z)
    let e' : (Gc.obj A₁)⟦(1 : ℤ)⟧ ≅ VcV.obj (GSc.obj (Cc.obj Z)) :=
      ((Gc.commShiftIso (1 : ℤ)).app _).symm ≪≫ Gc.mapIso e ≪≫ ρc.symm
    let ε' := Gc.map ε
    ∀ (hε' : ε' ≫ tV.app (Gc.obj Z₁) = 0)
      (hS' : (ShortComplex.mk ε' (tV.app (Gc.obj Z₁)) hε').ShortExact),
    let du := proEtaleRingDirectImageDerivedUnit g (R.ring V) (R.ring U) (R.pull g)
    let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let RgS := proEtaleRingDerivedDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let ResV := scalarReductionDerivedRestriction.{u, u} l E.carrier V n
    let ExtU := pbcDerivedExtend.{u} (a.map U)
    let ExtV := pbcDerivedExtend.{u} (a.map V)
    let rfU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapDerivedCategoryFactors
    let rfV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapDerivedCategoryFactors
    let p := CochainComplex.mappingCone.descShortComplex (ShortComplex.mk ε (tU.app Z₁) hε)
    let p' := CochainComplex.mappingCone.descShortComplex
      (ShortComplex.mk ε' (tV.app (Gc.obj Z₁)) hε')
    haveI : QuasiIso p := CochainComplex.mappingCone.quasiIso_descShortComplex hS
    haveI : QuasiIso p' := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
    let σU := ((pbcDerivedScalarAdjunction (a.map U)).homEquiv _ _).symm
      (DerivedCategory.Q.map ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom) ≫
        rfU.inv.app (Cc.obj Z))
    let σV := ((pbcDerivedScalarAdjunction (a.map V)).homEquiv _ _).symm
      (DerivedCategory.Q.map ((CochainComplex.mappingCone.triangle ε').mor₃ ≫ e'.hom) ≫
        rfV.inv.app (GSc.obj (Cc.obj Z)))
    let duS := proEtaleRingDirectImageDerivedUnit g (S.ring V) (S.ring U) (S.pull g) (Cc.obj Z)
    du Z₁ ≫ Rg.map (inv (DerivedCategory.Q.map p)) =
      inv (DerivedCategory.Q.map p') ≫
        DerivedCategory.Q.map (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫
        du (CochainComplex.mappingCone ε) →
    ExtV.map (DerivedCategory.Q.map (CochainComplex.mappingCone.mapHomologicalComplexIso ε G).inv ≫
        du (CochainComplex.mappingCone ε)) ≫
      (PurCompactSupport.properComparison a g).app
        (DerivedCategory.Q.obj (CochainComplex.mappingCone ε)) ≫ RgS.map σU = σV ≫ duS →
    ResV.map (ExtV.map (du Z₁)) ≫
      ResV.map ((PurCompactSupport.properComparison a g).app
        (DerivedCategory.Q.obj Z₁ : DerivedCategory (scalarReductionSource.{u, u} l E.carrier U))) ≫
      ResV.map (RgS.map (ExtU.map (inv (DerivedCategory.Q.map p)))) ≫ ResV.map (RgS.map σU) =
    ResV.map (ExtV.map (inv (DerivedCategory.Q.map p'))) ≫ ResV.map σV ≫ ResV.map duS := by
  intro _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ _ _ _ _ _ _ ResV _ ExtV _ _ p _ _ _ _ hF1 hKE
  have : QuasiIso p := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  exact cone_chase ExtV ResV _ _ _ _ _ _ _ _ _ _ _ hF1
    ((PurCompactSupport.properComparison a g).naturality (inv (DerivedCategory.Q.map p))) hKE

/-- `g_*` commutes with the shift of the morphism `e⁻¹ ≫ ε[1]`. -/
private theorem directImage_map_shift_comp
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) :
    let R := PurCompactSupport.completed l E.carrier
    let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
    let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
    let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
    let GS := proEtaleRingModuleDirectImage g (S.ring V) (S.ring U) (S.pull g)
    let Gc := G.mapHomologicalComplex (.up ℤ)
    let GSc := GS.mapHomologicalComplex (.up ℤ)
    let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let VcV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapHomologicalComplex (.up ℤ)
    let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
    let Z₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ := Z⟦(-1 : ℤ)⟧
    let A₁ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ :=
      (VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧
    let ε : A₁ ⟶ Z₁ :=
      (((scalarReductionCoinductionAdjunction.{u} l E.carrier U n).mapHomologicalComplex
        (.up ℤ)).counit.app Z)⟦(-1 : ℤ)⟧'
    let e := (shiftFunctorCompIsoId
      (CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) (-1 : ℤ) 1 (by omega)).app
        (VcU.obj (Cc.obj Z))
    let resDI := proEtaleRingRestrictionDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
    let ρc := (NatIso.mapHomologicalComplex resDI (.up ℤ)).app (Cc.obj Z)
    let e' : (Gc.obj A₁)⟦(1 : ℤ)⟧ ≅ VcV.obj (GSc.obj (Cc.obj Z)) :=
      ((Gc.commShiftIso (1 : ℤ)).app _).symm ≪≫ Gc.mapIso e ≪≫ ρc.symm
    let ε' := Gc.map ε
    DerivedCategory.Q.map ρc.hom ≫ DerivedCategory.Q.map (Gc.map (e.inv ≫ ε⟦(1 : ℤ)⟧')) ≫
      DerivedCategory.Q.map ((Gc.commShiftIso (1 : ℤ)).hom.app Z₁) =
    DerivedCategory.Q.map (e'.inv ≫
      (shiftFunctor (CochainComplex (scalarReductionSource.{u, u} l E.carrier V) ℤ) (1 : ℤ)).map
        ε') := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp only [← Functor.map_comp]
  congr 1

/-- The compatibility of the Koszul boundary with `Rg_*` on `Q (Z[-1])` for a K-injective complex
`Z` with injective terms. -/
private theorem regularQuotientBoundary_directImage_Q
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) [Z.IsKInjective]
    (hZ : ∀ i, Injective (Z.X i)) :
    (regularQuotientBoundary l E n V).app
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).obj
            (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧) :
              DerivedCategory (scalarReductionSource.{u, u} l E.carrier U))) =
      (scalarReductionDerivedRestriction.{u, u} l E.carrier V n).map
          ((PurCompactSupport.properComparison
            (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g).app
              (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧) :
                DerivedCategory (scalarReductionSource.{u, u} l E.carrier U))) ≫
        (proEtaleRingRestrictionDerivedDirectImage g
          ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map U)
          ((PurCompactSupport.completed l E.carrier).pull g)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).pull g)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).square g)).hom.app
          _ ≫
        (proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).map
            ((regularQuotientBoundary l E n U).app (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧))) ≫
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).commShiftIso (1 : ℤ)).hom.app
            (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧) :
              DerivedCategory (scalarReductionSource.{u, u} l E.carrier U)) := by
  have hε := regularQuotientCounit_comp_scalar_eq_zero l E n Z
  have hS := regularQuotientCounit_shortExact l E n Z hZ hε
  have hε' := regularQuotientCounit_directImage_comp_scalar_eq_zero l E n g Z hε
  have hS' := regularQuotientCounit_directImage_shortExact l E n g Z hZ hε hS hε'
  have : IsIso (proEtaleRingDirectImageDerivedUnit g
      ((PurCompactSupport.completed l E.carrier).ring V)
      ((PurCompactSupport.completed l E.carrier).ring U)
      ((PurCompactSupport.completed l E.carrier).pull g)
      (Z⟦(-1 : ℤ)⟧ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ)) :=
    isIso_proEtaleRingDirectImageDerivedUnit _ _ _ _ (Z⟦(-1 : ℤ)⟧)
  exact boundary_chase (proEtaleRingDerivedDirectImage g
      ((PurCompactSupport.completed l E.carrier).ring V)
      ((PurCompactSupport.completed l E.carrier).ring U)
      ((PurCompactSupport.completed l E.carrier).pull g))
    (hL := (regularQuotientBoundary l E n V).naturality (proEtaleRingDirectImageDerivedUnit g
      ((PurCompactSupport.completed l E.carrier).ring V)
      ((PurCompactSupport.completed l E.carrier).ring U)
      ((PurCompactSupport.completed l E.carrier).pull g)
      (Z⟦(-1 : ℤ)⟧ : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ)))
    (hV := regularQuotientBoundary_app_Q_directImage_shift l E n g Z hε' hS')
    (hU := regularQuotientBoundary_app_Q_shift l E n Z hε hS)
    (h₁ := restrictionDerivedDirectImage_hom_naturality l E n g _)
    (h₂ := restrictionDerivedDirectImage_hom_naturality l E n g _)
    (h₃ := regularQuotientBoundary_directImage_cone l E n g Z hε hS hε' hS'
      (directImageDerivedUnit_comp_inv_descShortComplex l E n g Z hε hS hε' hS'
        (mapHomologicalComplexIso_inv_comp_descShortComplex l E n g Z hε hε'))
      (pbcDerivedScalarAdjunction_homEquiv_symm_directImage l E n g Z
        (directImageDerivedUnit_comp_restrictionDerivedDirectImage_inv_app l E n g _)
        (mappingCone_triangle_mor₃_directImage l E n g Z)))
    (h₄ := restrictionDerivedDirectImage_hom_app_Q l E n g _)
    (h₅ := directImageDerivedUnit_naturality l E g _)
    (h₆ := directImageDerivedUnit_commShift l E g _)
    (h₇ := directImage_map_shift_comp l E n g Z)

/-- Derived direct image carries the regular-quotient Koszul boundary at `K` to the Koszul
boundary at `Rg_* K`. -/
theorem regularQuotientBoundary_directImage
    (N : DerivedCategory (scalarReductionSource.{u, u} l E.carrier U)) :
    (regularQuotientBoundary l E n V).app
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).obj N) =
      (scalarReductionDerivedRestriction.{u, u} l E.carrier V n).map
          ((PurCompactSupport.properComparison
            (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g).app N) ≫
        (proEtaleRingRestrictionDerivedDirectImage g
          ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map U)
          ((PurCompactSupport.completed l E.carrier).pull g)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).pull g)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).square g)).hom.app
          _ ≫
        (proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).map
            ((regularQuotientBoundary l E n U).app N) ≫
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).commShiftIso (1 : ℤ)).hom.app N := by
  let Rg := proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
    ((PurCompactSupport.completed l E.carrier).ring U)
    ((PurCompactSupport.completed l E.carrier).pull g)
  let F₂ : Rg ⋙ (pbcDerivedExtend.{u}
      ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V) ⋙
        scalarReductionDerivedRestriction.{u, u} l E.carrier V n) ⟶
      Rg ⋙ shiftFunctor _ (1 : ℤ) :=
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (PurCompactSupport.properComparison
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g)
        (scalarReductionDerivedRestriction.{u, u} l E.carrier V n) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (proEtaleRingRestrictionDerivedDirectImage g
          ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map U)
          ((PurCompactSupport.completed l E.carrier).pull g)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).pull g)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).square g)).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (regularQuotientBoundary l E n U) Rg ≫ (Rg.commShiftIso (1 : ℤ)).hom
  have key : Functor.whiskerLeft Rg (regularQuotientBoundary l E n V) = F₂ := by
    ext M
    obtain ⟨Z, hZ, hinj, ⟨e⟩⟩ := exists_iso_Q_shift l E M
    rw [← cancel_epi ((Rg ⋙ (pbcDerivedExtend.{u}
      ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V) ⋙
        scalarReductionDerivedRestriction.{u, u} l E.carrier V n)).map e.hom),
      NatTrans.naturality, NatTrans.naturality]
    congr 1
    simp only [F₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
    exact regularQuotientBoundary_directImage_Q l E n g Z hinj
  have h := congr_app key N
  simp only [F₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp] at h
  exact h

end WeilConjectures.ExceptionalIntegralScalar
