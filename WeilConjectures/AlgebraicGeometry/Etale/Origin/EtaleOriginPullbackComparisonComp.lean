/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginPullbackComparison
public import WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantRingPullbackRealization
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarCoherence

/-!
# The étale to pro-étale comparison and the composition of derived pullbacks

The comparison `C` from étale to pro-étale constant finite coefficients intertwines the derived
pullbacks (`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPullbackIso`).
We show that these isomorphisms are compatible with the composition isomorphisms of the étale and
of the pro-étale constant-ring derived pullbacks.

## Main statements

* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence`:
  the commutations `Lg^* ⋙ C ≅ C ⋙ Lg^*` are compatible with composition.

## Implementation details

The comparison `C` is the derived functor of the comparison `ν^*` from étale to pro-étale sheaves
followed by the realization of pro-étale sheaves of `A`-modules as modules over the constant ring
sheaf. Accordingly, `finiteCoefficientIntrinsicDerivedComparisonPullbackIso` is the horizontal
composite of the commutation for `ν^*`, compatible with composition by
`AlgebraicGeometry.ProEtale.derivedComparisonUpperStarUpperStarIso_compCoherence`, and of the
commutation for the realization, compatible with composition by
`AlgebraicGeometry.Scheme.proEtaleConstantRingDerivedPullbackRealizationIso_comp`, up to the
identification `D(ν^* ⋙ E) ≅ D(ν^*) ⋙ D(E)`. Horizontal composites of compatible commutations are
compatible (`CategoryTheory.CompCoherence.hComp`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace CategoryTheory

variable {C₃ C₂ C₁ D₃ D₂ D₁ E₃ E₂ E₁ : Type*} [Category* C₃] [Category* C₂] [Category* C₁]
  [Category* D₃] [Category* D₂] [Category* D₁] [Category* E₃] [Category* E₂] [Category* E₁]
  {G₃ : C₃ ⥤ D₃} {G₂ : C₂ ⥤ D₂} {G₁ : C₁ ⥤ D₁} {H₃ : D₃ ⥤ E₃} {H₂ : D₂ ⥤ E₂} {H₁ : D₁ ⥤ E₁}
  {mg : C₃ ⥤ C₂} {mf : C₂ ⥤ C₁} {mfg : C₃ ⥤ C₁} {sg : D₃ ⥤ D₂} {sf : D₂ ⥤ D₁} {sfg : D₃ ⥤ D₁}
  {tg : E₃ ⥤ E₂} {tf : E₂ ⥤ E₁} {tfg : E₃ ⥤ E₁}

/-- The horizontal composite `m ⋙ G ⋙ H ≅ (G ⋙ H) ⋙ t` of commutations `m ⋙ G ≅ G ⋙ s` and
`s ⋙ H ≅ H ⋙ t`. -/
abbrev CompCoherence.hCompIso {G : C₃ ⥤ D₃} {G' : C₂ ⥤ D₂} {H : D₃ ⥤ E₃} {H' : D₂ ⥤ E₂}
    {m : C₃ ⥤ C₂} {s : D₃ ⥤ D₂} {t : E₃ ⥤ E₂} (i : m ⋙ G' ≅ G ⋙ s) (j : s ⋙ H' ≅ H ⋙ t) :
    m ⋙ G' ⋙ H' ≅ (G ⋙ H) ⋙ t :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i H' ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft G j ≪≫ (Functor.associator _ _ _).symm

/-- Horizontal composites of commutations compatible with composition isomorphisms are
compatible with them. -/
theorem CompCoherence.hComp {Cm : mfg ≅ mg ⋙ mf} {Cs : sfg ≅ sg ⋙ sf} {Ct : tfg ≅ tg ⋙ tf}
    {ig : mg ⋙ G₂ ≅ G₃ ⋙ sg} {iF : mf ⋙ G₁ ≅ G₂ ⋙ sf} {ifg : mfg ⋙ G₁ ≅ G₃ ⋙ sfg}
    {jg : sg ⋙ H₂ ≅ H₃ ⋙ tg} {jF : sf ⋙ H₁ ≅ H₂ ⋙ tf} {jfg : sfg ⋙ H₁ ≅ H₃ ⋙ tfg}
    (hi : CompCoherence Cm Cs ig iF ifg) (hj : CompCoherence Cs Ct jg jF jfg) :
    CompCoherence Cm Ct (CompCoherence.hCompIso ig jg) (CompCoherence.hCompIso iF jF)
      (CompCoherence.hCompIso ifg jfg) := by
  intro M
  have nj := jF.hom.naturality (ig.hom.app M)
  dsimp at nj ⊢
  simp only [Category.id_comp, Category.comp_id, Category.assoc, Functor.map_comp]
  rw [hj (G₃.obj M), ← H₁.map_comp_assoc, hi M]
  simp only [Functor.map_comp]
  simp only [Category.assoc] at nj ⊢
  rw [reassoc_of% nj]

/-- Compatibility of commutations `m ⋙ G ≅ G ⋙ s` with composition isomorphisms is preserved by
replacing the vertical functors `G` by isomorphic functors `G ≅ K` (compare
`CategoryTheory.compCoherence_of_isoConj`, which replaces the horizontal functors). -/
theorem CompCoherence.conjVertical {K₃ : C₃ ⥤ D₃} {K₂ : C₂ ⥤ D₂} {K₁ : C₁ ⥤ D₁}
    (c₃ : G₃ ≅ K₃) (c₂ : G₂ ≅ K₂) (c₁ : G₁ ≅ K₁) {Cm : mfg ≅ mg ⋙ mf} {Cs : sfg ≅ sg ⋙ sf}
    {ig : mg ⋙ G₂ ≅ G₃ ⋙ sg} {iF : mf ⋙ G₁ ≅ G₂ ⋙ sf} {ifg : mfg ⋙ G₁ ≅ G₃ ⋙ sfg}
    (h : CompCoherence Cm Cs ig iF ifg) :
    CompCoherence Cm Cs
      (Functor.isoWhiskerLeft mg c₂.symm ≪≫ ig ≪≫ Functor.isoWhiskerRight c₃ sg)
      (Functor.isoWhiskerLeft mf c₁.symm ≪≫ iF ≪≫ Functor.isoWhiskerRight c₂ sf)
      (Functor.isoWhiskerLeft mfg c₁.symm ≪≫ ifg ≪≫ Functor.isoWhiskerRight c₃ sfg) := by
  intro M
  have nC := Cs.hom.naturality (c₃.hom.app M)
  have nc := c₁.inv.naturality (Cm.hom.app M)
  dsimp at nC nc ⊢
  simp only [Category.assoc]
  rw [nC, reassoc_of% (h M), reassoc_of% nc]
  simp only [Functor.map_comp]
  rw [← sf.map_comp_assoc, Iso.hom_inv_id_app, sf.map_id, Category.id_comp]

end CategoryTheory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] [Finite A]

/-- The commutation `Lg^* ⋙ C ≅ C ⋙ Lg^*` is the horizontal composite of the commutation for
`ν^*` and of the commutation for the realization, up to `D(ν^* ⋙ E) ≅ D(ν^*) ⋙ D(E)`. -/
private theorem finiteCoefficientIntrinsicDerivedComparisonPullbackIso_eq {Z Y : Scheme.{u}}
    (g : Z ⟶ Y) :
    finiteCoefficientIntrinsicDerivedComparisonPullbackIso A g =
      Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
        CompCoherence.hCompIso
          (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g).symm
          (proEtaleConstantRingDerivedPullbackRealizationIso A g) ≪≫
        Functor.isoWhiskerRight (Functor.mapDerivedCategoryCompIso _ _) _ := by
  have htr := Functor.mapDerivedCategoryNatIso_trans
    (Functor.isoWhiskerLeft (sfIntrinsicModuleEquivalence Y A).functor
      (openSquarePullbackModel A g))
    ((sfIntrinsicModuleEquivalence Y A).funInvIdAssoc
      (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g ⋙
        (sfIntrinsicModuleEquivalence Z A).functor))
  have hwl := Functor.mapDerivedCategoryNatIso_isoWhiskerLeft
    (sfIntrinsicModuleEquivalence Y A).functor (openSquarePullbackModel A g)
  have htr' := Iso.inv_ext (f := Functor.mapDerivedCategoryNatIso
      (Functor.isoWhiskerLeft (sfIntrinsicModuleEquivalence Y A).functor
        (openSquarePullbackModel A g) ≪≫
      (sfIntrinsicModuleEquivalence Y A).funInvIdAssoc
        (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g ⋙
          (sfIntrinsicModuleEquivalence Z A).functor)))
    (g := (Functor.mapDerivedCategoryNatIso ((sfIntrinsicModuleEquivalence Y A).funInvIdAssoc
        (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g ⋙
          (sfIntrinsicModuleEquivalence Z A).functor))).inv ≫
      (Functor.mapDerivedCategoryNatIso
        (Functor.isoWhiskerLeft (sfIntrinsicModuleEquivalence Y A).functor
          (openSquarePullbackModel A g))).inv) (by simp [htr])
  have hwl' (X : DerivedCategory
      (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))) :
      (Functor.mapDerivedCategoryCompIso (sfIntrinsicModuleEquivalence Y A).functor
          (sfIntrinsicPullback A g)).inv.app X ≫
        (Functor.mapDerivedCategoryNatIso (openSquarePullbackModel A g)).inv.app
          ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.obj X) =
      (Functor.mapDerivedCategoryNatIso
          (Functor.isoWhiskerLeft (sfIntrinsicModuleEquivalence Y A).functor
            (openSquarePullbackModel A g))).inv.app X ≫
        (Functor.mapDerivedCategoryCompIso (sfIntrinsicModuleEquivalence Y A).functor
          (proEtaleConstantRingPullback A g)).inv.app X := by
    have h := NatTrans.congr_app hwl X
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
    rw [← cancel_epi ((Functor.mapDerivedCategoryNatIso
      (Functor.isoWhiskerLeft (sfIntrinsicModuleEquivalence Y A).functor
        (openSquarePullbackModel A g))).hom.app X), reassoc_of% h]
    simp
  ext K
  simp [finiteCoefficientIntrinsicDerivedComparisonPullbackIso,
    proEtaleConstantRingDerivedPullbackRealizationIso, proEtaleConstantRingPullbackRealizationIso,
    sfIntrinsicDerivedPullbackSquare, openSquareDerivedPullbackModel, htr',
    Functor.mapDerivedCategoryNatIso_symm, reassoc_of% (hwl' _)]
  rfl

/-- The commutations `Lg^* ⋙ C ≅ C ⋙ Lg^*` of the comparison `C` from étale to pro-étale constant
coefficients with the derived pullbacks are compatible with the composition isomorphisms of the
étale and of the pro-étale constant-ring derived pullbacks. -/
theorem finiteCoefficientIntrinsicDerivedComparisonPullbackIso_compCoherence {X Y Z : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ Z) :
    CompCoherence (Etale.leftDerivedUpperStarComp (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) p q)
      (proEtaleConstantRingPullbackComposition p q A).symm
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A q)
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A p)
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso A (p ≫ q)) := by
  rw [finiteCoefficientIntrinsicDerivedComparisonPullbackIso_eq A q,
    finiteCoefficientIntrinsicDerivedComparisonPullbackIso_eq A p,
    finiteCoefficientIntrinsicDerivedComparisonPullbackIso_eq A (p ≫ q)]
  exact CompCoherence.conjVertical _ _ _ (CompCoherence.hComp
    (derivedComparisonUpperStarUpperStarIso_compCoherence _ p q)
    fun M ↦ (proEtaleConstantRingDerivedPullbackRealizationIso_comp A p q M).symm)

end AlgebraicGeometry.ProEtale
