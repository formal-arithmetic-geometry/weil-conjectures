/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateCompCoherence
public import WeilConjectures.CategoryTheory.Adjunction.MateOfNatIsoLeft
public import WeilConjectures.CategoryTheory.DerivedCategory.DerivedAdjunctionMapDerived
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.BaseChangeMateIsIso
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusBaseChange

/-!
# The bounded below base change morphism of a mate

For adjunctions `L ⊣ R`, `L' ⊣ R'` with exact left adjoints and exact functors `G`, `G'` with
`e : G ⋙ L' ≅ L ⋙ G'`, the base change morphism `R⁺R ⋙ G⁺ ⟶ G'⁺ ⋙ R⁺R'` of bounded below right
derived functors induced by the mate of `e` is the restriction of the base change morphism of the
unbounded right derived functors
(`CategoryTheory.Adjunction.ι_map_rightDerivedFunctorPlusBaseChange_mateEquiv_app`).
-/

@[expose] public section

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace CategoryTheory

namespace Functor

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [EnoughInjectives C] [Abelian.HasKInjectiveResolutions C]

/-- The identification `R⁺F ⋙ ι ≅ ι ⋙ RF` of the bounded below and unbounded right derived
functors is compatible with the units: on a bounded below complex `K`, the unit of `R⁺F`
followed by the identification is the unit of `RF`. -/
@[reassoc]
lemma rightDerivedFunctorPlusCompatibility_hom_fac (K : HomotopyCategory.Plus C) :
    DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlusUnith.app K) ≫
      F.rightDerivedFunctorPlusCompatibility.hom.app (DerivedCategory.Plus.Qh.obj K) =
    F.rightDerivedFunctorUnit.app ((HomotopyCategory.Plus.ι C).obj K) := by
  have h : F.rightDerivedFunctorPlusιUnit.app K ≫
      F.rightDerivedFunctorPlusCompatibility.hom.app (DerivedCategory.Plus.Qh.obj K) =
      F.ιRightDerivedFunctorUnit.app K := by
    simp [rightDerivedFunctorPlusCompatibility]
  simpa [rightDerivedFunctorPlusιUnit, ιRightDerivedFunctorUnit] using h

end Functor

namespace Adjunction

variable {C₁ C₂ C₃ C₄ : Type*}
  [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]
  [HasDerivedCategory C₃] [HasDerivedCategory C₄]
  [EnoughInjectives C₁] [EnoughInjectives C₃]
  [Abelian.HasKInjectiveResolutions C₁] [Abelian.HasKInjectiveResolutions C₃]
  {L : C₂ ⥤ C₁} {R : C₁ ⥤ C₂} {L' : C₄ ⥤ C₃} {R' : C₃ ⥤ C₄}
  {G : C₂ ⥤ C₄} {G' : C₁ ⥤ C₃}
  [L.Additive] [R.Additive] [L'.Additive] [R'.Additive] [G.Additive] [G'.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

/-- **The bounded below base change morphism is the restriction of the unbounded one.** For
adjunctions `L ⊣ R`, `L' ⊣ R'` with exact left adjoints and exact functors `G`, `G'` with
`e : G ⋙ L' ≅ L ⋙ G'`, the base change morphism `R⁺R ⋙ G⁺ ⟶ G'⁺ ⋙ R⁺R'` induced by the mate
`R ⋙ G ⟶ G' ⋙ R'` of `e` is, through the identifications `R⁺ ⋙ ι ≅ ι ⋙ R`, the derived base
change morphism `RR ⋙ D(G) ⟶ D(G') ⋙ RR'`. -/
lemma ι_map_rightDerivedFunctorPlusBaseChange_mateEquiv_app (adj : L ⊣ R) (adj' : L' ⊣ R')
    (e : G ⋙ L' ≅ L ⋙ G') (N : DerivedCategory.Plus C₁) :
    DerivedCategory.Plus.ι.map ((Functor.rightDerivedFunctorPlusBaseChange
        (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom))).app N) =
      G.mapDerivedCategory.map (R.rightDerivedFunctorPlusCompatibility.hom.app N) ≫
        (adj.derivedBaseChange adj' e).app (DerivedCategory.Plus.ι.obj N) ≫
        R'.rightDerivedFunctorPlusCompatibility.inv.app (G'.mapDerivedCategoryPlus.obj N) := by
  let γ₁ : R.rightDerivedFunctorPlus ⋙ G.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι ⟶
      G'.mapDerivedCategoryPlus ⋙ R'.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι :=
    Functor.whiskerRight (Functor.rightDerivedFunctorPlusBaseChange
      (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom))) DerivedCategory.Plus.ι
  let γ₂ : R.rightDerivedFunctorPlus ⋙ G.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι ⟶
      G'.mapDerivedCategoryPlus ⋙ R'.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι :=
    Functor.whiskerRight R.rightDerivedFunctorPlusCompatibility.hom G.mapDerivedCategory ≫
      Functor.whiskerLeft DerivedCategory.Plus.ι (adj.derivedBaseChange adj' e) ≫
      Functor.whiskerLeft G'.mapDerivedCategoryPlus R'.rightDerivedFunctorPlusCompatibility.inv
  have h : γ₁ = γ₂ := by
    refine Functor.rightDerived_ext _ (Functor.whiskerRight R.rightDerivedFunctorPlusUnith
      (G.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι) ≫ (Functor.associator _ _ _).hom)
      (HomotopyCategory.Plus.quasiIso C₁) _ _ _ ?_
    ext K
    have hfac := congr_app (Functor.rightDerivedFunctorPlusBaseChange_fac
      (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom))) K
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Category.comp_id, Functor.whiskerLeft_app] at hfac
    have hR := R.rightDerivedFunctorPlusCompatibility_hom_fac K
    have hbc := adj.derivedBaseChange_app_fac adj' e ((HomotopyCategory.Plus.ι C₁).obj K)
    dsimp only [γ₁, γ₂]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.comp_id, Functor.comp_map]
    rw [← Functor.map_comp, hfac]
    erw [← Functor.map_comp_assoc G.mapDerivedCategory, hR, reassoc_of% hbc]
    generalize mateEquiv adj adj' (TwoSquare.mk G L L' G' e.hom) = τ
    simp only [Functor.rightDerivedFunctorPlusBaseChangeAux, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Category.id_comp, Category.comp_id,
      Functor.mapHomotopyCategoryPlusCompIso_refl_hom_app,
      Functor.mapHomotopyCategoryPlusCompIso_refl_inv_app, Functor.map_id, Functor.map_comp]
    rw [Functor.ι_map_mapDerivedCategoryPlusFactorsh_hom_app]
    have hG' : DerivedCategory.Plus.ι.map (G'.mapDerivedCategoryPlusFactorsh.inv.app K) =
        G'.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.Plus.ι C₁).obj K) :=
      congrArg Iso.inv (Iso.ext (G'.ι_map_mapDerivedCategoryPlusFactorsh_hom_app K) :
        DerivedCategory.Plus.ι.mapIso (G'.mapDerivedCategoryPlusFactorsh.app K) =
          G'.mapDerivedCategoryFactorsh.app ((HomotopyCategory.Plus.ι C₁).obj K))
    have hn : R'.rightDerivedFunctor.map
        (G'.mapDerivedCategoryFactorsh.inv.app ((HomotopyCategory.Plus.ι C₁).obj K)) ≫
          R'.rightDerivedFunctorPlusCompatibility.inv.app
            (G'.mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Qh.obj K)) =
        R'.rightDerivedFunctorPlusCompatibility.inv.app
            (DerivedCategory.Plus.Qh.obj (G'.mapHomotopyCategoryPlus.obj K)) ≫
          DerivedCategory.Plus.ι.map (R'.rightDerivedFunctorPlus.map
            (G'.mapDerivedCategoryPlusFactorsh.inv.app K)) := by
      have h := R'.rightDerivedFunctorPlusCompatibility.inv.naturality
        (G'.mapDerivedCategoryPlusFactorsh.inv.app K)
      dsimp only [Functor.comp_obj, Functor.comp_map] at h
      rw [hG'] at h
      exact h
    have hu : R'.rightDerivedFunctorUnit.app
        ((HomotopyCategory.Plus.ι C₃).obj (G'.mapHomotopyCategoryPlus.obj K)) ≫
          R'.rightDerivedFunctorPlusCompatibility.inv.app
            (DerivedCategory.Plus.Qh.obj (G'.mapHomotopyCategoryPlus.obj K)) =
        DerivedCategory.Plus.ι.map
          (R'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) := by
      rw [← R'.rightDerivedFunctorPlusCompatibility_hom_fac, Category.assoc,
        Iso.hom_inv_id_app]
      erw [Category.comp_id]
    erw [hn, reassoc_of% hu]
    erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.id_comp]
    rfl
  exact congr_app h N

end Adjunction

end CategoryTheory
