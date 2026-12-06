/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.ExactProductsRoos.SplitEpiTowerUnit
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.BaseChangeMateIsIso
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Exact functors preserving sequential limits commute with derived limits

Let `P : A ⥤ B` be an exact functor between abelian categories which preserves limits of
towers, where towers in `A` form a Grothendieck abelian category and `B` has exact countable
products. Then the derived base change morphism `Rlim ⋙ D(P) ⟶ D(P) ⋙ Rlim`, the mate of the
commutation of `P` with constant towers, is an isomorphism
(`CategoryTheory.ExactProductsRoos.isIso_derivedBaseChange_constLimAdj_app`).

On a K-injective complex of towers with injective terms the derived base change morphism is
the image of the canonical comparison `P(lim I) ≅ lim P(I)` followed by the unit of `Rlim` at
`P(I)`. The transitions of `P(I)` are split epimorphisms, so that unit is an isomorphism.

## References

* Stacks Project, Tags 0940 and 0941
-/

@[expose] public section

set_option autoImplicit false

universe w w' t

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.ExactProductsRoos

variable {A B : Type*} [Category* A] [Category* B]
  (P : A ⥤ B)
  (σ : P ⋙ Functor.const ℕᵒᵖ ≅ Functor.const ℕᵒᵖ ⋙ (Functor.whiskeringRight ℕᵒᵖ A B).obj P)

/-- If the commutation of `P` with constant towers has identity components, then the
underived base change map `P(lim T) ⟶ lim P(T)` has the images of the limit projections as
components. -/
theorem mateEquiv_constLimAdj_app_π [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape ℕᵒᵖ B]
    (hσ : ∀ (M : A) (j : ℕᵒᵖ), (σ.hom.app M).app j = 𝟙 _) (T : ℕᵒᵖ ⥤ A) (j : ℕᵒᵖ) :
    (mateEquiv (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A))
      (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)) σ.hom).app T ≫
        limit.π (T ⋙ P) j = P.map (limit.π T j) := by
  have h₁ : (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)).unit.app (P.obj (limit T)) ≫
      limit.π ((Functor.const ℕᵒᵖ).obj (P.obj (limit T))) j = 𝟙 _ := limit.lift_π _ j
  have h₂ : ((constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A)).counit.app T).app j =
      limit.π T j := rfl
  simp [mateEquiv_apply, hσ, reassoc_of% h₁, h₂]

/-- If `P` preserves limits of towers and the commutation of `P` with constant towers has
identity components, then the underived base change map `lim ⋙ P ⟶ P ⋙ lim` is invertible. -/
theorem isIso_mateEquiv_constLimAdj [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape ℕᵒᵖ B]
    [PreservesLimitsOfShape ℕᵒᵖ P] (hσ : ∀ (M : A) (j : ℕᵒᵖ), (σ.hom.app M).app j = 𝟙 _) :
    IsIso (mateEquiv (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A))
      (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)) σ.hom) := by
  have (T : ℕᵒᵖ ⥤ A) : IsIso ((mateEquiv
      (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A))
      (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)) σ.hom).app T) := by
    have h : (mateEquiv (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A))
      (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)) σ.hom).app T =
        (preservesLimitIso P T).hom := by
      apply limit.hom_ext
      intro j
      exact (mateEquiv_constLimAdj_app_π P σ hσ T j).trans (preservesLimitIso_hom_π ..).symm
    rw [h]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

variable [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory.{t} B]
  [HasDerivedCategory (ℕᵒᵖ ⥤ A)] [HasDerivedCategory.{t} (ℕᵒᵖ ⥤ B)]
  [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape ℕᵒᵖ B]
  [HasCountableProducts B] [HasExactLimitsOfShape (Discrete ℕ) B]
  [IsGrothendieckAbelian.{w} (ℕᵒᵖ ⥤ A)] [IsGrothendieckAbelian.{w'} (ℕᵒᵖ ⥤ B)]
  [(Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A).Additive] [(Functor.const ℕᵒᵖ : B ⥤ ℕᵒᵖ ⥤ B).Additive]
  [(lim : (ℕᵒᵖ ⥤ A) ⥤ A).Additive] [(lim : (ℕᵒᵖ ⥤ B) ⥤ B).Additive]
  [PreservesFiniteLimits (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)]
  [PreservesFiniteColimits (Functor.const ℕᵒᵖ : A ⥤ ℕᵒᵖ ⥤ A)]
  [PreservesFiniteLimits (Functor.const ℕᵒᵖ : B ⥤ ℕᵒᵖ ⥤ B)]
  [PreservesFiniteColimits (Functor.const ℕᵒᵖ : B ⥤ ℕᵒᵖ ⥤ B)]
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [((Functor.whiskeringRight ℕᵒᵖ A B).obj P).Additive]
  [PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ A B).obj P)]
  [PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ A B).obj P)]

/-- An exact functor preserving limits of towers commutes with total derived limits: the
derived base change morphism `Rlim ⋙ D(P) ⟶ D(P) ⋙ Rlim` is an isomorphism. -/
theorem isIso_derivedBaseChange_constLimAdj_app [PreservesLimitsOfShape ℕᵒᵖ P]
    (hσ : ∀ (M : A) (j : ℕᵒᵖ), (σ.hom.app M).app j = 𝟙 _)
    (N : DerivedCategory (ℕᵒᵖ ⥤ A)) :
    IsIso ((Adjunction.derivedBaseChange
      (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A))
      (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)) σ).app N) := by
  let PT := (Functor.whiskeringRight ℕᵒᵖ A B).obj P
  have := isIso_mateEquiv_constLimAdj P σ hσ
  let K₀ := DerivedCategory.Q.objPreimage N
  let I := (CochainComplex.kInjectiveResolutionFunctor.{w} (ℕᵒᵖ ⥤ A)).obj K₀
  let q := (CochainComplex.toKInjectiveResolution.{w} (ℕᵒᵖ ⥤ A)).app K₀
  have : QuasiIso q := (CochainComplex.monoQuasiIso_toKInjectiveResolution_app _ K₀).2
  let e : N ≅ DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj I) :=
    (DerivedCategory.Q.objObjPreimageIso N).symm ≪≫ asIso (DerivedCategory.Q.map q) ≪≫
      ((DerivedCategory.quotientCompQhIso _).app I).symm
  rw [NatTrans.isIso_app_iff_of_iso _ e]
  have hsplit (p : ℤ) (n : ℕ) : IsSplitEpi
      ((((PT.mapHomologicalComplex (.up ℤ)).obj I).X p).map (homOfLE (Nat.le_succ n)).op) := by
    have := isSplitEpi_map_of_injective (I.X p) n
    exact inferInstanceAs (IsSplitEpi (P.map ((I.X p).map (homOfLE (Nat.le_succ n)).op)))
  have hu := isIso_rightDerivedFunctorUnitQ_lim_of_isSplitEpi
    ((PT.mapHomologicalComplex (.up ℤ)).obj I) hsplit
  have hu' : IsIso ((lim : (ℕᵒᵖ ⥤ B) ⥤ B).rightDerivedFunctorUnit.app
      ((PT.mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient _ _).obj I))) := by
    dsimp only [Functor.rightDerivedFunctorUnitQ] at hu
    have h₁ := IsIso.of_isIso_comp_left
      ((DerivedCategory.quotientCompQhIso B).inv.app
        (((lim : (ℕᵒᵖ ⥤ B) ⥤ B).mapHomologicalComplex (.up ℤ)).obj
          ((PT.mapHomologicalComplex (.up ℤ)).obj I)))
      ((lim : (ℕᵒᵖ ⥤ B) ⥤ B).rightDerivedFunctorUnit.app
        ((HomotopyCategory.quotient _ _).obj ((PT.mapHomologicalComplex (.up ℤ)).obj I)) ≫
        (lim : (ℕᵒᵖ ⥤ B) ⥤ B).rightDerivedFunctor.map
          ((DerivedCategory.quotientCompQhIso (ℕᵒᵖ ⥤ B)).hom.app
            ((PT.mapHomologicalComplex (.up ℤ)).obj I)))
    have h₂ := IsIso.of_isIso_comp_right ((lim : (ℕᵒᵖ ⥤ B) ⥤ B).rightDerivedFunctorUnit.app
        ((HomotopyCategory.quotient _ _).obj ((PT.mapHomologicalComplex (.up ℤ)).obj I)))
      ((lim : (ℕᵒᵖ ⥤ B) ⥤ B).rightDerivedFunctor.map
      ((DerivedCategory.quotientCompQhIso (ℕᵒᵖ ⥤ B)).hom.app
        ((PT.mapHomologicalComplex (.up ℤ)).obj I)))
    exact h₂
  let β := mateEquiv (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A))
    (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)) (TwoSquare.mk _ _ _ _ σ.hom)
  let eh : ((lim : (ℕᵒᵖ ⥤ A) ⥤ A) ⋙ P).mapHomotopyCategory (.up ℤ) ≅
      (PT ⋙ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)).mapHomotopyCategory (.up ℤ) :=
    { hom := NatTrans.mapHomotopyCategory β _
      inv := NatTrans.mapHomotopyCategory (inv β) _
      hom_inv_id := by
        rw [← NatTrans.mapHomotopyCategory_comp, IsIso.hom_inv_id,
          NatTrans.mapHomotopyCategory_id]
      inv_hom_id := by
        rw [← NatTrans.mapHomotopyCategory_comp, IsIso.inv_hom_id,
          NatTrans.mapHomotopyCategory_id] }
  have : IsIso (NatTrans.mapHomotopyCategory β (.up ℤ)) := eh.isIso_hom
  have hfac := Adjunction.derivedBaseChange_app_fac
    (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A))
    (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)) σ
    ((HomotopyCategory.quotient _ _).obj I)
  have : IsIso (P.mapDerivedCategory.map ((lim : (ℕᵒᵖ ⥤ A) ⥤ A).rightDerivedFunctorUnit.app
      ((HomotopyCategory.quotient _ _).obj I)) ≫
        (Adjunction.derivedBaseChange
          (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ A) ⥤ A))
          (constLimAdj : Functor.const ℕᵒᵖ ⊣ (lim : (ℕᵒᵖ ⥤ B) ⥤ B)) σ).app
            (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj I))) := by
    rw [hfac]
    infer_instance
  exact IsIso.of_isIso_comp_left (P.mapDerivedCategory.map
    ((lim : (ℕᵒᵖ ⥤ A) ⥤ A).rightDerivedFunctorUnit.app ((HomotopyCategory.quotient _ _).obj I))) _

end CategoryTheory.ExactProductsRoos
