/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalRootTowerExtAlgebra
public import WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalTowerLimitInterface

/-! # Root comparisons of finitely normalized tower classes

Let `F : A ⥤ B` be exact and let `c : Ext S H 2`, `c' : Ext S' H' 2` be classes of towers whose
levels are normalized finite classes `κ n`, `κ' n` (`diagonalFiniteCycleNormalization`). If a
derived equation relates `c` and `c'` through termwise maps `σ`, `ρ`, then on every level `n`
where the finite classes are natural under `F` for an invertible comparison `e` (which `σ(n)`
is in all normalized identifications) and a comparison `μ` of the targets, and where `κ' n`
detects endomorphisms, `ρ(n)` is `μ` in some normalized identifications of the targets
(`rootTower_level_of_finiteCycleNormalization`).

## Implementation details

The statement is generic in the categories, so that the kernel checks the concrete instances
of the diagonal theory only as arguments.
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory CategoryTheory.Abelian Limits Opposite

namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  [HasExt.{w} (ℕᵒᵖ ⥤ A)] [HasExt.{w} (ℕᵒᵖ ⥤ B)] [HasExt.{w} A] [HasExt.{w} B]
  [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ A)] [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B)]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ A B).obj F)]
  [PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ A B).obj F)]

/-- Let the derived classes `θ = c`, `θ' = c'` of towers be related by termwise maps `σ`, `ρ`
after `F`, with finitely normalized levels. If on level `n` the finite classes are natural for
an invertible `e` and a comparison `μ`, `σ(n)` is `e` in all normalized identifications, and
the finite class on `B` detects endomorphisms, then `ρ(n)` is `μ` in some normalized
identifications of the targets; this is expressed through any predicate `R` holding for all
such conjugates of `μ`. -/
theorem rootTower_level_of_finiteCycleNormalization {S H : ℕᵒᵖ ⥤ A} {S' H' : ℕᵒᵖ ⥤ B}
    (c : Ext S H 2) (c' : Ext S' H' 2)
    (θ : (DerivedCategory.singleFunctor _ 0).obj S ⟶
      ((DerivedCategory.singleFunctor _ 0).obj H)⟦(2 : ℤ)⟧) (hθ : c.hom = θ)
    (θ' : (DerivedCategory.singleFunctor _ 0).obj S' ⟶
      ((DerivedCategory.singleFunctor _ 0).obj H')⟦(2 : ℤ)⟧) (hθ' : c'.hom = θ')
    (σ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj S ⟶ S')
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj H ⟶ H')
    (hclass : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.map θ ≫
        (((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.commShiftIso
          (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj H) ≫
        ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor
          0).hom.app H ≫ (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧' =
      ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor 0).hom.app S ≫
        (DerivedCategory.singleFunctor _ 0).map σ) ≫ θ')
    (P Q : ℕ → A) (P' Q' : ℕ → B)
    (sourceNorm : ∀ n : ℕ, (S.obj (op n) ≅ P n) → Prop)
    (targetNorm : ∀ n : ℕ, (H.obj (op n) ≅ Q n) → Prop)
    (sourceNorm' : ∀ n : ℕ, (S'.obj (op n) ≅ P' n) → Prop)
    (targetNorm' : ∀ n : ℕ, (H'.obj (op n) ≅ Q' n) → Prop)
    (κ : ∀ n : ℕ, Ext (P n) (Q n) 2) (κ' : ∀ n : ℕ, Ext (P' n) (Q' n) 2)
    (hc : diagonalFiniteCycleNormalization S H c P Q sourceNorm targetNorm κ)
    (hc' : diagonalFiniteCycleNormalization S' H' c' P' Q' sourceNorm' targetNorm' κ')
    (n : ℕ) (e : F.obj (P n) ⟶ P' n) [he : IsIso e] (μ : F.obj (Q n) ≅ Q' n)
    (hσ : ∀ (s : S.obj (op n) ≅ P n) (s' : S'.obj (op n) ≅ P' n), sourceNorm n s →
      sourceNorm' n s' → F.map s.inv ≫ σ.app (op n) ≫ s'.hom = e)
    (hκ : (Ext.mk₀ e).comp (κ' n) (zero_add 2) =
      ((κ n).mapExactFunctor F).comp (Ext.mk₀ μ.hom) (add_zero 2))
    (hdet : Function.Injective (fun f : Q' n ⟶ Q' n ↦ (κ' n).comp (Ext.mk₀ f) (add_zero 2)))
    (R : (F.obj (H.obj (op n)) ⟶ H'.obj (op n)) → Prop)
    (hR : ∀ (t : H.obj (op n) ≅ Q n) (t' : H'.obj (op n) ≅ Q' n), targetNorm n t →
      targetNorm' n t' → R (F.map t.hom ≫ μ.hom ≫ t'.inv)) :
    R (ρ.app (op n)) := by
  subst hθ hθ'
  obtain ⟨s, t, hs, ht, hct⟩ := hc n
  obtain ⟨s', t', hs', ht', hct'⟩ := hc' n
  rw [Ext.eq_of_comp_mk₀_of_natural F _ _ _ _ s t s' t' hct hct' (σ.app (op n)) (ρ.app (op n))
    (Ext.mapExactFunctor_evaluation_comp_mk₀_of_tower F c c' σ ρ hclass n) e μ
    (hσ s s' hs hs') hκ hdet]
  exact hR t t' ht ht'

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
