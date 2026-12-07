/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import WeilConjectures.CategoryTheory.Abelian.RightDerived.Acyclic

/-!
# Dimension shifting for `Ext` with acyclic objects

Two variants of the dimension shifting arguments of
`WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective`, where injectivity
of the image of an injective object is replaced by acyclicity.

* `CategoryTheory.Functor.mapExtPrecomp_bijective_of_subsingleton`: for an exact functor
  `G : C ⥤ D` and `u : A' ⟶ G A` inducing bijections `(A ⟶ B) ≃ (A' ⟶ G B)`, the map
  `Ext A B n ⟶ Ext A' (G B) n` is bijective as soon as `Ext A' (G I) (n + 1) = 0` for injective
  `I`.
* `CategoryTheory.Adjunction.mapExtCounit_bijective_of_rightAcyclic`: for an adjunction
  `L ⊣ R` with exact left adjoint, the edge map `Ext A (R G) n ⟶ Ext (L A) G n` is bijective if
  `G` is `R`-acyclic.

## References

* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
-/

@[expose] public section

universe w w' v v' u u'

namespace CategoryTheory

open Limits Abelian

namespace Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {A : C} {A' : D} (u : A' ⟶ G.obj A)

/-- **Dimension shifting with acyclic images.** Let `G` be an exact functor and let
`u : A' ⟶ G A` be such that `φ ↦ u ≫ G φ` is a bijection `(A ⟶ B) ≃ (A' ⟶ G B)` for every `B`.
If `Ext A' (G I) (n + 1) = 0` for every injective `I`, then pushing forward along `G` and
precomposing with `u` is a bijection `Ext A B n ≃ Ext A' (G B) n` in every degree. -/
theorem mapExtPrecomp_bijective_of_subsingleton [EnoughInjectives C]
    (hG : ∀ (I : C), Injective I → ∀ n : ℕ, Subsingleton (Ext A' (G.obj I) (n + 1)))
    (hu : ∀ B : C, Function.Bijective (fun φ : A ⟶ B ↦ u ≫ G.map φ)) (B : C) (n : ℕ) :
    Function.Bijective (G.mapExtPrecomp u B n) := by
  induction n generalizing B with
  | zero =>
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [mapExtPrecomp_mk₀, mapExtPrecomp_mk₀] at hxy
      rw [(hu B).1 ((Ext.mk₀_bijective _ _).1 hxy)]
    · obtain ⟨z, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
      obtain ⟨φ, rfl⟩ := (hu B).2 z
      exact ⟨Ext.mk₀ φ, mapExtPrecomp_mk₀ G u B φ⟩
  | succ n hn =>
    let I : InjectivePresentation B := Classical.arbitrary _
    have := I.injective
    let T := ShortComplex.mk I.f (cokernel.π I.f) (cokernel.condition I.f)
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hS : (T.map G).ShortExact := hT.map_of_exact G
    have := hG I.J I.injective n
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ T.g).postcomp A (add_zero n)) (hT.extClass.postcomp A rfl)
      ((Ext.mk₀ (G.map T.g)).postcomp A' (add_zero n)) (hS.extClass.postcomp A' rfl)
      (G.mapExtPrecomp u I.J n) (G.mapExtPrecomp u T.X₃ n) (G.mapExtPrecomp u B (n + 1))
      (AddMonoidHom.ext fun x ↦ (G.mapExtPrecomp_comp_mk₀ u T.g x).symm)
      (AddMonoidHom.ext fun y ↦ (G.mapExtPrecomp_comp_extClass u hT y).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A hT n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A' hS n (n + 1) rfl))
      (hn I.J).2 (hn T.X₃)
      (fun x ↦ Ext.covariant_sequence_exact₁ _ hT x
        (Ext.eq_zero_of_injective (I := I.J) _) rfl)
      (fun y ↦ Ext.covariant_sequence_exact₁ _ hS y
        (@Subsingleton.elim _ (hG I.J I.injective n) _ _) rfl)

end Functor

namespace Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D] [HasInjectiveResolutions D] [EnoughInjectives D]
  {L : C ⥤ D} [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {R : D ⥤ C} [R.Additive] (adj : L ⊣ R)

attribute [local instance] Ext.subsingleton_of_injective

/-- **The `Ext`-adjunction on acyclic objects.** For an adjunction `L ⊣ R` between abelian
categories with exact left adjoint `L`, the edge map `Ext A (R G) n ⟶ Ext (L A) G n` is bijective
in every degree if `G` is `R`-acyclic: `R` preserves injective objects, and it sends the short
exact sequence of an injective presentation of an `R`-acyclic object to a short exact sequence
whose cokernel term is again `R`-acyclic. -/
theorem mapExtCounit_bijective_of_rightAcyclic (A : C) (n : ℕ) :
    ∀ (G : D), R.rightAcyclic G → Function.Bijective (adj.mapExtCounit A G n) := by
  have := adj.isRightAdjoint
  have : PreservesFiniteLimits R :=
    (adj.rightAdjoint_preservesLimits.{0, 0}).preservesFiniteLimits
  have : L.PreservesMonomorphisms := inferInstance
  have hR := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  induction n with
  | zero =>
    intro G _
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [mapExtCounit_mk₀, mapExtCounit_mk₀] at hxy
      rw [(adj.homEquiv _ _).symm.injective ((Ext.mk₀_bijective _ _).1 hxy)]
    · obtain ⟨z, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
      exact ⟨Ext.mk₀ (adj.homEquiv _ _ z), by rw [mapExtCounit_mk₀, Equiv.symm_apply_apply]⟩
  | succ n hn =>
    intro G hG
    let I : InjectivePresentation G := Classical.arbitrary _
    have := I.injective
    let T := ShortComplex.mk I.f (cokernel.π I.f) (cokernel.condition I.f)
    have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hS : (T.map R).ShortExact := hT.map_of_rightAcyclic hG
    have hI : R.rightAcyclic I.J := Functor.rightAcyclic_of_injective I.J
    have h₃ : R.rightAcyclic T.X₃ := hT.rightAcyclic_X₃ hG hI
    let φ : (T.map R).map L ⟶ T :=
      { τ₁ := adj.counit.app G
        τ₂ := adj.counit.app I.J
        τ₃ := adj.counit.app T.X₃
        comm₁₂ := (adj.counit.naturality I.f).symm
        comm₂₃ := (adj.counit.naturality T.g).symm }
    have : Injective (R.obj I.J) := Functor.injective_obj R I.J
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ (R.map T.g)).postcomp A (add_zero n)) (hS.extClass.postcomp A rfl)
      ((Ext.mk₀ T.g).postcomp (L.obj A) (add_zero n)) (hT.extClass.postcomp (L.obj A) rfl)
      (adj.mapExtCounit A I.J n) (adj.mapExtCounit A T.X₃ n) (adj.mapExtCounit A G (n + 1))
      (AddMonoidHom.ext fun x ↦ (adj.mapExtCounit_comp_mk₀ A T.g x).symm)
      (AddMonoidHom.ext fun y ↦ (mapExactFunctor_comp_extClass_comp_mk₀ hS hT φ y).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' A hS n (n + 1) rfl))
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' (L.obj A) hT n (n + 1) rfl))
      (hn I.J hI).2 (hn T.X₃ h₃)
      (fun x ↦ Ext.covariant_sequence_exact₁ _ hS x
        (Ext.eq_zero_of_injective (I := R.obj I.J) _) rfl)
      (fun y ↦ Ext.covariant_sequence_exact₁ _ hT y
        (Ext.eq_zero_of_injective (I := I.J) _) rfl)

end Adjunction

end CategoryTheory
