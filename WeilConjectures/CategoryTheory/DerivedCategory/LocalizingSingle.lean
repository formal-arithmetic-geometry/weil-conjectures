/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Triangulated.LocalizingClosure
public import WeilConjectures.CategoryTheory.SmoothPurity.ComplexColimitHomotopyColimit

/-!
# Localizing properties of the derived category and objects in degree `0`

Let `A` be an abelian category and `P` a localizing property of `D(A)`.

* `DerivedCategory.prop_singleFunctor_of_isColimit`: if `A` has countable coproducts and exact
  sequential colimits, and `P` contains every term of a sequence `G₀ ⟶ G₁ ⟶ ⋯` in `A` placed in
  degree `0`, then `P` contains its colimit placed in degree `0`. In the derived category the
  sequential colimit is a homotopy colimit, the cone of `1 - shift` on `∐ₙ Gₙ`.
* `DerivedCategory.prop_singleFunctor_biproduct`: if `P` contains `X` placed in degree `0`, it
  contains the finite direct sums `Xⁿ` placed in degree `0`.
-/

@[expose] public section

universe u' v w

open CategoryTheory Limits

namespace DerivedCategory

/-- Let `A` be an abelian category with countable coproducts and exact sequential colimits. If a
localizing property `P` of `D(A)` contains every term of a sequence `G₀ ⟶ G₁ ⟶ ⋯` in `A`, placed in
degree `0`, then it contains its colimit, placed in degree `0` (Stacks Project, Tag 0949). -/
theorem prop_singleFunctor_of_isColimit {A : Type u'} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] [HasCountableCoproducts A]
    [HasFilteredColimitsOfSize.{0, 0} A] [AB5OfSize.{0, 0} A]
    (P : ObjectProperty (DerivedCategory A)) [P.IsLocalizing]
    {G : ℕ ⥤ A} {c : Cocone G} (hc : IsColimit c)
    (hG : ∀ n, P ((singleFunctor A 0).obj (G.obj n))) :
    P ((singleFunctor A 0).obj c.pt) := by
  let S := G ⋙ CochainComplex.singleFunctor A 0
  let b : Cofan (fun n : ℕ ↦ S.obj n) :=
    HomologicalComplex.coconeOfHasColimitEval (Discrete.functor (fun n : ℕ ↦ S.obj n))
  have hb : IsColimit b := HomologicalComplex.isColimitCoconeOfHasColimitEval _
  let s : b.pt ⟶ b.pt := hb.desc (Cofan.mk b.pt
    (fun n : ℕ ↦ S.map (homOfLE (Nat.le_succ n)) ≫ b.inj (n + 1)))
  let L := (CochainComplex.singleFunctor A 0).mapCocone c
  obtain ⟨-, -, -, -, ⟨hQB⟩, e, -, -, hT, -⟩ :=
    complex_colimit_homotopyColimit S b hb L
      (isColimitOfPreserves (CochainComplex.singleFunctor A 0) hc) (𝟙 b.pt - s)
      (fun n ↦ by
        rw [Preadditive.comp_sub, Category.comp_id]
        exact congrArg (b.inj n - ·) (hb.fac _ ⟨n⟩))
      (hb.desc (Cofan.mk L.pt L.ι.app)) (fun n ↦ hb.fac _ ⟨n⟩)
  have hB : P (Q.obj b.pt) := P.prop_of_isColimit
    (hQB.whiskerEquivalence (Discrete.equivalence Equiv.ulift.{w, 0})) (fun j ↦ hG j.as.down)
  exact P.ext_of_isTriangulatedClosed₃ _ hT hB hB

/-- A localizing property of `D(A)` containing an object `X` of `A` placed in degree `0` contains
the finite direct sums `Xⁿ`, placed in degree `0`. -/
lemma prop_singleFunctor_biproduct {A : Type*} [Category A] [Abelian A] [HasFiniteBiproducts A]
    [HasDerivedCategory.{w} A] (P : ObjectProperty (DerivedCategory A)) [P.IsLocalizing]
    {X : A} (hX : P ((singleFunctor A 0).obj X)) (n : ℕ) :
    P ((singleFunctor A 0).obj (⨁ fun _ : Fin n ↦ X)) :=
  P.prop_of_iso ((singleFunctor A 0).mapBiproduct _).symm
    (P.prop_of_isColimit ((biproduct.isColimit fun _ : Fin n ↦
      (singleFunctor A 0).obj X).whiskerEquivalence (Discrete.equivalence Equiv.ulift.{w, 0}))
        fun _ ↦ hX)

end DerivedCategory
