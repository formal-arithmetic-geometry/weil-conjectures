/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.ExactProductsRoos.ExactProductsRoosComparisonSupplement
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExactPullback
public import WeilConjectures.Algebra.Homology.DerivedCategory.TowerLimit
import all WeilConjectures.AlgebraicGeometry.ProEtaleMilnorEpimorphic
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# Derived limits of complexes of towers with split epimorphic transitions

In an abelian category with exact countable products, the total right derived functor of the
inverse limit is computed without resolution on a complex of towers all of whose transition
maps are split epimorphisms: the unit `Q(lim I) ⟶ Rlim(Q I)` is an isomorphism
(`CategoryTheory.ExactProductsRoos.isIso_rightDerivedFunctorUnitQ_lim_of_isSplitEpi`).
Indeed, `0 ⟶ lim I ⟶ ∏ Iₙ ⟶ ∏ Iₙ ⟶ 0` is then degreewise split exact, so the ordinary limit
computes the Roos fibre.

## References

* Stacks Project, Tags 0940 and 0941
-/

@[expose] public section

set_option autoImplicit false

universe u v w g

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

/-- If the transitions `q n` of a tower of objects are split epimorphisms, then so is the
endomorphism `1 - T` of their product, given by its components `pₙ - pₙ₊₁ ≫ q n`. -/
theorem isSplitEpi_one_sub_of_isSplitEpi {C : Type*} [Category* C]
    [Preadditive C] (K : ℕ → C) (P : Fan K) (hP : IsLimit P) (q : ∀ n, K (n + 1) ⟶ K n)
    [∀ n, IsSplitEpi (q n)] (t : P.pt ⟶ P.pt)
    (ht : ∀ n, t ≫ P.proj n = P.proj n - P.proj (n + 1) ≫ q n) : IsSplitEpi t := by
  let a : ∀ n : ℕ, P.pt ⟶ K n := fun n ↦ Nat.rec 0
    (fun n a ↦ (a - P.proj n) ≫ section_ (q n)) n
  have ha (n : ℕ) : a (n + 1) ≫ q n = a n - P.proj n := by
    change ((a n - P.proj n) ≫ section_ (q n)) ≫ q n = _
    rw [Category.assoc, IsSplitEpi.id, Category.comp_id]
  let r := Fan.IsLimit.lift hP a
  have hr (n : ℕ) : r ≫ P.proj n = a n := Fan.IsLimit.fac hP a n
  refine IsSplitEpi.mk' ⟨r, ?_⟩
  apply Fan.IsLimit.hom_ext hP
  intro n
  rw [Category.assoc, ht, Preadditive.comp_sub, ← Category.assoc, hr, hr, ha]
  simp

/-- The transitions of an injective tower in an abelian category are split epimorphisms. -/
theorem isSplitEpi_map_of_injective {A : Type*} [Category* A] [Abelian A]
    (T : ℕᵒᵖ ⥤ A) [Injective T] (n : ℕ) :
    IsSplitEpi (T.map (homOfLE (Nat.le_succ n)).op) := by
  classical
  let k := (homOfLE (Nat.le_succ n)).op
  let M := T.obj (op n)
  let L := (evaluationLeftAdjoint A (op n)).obj M
  let L' := (evaluationLeftAdjoint A (op (n + 1))).obj M
  let i : L ⟶ L' :=
    { app := fun m ↦ Sigma.desc fun g ↦ Sigma.ι (fun _ ↦ M) (k ≫ g)
      naturality := by
        intro x y f
        apply Sigma.hom_ext
        intro g
        simp [L, L', evaluationLeftAdjoint, Category.assoc] }
  have (m : ℕᵒᵖ) : Mono (i.app m) := by
    let r : L'.obj m ⟶ L.obj m := Sigma.desc fun _ ↦
      if h : Nonempty (op n ⟶ m) then Sigma.ι (fun _ ↦ M) h.some else 0
    have hr : i.app m ≫ r = 𝟙 _ := by
      apply Sigma.hom_ext
      intro g
      simp only [i, r, colimit.ι_desc_assoc, Cofan.mk_ι_app,
        dite_eq_left (show Nonempty (op n ⟶ m) from ⟨g⟩), colimit.ι_desc]
      exact (congrArg (Sigma.ι (fun _ : op n ⟶ m ↦ M))
        (Subsingleton.elim _ g)).trans (Category.comp_id _).symm
    exact (IsSplitMono.mk' ⟨r, hr⟩).mono
  have : Mono i := NatTrans.mono_of_mono_app i
  let a : L ⟶ T :=
    { app := fun m ↦ Sigma.desc fun g ↦ T.map g
      naturality := by
        intro x y f
        apply Sigma.hom_ext
        intro g
        simp [L, evaluationLeftAdjoint, Functor.map_comp] }
  let b := Injective.factorThru a i
  have hb : i ≫ b = a := Injective.comp_factorThru a i
  refine IsSplitEpi.mk' ⟨Sigma.ι (fun _ ↦ M) (𝟙 (op (n + 1))) ≫
    b.app (op (n + 1)), ?_⟩
  rw [Category.assoc, ← b.naturality k, ← Category.assoc]
  have hn := congrArg (fun f : L ⟶ T ↦
    Sigma.ι (fun _ ↦ M) (𝟙 (op n)) ≫ f.app (op n)) hb
  simpa [L', evaluationLeftAdjoint, i, a] using hn

namespace ExactProductsRoos

variable {B : Type u} [Category.{v} B] [Abelian B] [HasCountableProducts B]
  [HasLimitsOfShape ℕᵒᵖ B]

/-- For a complex of towers whose transitions are split epimorphisms in every degree,
`0 ⟶ lim I ⟶ ∏ Iₙ ⟶ ∏ Iₙ ⟶ 0` is a short exact sequence of complexes. -/
theorem inclusion_difference_shortExact (I : CochainComplex (ℕᵒᵖ ⥤ B) ℤ)
    (hI : ∀ (p : ℤ) (n : ℕ), IsSplitEpi ((I.X p).map (homOfLE (Nat.le_succ n)).op)) :
    (ShortComplex.mk (inclusion.app I) (difference.app I)
      (inclusion_difference I)).ShortExact := by
  let L := (lim : (ℕᵒᵖ ⥤ B) ⥤ B).mapHomologicalComplex (ComplexShape.up ℤ)
  let c : Cone I.asFunctor :=
    { pt := L.obj I
      π := { app := fun n ↦ (NatTrans.mapHomologicalComplex
                (lim.π n) (ComplexShape.up ℤ)).app I
             naturality := by
               intro n m f
               ext r
               change 𝟙 _ ≫ limit.π (I.X r) m = limit.π (I.X r) n ≫ (I.X r).map f
               rw [Category.id_comp]
               exact (limit.w _ _).symm } }
  have hc : IsLimit c := by
    apply HomologicalComplex.isLimitOfEval
    intro r
    exact limit.isLimit (I.X r)
  let K := fun n : ℕ ↦ I.asFunctor.obj (op n)
  have hk := Fan.IsLimit.isLimitKernelForkOneSub (productIsProduct K)
    (towerProductShift fun n : ℕ ↦ I.asFunctor.map (homOfLE (Nat.le_succ n)).op)
    (fun n ↦ by simp [towerProductShift]) hc
  have hl : Fan.IsLimit.lift (productIsProduct K) (fun n ↦ c.π.app (op n)) =
      inclusion.app I := Pi.hom_ext _ _ fun n ↦ by
    exact (Fan.IsLimit.fac (productIsProduct K) _ n).trans (Pi.lift_comp_π (fun n : ℕ ↦
      (NatTrans.mapHomologicalComplex (lim.π (op n)) (ComplexShape.up ℤ)).app I) n).symm
  have hk' : IsLimit (KernelFork.ofι (inclusion.app I) (inclusion_difference I)) :=
    IsLimit.ofIsoLimit hk (Fork.ext (Iso.refl _) (by simpa using hl.symm))
  have : Mono (inclusion.app I) := mono_of_isLimit_fork hk'
  have : Epi (difference.app I) := by
    apply HomologicalComplex.epi_of_epi_f
    intro r
    let ev := HomologicalComplex.eval B (ComplexShape.up ℤ) r
    let P : Fan K := limit.cone (Discrete.functor K)
    have hPr : IsLimit (Fan.mk (P.pt.X r) (fun n ↦ (P.proj n).f r)) :=
      (Fan.isLimitMapConeEquiv ev K P) (isLimitOfPreserves ev (limit.isLimit _))
    have (n : ℕ) : IsSplitEpi ((I.X r).map (homOfLE (Nat.le_succ n)).op) := hI r n
    have ht (n : ℕ) : difference.app I ≫ P.proj n = P.proj n - P.proj (n + 1) ≫
        I.asFunctor.map (homOfLE (Nat.le_succ n)).op := by
      change towerTransitionEndomorphism _ ≫ Pi.π K n = Pi.π K n - Pi.π K (n + 1) ≫ _
      simp [towerTransitionEndomorphism, towerProductShift]
    exact (isSplitEpi_one_sub_of_isSplitEpi
      (fun n : ℕ ↦ (I.X r).obj (op n)) _ hPr
      (fun n : ℕ ↦ (I.X r).map (homOfLE (Nat.le_succ n)).op) ((difference.app I).f r)
      (fun n ↦ congrArg (fun f ↦ f.f r) (ht n))).epi
  exact { exact := ShortComplex.exact_of_f_is_kernel _ hk' }

variable [HasDerivedCategory.{w} B]

/-- For a complex of towers whose transitions are split epimorphisms in every degree, the
ordinary limit computes the Roos fibre. -/
theorem comparison_quasiIso_of_isSplitEpi (I : CochainComplex (ℕᵒᵖ ⥤ B) ℤ)
    (hI : ∀ (p : ℤ) (n : ℕ), IsSplitEpi ((I.X p).map (homOfLE (Nat.le_succ n)).op)) :
    QuasiIso (comparison.app I) := by
  let S := ShortComplex.mk (inclusion.app I) (-difference.app I)
    (by rw [Preadditive.comp_neg, inclusion_difference, neg_zero])
  have hs : S.ShortExact := by
    apply ShortComplex.shortExact_of_iso _ (inclusion_difference_shortExact I hI)
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      { hom := -𝟙 _
        inv := -𝟙 _
        hom_inv_id := by simp
        inv_hom_id := by simp }
      (by
        change 𝟙 _ ≫ inclusion.app I = inclusion.app I ≫ 𝟙 _
        simp) (by
        change 𝟙 _ ≫ (-difference.app I) = difference.app I ≫ (-𝟙 _)
        simp only [Category.id_comp, Preadditive.comp_neg, Category.comp_id])
  exact AlgebraicGeometry.ProEtale.cocone_lift_quasiIso S hs (comparison_condition I)

variable [HasExactLimitsOfShape (Discrete ℕ) B] [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B)]
  [IsGrothendieckAbelian.{g} (ℕᵒᵖ ⥤ B)]

/-- With exact countable products, the unit `Q(lim I) ⟶ Rlim(Q I)` of the total right derived
inverse limit is an isomorphism on every complex of towers whose transitions are split
epimorphisms in every degree. -/
theorem isIso_rightDerivedFunctorUnitQ_lim_of_isSplitEpi [(lim : (ℕᵒᵖ ⥤ B) ⥤ B).Additive]
    (I : CochainComplex (ℕᵒᵖ ⥤ B) ℤ)
    (hI : ∀ (p : ℤ) (n : ℕ), IsSplitEpi ((I.X p).map (homOfLE (Nat.le_succ n)).op)) :
    IsIso ((lim : (ℕᵒᵖ ⥤ B) ⥤ B).rightDerivedFunctorUnitQ I) := by
  let F := (lim : (ℕᵒᵖ ⥤ B) ⥤ B)
  let η : ordinary ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ F.rightDerivedFunctor :=
    { app := fun K ↦ F.rightDerivedFunctorUnitQ K
      naturality := fun _ _ f ↦ F.rightDerivedFunctorUnitQ_naturality f }
  obtain ⟨e, he⟩ := comparisonIso F.rightDerivedFunctor η (fun J hJ ↦ by
    have : J.IsKInjective := hJ
    change IsIso (F.rightDerivedFunctorUnitQ J)
    rw [Functor.rightDerivedFunctorUnitQ_eq]
    infer_instance)
  have h := congrArg (fun α ↦ α.app I) he
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app] at h
  have : QuasiIso (comparison.app I) := comparison_quasiIso_of_isSplitEpi I hI
  have : IsIso (DerivedCategory.Q.map (comparison.app I)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso B _).2 inferInstance
  have hη : IsIso (η.app I) := by
    rw [← h]
    infer_instance
  exact hη

end ExactProductsRoos

end CategoryTheory
