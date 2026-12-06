/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.ExactProductsRoos.SplitEpiTowerUnit
import all WeilConjectures.AlgebraicGeometry.ProEtaleMilnorEpimorphic

/-!
# Derived limits of complexes of towers with epimorphic difference maps

In an abelian category with exact countable products, the total right derived functor of the
inverse limit is computed without resolution on a complex of towers such that, in every
degree, the endomorphism `1 - T` of the product of the tower is an epimorphism: the unit
`Q(lim I) ⟶ Rlim(Q I)` is an isomorphism
(`CategoryTheory.ExactProductsRoos.isIso_rightDerivedFunctorUnitQ_lim_of_epi`).
This applies to towers with epimorphic transitions in a replete topos, such as the
pro-étale topos.

## References

* Stacks Project, Tags 0940, 0941 and 0BKS
-/

@[expose] public section

set_option autoImplicit false

universe u v w g

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

namespace ExactProductsRoos

/-- An endomorphism of a product of a tower with the projection equations of `1 - T` is an
epimorphism as soon as `1 - T` on the chosen product is. -/
theorem epi_of_fan_one_sub {C : Type*} [Category* C] [Preadditive C] (K : ℕ → C)
    [HasProduct K] (P : Fan K) (hP : IsLimit P) (q : ∀ n, K (n + 1) ⟶ K n)
    [Epi (towerTransitionEndomorphism q)] (t : P.pt ⟶ P.pt)
    (ht : ∀ n, t ≫ P.proj n = P.proj n - P.proj (n + 1) ≫ q n) : Epi t := by
  let e := hP.conePointUniqueUpToIso (productIsProduct K)
  have he : t = e.hom ≫ towerTransitionEndomorphism q ≫ e.inv := by
    apply Fan.IsLimit.hom_ext hP
    intro n
    have h₁ : e.inv ≫ P.proj n = Pi.π K n :=
      hP.conePointUniqueUpToIso_inv_comp (productIsProduct K) ⟨n⟩
    have h₂ : e.hom ≫ Pi.π K n = P.proj n :=
      hP.conePointUniqueUpToIso_hom_comp (productIsProduct K) ⟨n⟩
    have h₃ : e.hom ≫ Pi.π K (n + 1) = P.proj (n + 1) :=
      hP.conePointUniqueUpToIso_hom_comp (productIsProduct K) ⟨n + 1⟩
    rw [ht, Category.assoc, Category.assoc, h₁]
    simp only [towerTransitionEndomorphism, towerProductShift, Preadditive.sub_comp,
      Category.id_comp, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, Preadditive.comp_sub, h₂,
      ← Category.assoc, h₃]
  rw [he]
  infer_instance

variable {B : Type u} [Category.{v} B] [Abelian B] [HasCountableProducts B]
  [HasLimitsOfShape ℕᵒᵖ B]

omit [HasLimitsOfShape ℕᵒᵖ B] in
/-- For a complex of towers such that `1 - T` is an epimorphism on the product of the tower in
every degree, the difference map of the Roos complex is an epimorphism. -/
theorem epi_difference_of_epi (I : CochainComplex (ℕᵒᵖ ⥤ B) ℤ)
    (hI : ∀ p : ℤ, Epi (towerTransitionEndomorphism (K := fun n : ℕ ↦ (I.X p).obj (op n))
      (fun n : ℕ ↦ (I.X p).map (homOfLE (Nat.le_succ n)).op))) :
    Epi (difference.app I) := by
  apply HomologicalComplex.epi_of_epi_f
  intro r
  let K := fun n : ℕ ↦ I.asFunctor.obj (op n)
  let ev := HomologicalComplex.eval B (ComplexShape.up ℤ) r
  let P : Fan K := limit.cone (Discrete.functor K)
  have hPr : IsLimit (Fan.mk (P.pt.X r) (fun n ↦ (P.proj n).f r)) :=
    (Fan.isLimitMapConeEquiv ev K P) (isLimitOfPreserves ev (limit.isLimit _))
  have ht (n : ℕ) : difference.app I ≫ P.proj n = P.proj n - P.proj (n + 1) ≫
      I.asFunctor.map (homOfLE (Nat.le_succ n)).op := by
    change towerTransitionEndomorphism _ ≫ Pi.π K n = Pi.π K n - Pi.π K (n + 1) ≫ _
    simp [towerTransitionEndomorphism, towerProductShift]
  have := hI r
  exact epi_of_fan_one_sub (fun n : ℕ ↦ (I.X r).obj (op n)) _ hPr
    (fun n : ℕ ↦ (I.X r).map (homOfLE (Nat.le_succ n)).op) ((difference.app I).f r)
    (fun n ↦ congrArg (fun f ↦ f.f r) (ht n))

/-- For a complex of towers whose Roos difference map is an epimorphism,
`0 ⟶ lim I ⟶ ∏ Iₙ ⟶ ∏ Iₙ ⟶ 0` is a short exact sequence of complexes. -/
theorem inclusion_difference_shortExact_of_epi (I : CochainComplex (ℕᵒᵖ ⥤ B) ℤ)
    [Epi (difference.app I)] :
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
    IsLimit.ofIsoLimit hk (Fork.ext (Iso.refl _) ((Category.id_comp _).trans hl.symm))
  have : Mono (inclusion.app I) := mono_of_isLimit_fork hk'
  exact { exact := ShortComplex.exact_of_f_is_kernel _ hk' }

variable [HasDerivedCategory.{w} B]

/-- For a complex of towers whose Roos difference map is an epimorphism, the ordinary limit
computes the Roos fibre. -/
theorem comparison_quasiIso_of_epi (I : CochainComplex (ℕᵒᵖ ⥤ B) ℤ)
    [Epi (difference.app I)] : QuasiIso (comparison.app I) := by
  let S := ShortComplex.mk (inclusion.app I) (-difference.app I)
    (by rw [Preadditive.comp_neg, inclusion_difference, neg_zero])
  have hs : S.ShortExact := by
    apply ShortComplex.shortExact_of_iso _ (inclusion_difference_shortExact_of_epi I)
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
inverse limit is an isomorphism on every complex of towers such that `1 - T` is an
epimorphism on the product of the tower in every degree. -/
theorem isIso_rightDerivedFunctorUnitQ_lim_of_epi [(lim : (ℕᵒᵖ ⥤ B) ⥤ B).Additive]
    (I : CochainComplex (ℕᵒᵖ ⥤ B) ℤ)
    (hI : ∀ p : ℤ, Epi (towerTransitionEndomorphism (K := fun n : ℕ ↦ (I.X p).obj (op n))
      (fun n : ℕ ↦ (I.X p).map (homOfLE (Nat.le_succ n)).op))) :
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
  have := epi_difference_of_epi I hI
  have : QuasiIso (comparison.app I) := comparison_quasiIso_of_epi I
  have : IsIso (DerivedCategory.Q.map (comparison.app I)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso B _).2 inferInstance
  have hη : IsIso (η.app I) := by
    rw [← h]
    infer_instance
  exact hη

end ExactProductsRoos

end CategoryTheory
