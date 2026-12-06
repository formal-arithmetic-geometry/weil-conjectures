/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.Algebra.Homology.RegularQuotientCone.Augmentation.RegularQuotientConeBoundary
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import WeilConjectures.Algebra.Homology.RegularQuotientCone.Augmentation.RegularQuotientConeTraceShortExact
import WeilConjectures.Algebra.Homology.RegularQuotientCone.ScalarConeHomotopy
import WeilConjectures.Algebra.Homology.RegularQuotientCone.RegularQuotientConeAdjoint
import WeilConjectures.Algebra.Homology.RegularQuotientCone.RegularQuotientConeChain
import WeilConjectures.Algebra.Homology.SheafRingCoefficientOrdinaryAdjunction
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! # The normalized cone boundary on a short exact sequence of the regular scalar

If `0 ⟶ A ⟶ X ⟶ X ⟶ 0` is a short exact sequence of complexes whose second map is the regular
scalar and `A⟦1⟧` is restricted from a quotient complex `N`, then the normalized cone boundary at
`X` is computed, up to sign and the quasi-isomorphism `mappingCone ε ⟶ X`, by the adjoint
transpose of the strict boundary `mappingCone ε ⟶ A⟦1⟧ ≅ N` followed by `ε⟦1⟧`.

## References

* Stacks Project, Tag 0145
* Stacks Project, Tag 05SS
* Stacks Project, Tag 08FZ
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u v r wR wS
open CategoryTheory CategoryTheory.Limits
namespace SheafOfModules.RegularQuotientCone

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{r} RingCat.{r})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{r}] [HasSheafify J AddCommGrpCat.{r}]
  [EssentiallySmall.{r} C]
  {R S : Sheaf J CommRingCat.{r}} {φ : R ⟶ S}
  [HasDerivedCategory.{wR} (Modules R)] [HasDerivedCategory.{wS} (Modules S)]
  {t : (unit (derivedChangeRingIndependentCoefficients J R)).sections}
  {d : DerivedChangeOfRingsCochainModel.{u, v, r, wR, wS} φ}

open CochainComplex CochainComplex.mappingCone in
/-- On a short exact sequence `0 ⟶ A ⟶ X ⟶ X ⟶ 0` with the regular scalar as second map and
`A⟦1⟧` restricted from `N`, the normalized cone boundary at `X`, precomposed with the image of the
quasi-isomorphism `mappingCone ε ⟶ X`, is minus the restricted adjoint transpose of the strict
boundary `mappingCone ε ⟶ A⟦1⟧ ≅ N`, followed by `ε⟦1⟧`. -/
theorem Augmentation.V_map_T_map_Q_map_comp_boundary_app_Q_of_shortExact
    (b : Augmentation φ t d)
    (ht : (scalar R t).app (unit (derivedChangeRingIndependentCoefficients J R)) ≫
      ringMap φ = 0)
    {A X : CochainComplex (Modules R) ℤ} (ε : A ⟶ X)
    (hε : ε ≫ (complexScalar R t).app X = 0)
    {N : CochainComplex (Modules S) ℤ}
    (e : A⟦(1 : ℤ)⟧ ≅ ((restriction φ).mapHomologicalComplex (.up ℤ)).obj N) :
    b.V.map (d.T.map (DerivedCategory.Q.map
        (descShortComplex (ShortComplex.mk ε ((complexScalar R t).app X) hε)))) ≫
        b.boundary.app (DerivedCategory.Q.obj X) =
      -(b.V.map ((b.adjunction.homEquiv _ _).symm
          (DerivedCategory.Q.map ((triangle ε).mor₃ ≫ e.hom) ≫
            b.restriction_factor.inv.app N)) ≫
        b.restriction_factor.hom.app N ≫ DerivedCategory.Q.map (e.inv ≫ ε⟦(1 : ℤ)⟧') ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app X) := by
  let P := mappingCone ε
  let tP := (complexScalar R t).app P
  let p := descShortComplex (ShortComplex.mk ε ((complexScalar R t).app X) hε)
  have hA : (complexScalar R t).app (A⟦(1 : ℤ)⟧) = 0 := by
    have h0 : (complexScalar R t).app
        (((restriction φ).mapHomologicalComplex (.up ℤ)).obj N) = 0 := by
      ext n : 1
      exact scalar_restriction_zero t φ ht (N.X n)
    have hn : e.hom ≫ (complexScalar R t).app
          (((restriction φ).mapHomologicalComplex (.up ℤ)).obj N) =
        (complexScalar R t).app (A⟦(1 : ℤ)⟧) ≫ e.hom :=
      (complexScalar R t).naturality e.hom
    rw [h0, comp_zero] at hn
    rw [← cancel_mono e.hom, zero_comp]
    exact hn.symm
  have hf : tP ≫ (triangle ε).mor₃ = 0 := scalar_triangle_mor₃_zero _ ε hA
  let f' := (triangle ε).mor₃ ≫ e.hom
  have hf' : tP ≫ f' = 0 := by simp [f', reassoc_of% hf]
  let m := desc tP 0 (triangle ε).mor₃ (by simp [hf])
  have hh := DerivedCategory.Q_map_eq_of_homotopy _
    (scalarConeHomotopy (τ := complexScalar R t) (ε := ε) (s := scalar R t)
      (hτ := fun _ _ ↦ rfl) (hε := hε) (hA := hA))
  have hdesc : desc tP 0 f' (by simp [hf']) = m ≫ e.hom := by
    apply HomologicalComplex.hom_ext
    intro j
    apply ext_from _ (j + 1) j rfl <;> simp [m, f']
  have hn := b.boundary.naturality (DerivedCategory.Q.map p)
  simp only [Functor.comp_map] at hn
  refine hn.trans ?_
  rw [b.boundary_app_Q]
  erw [augmentation_adjoint φ t d b P N f' hf']
  rw [hdesc, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.commShiftIso_hom_naturality]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← DerivedCategory.Q.map_comp_assoc e.hom, e.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← DerivedCategory.Q.map_comp_assoc m]
  erw [hh]
  simp [Functor.map_neg]
  rfl

open CochainComplex CochainComplex.mappingCone in
/-- On a short exact sequence `0 ⟶ A ⟶ X ⟶ X ⟶ 0` with the regular scalar as second map and
`A⟦1⟧` restricted from `N`, the normalized cone boundary at `X` is minus the composite of the
inverse of the quasi-isomorphism `mappingCone ε ⟶ X`, the restricted adjoint transpose of the
strict boundary `mappingCone ε ⟶ A⟦1⟧ ≅ N`, and `ε⟦1⟧`. -/
theorem Augmentation.boundary_app_Q_of_shortExact (b : Augmentation φ t d)
    (ht : (scalar R t).app (unit (derivedChangeRingIndependentCoefficients J R)) ≫
      ringMap φ = 0)
    {A X : CochainComplex (Modules R) ℤ} (ε : A ⟶ X)
    (hε : ε ≫ (complexScalar R t).app X = 0)
    (hS : (ShortComplex.mk ε ((complexScalar R t).app X) hε).ShortExact)
    {N : CochainComplex (Modules S) ℤ}
    (e : A⟦(1 : ℤ)⟧ ≅ ((restriction φ).mapHomologicalComplex (.up ℤ)).obj N) :
    haveI : QuasiIso (descShortComplex (ShortComplex.mk ε ((complexScalar R t).app X) hε)) :=
      quasiIso_descShortComplex hS
    b.boundary.app (DerivedCategory.Q.obj X) =
      -(b.V.map (d.T.map (inv (DerivedCategory.Q.map
          (descShortComplex (ShortComplex.mk ε ((complexScalar R t).app X) hε))))) ≫
        b.V.map ((b.adjunction.homEquiv _ _).symm
          (DerivedCategory.Q.map ((triangle ε).mor₃ ≫ e.hom) ≫
            b.restriction_factor.inv.app N)) ≫
        b.restriction_factor.hom.app N ≫ DerivedCategory.Q.map (e.inv ≫ ε⟦(1 : ℤ)⟧') ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app X) := by
  rw [← Preadditive.comp_neg]
  erw [← b.V_map_T_map_Q_map_comp_boundary_app_Q_of_shortExact ht ε hε e]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp, IsIso.inv_hom_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

end SheafOfModules.RegularQuotientCone
