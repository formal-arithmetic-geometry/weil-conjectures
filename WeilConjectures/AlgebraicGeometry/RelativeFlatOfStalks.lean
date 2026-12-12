/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.Algebra.Homology.ModuleStalkFunctor
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic
public import Mathlib.RingTheory.Flat.Basic
import WeilConjectures.AlgebraicGeometry.IntrinsicFlatModuleStalkTensorPresentation
import Mathlib.RingTheory.Flat.Localization

/-! # Recovering relative flatness from stalks

## References

* [Stacks, Tag 01U4]
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory
namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent module with relatively flat stalks satisfies the affine-section
relative-flatness criterion. -/
theorem relative_flat_of_stalks {X S : Scheme.{u}} (f : X ⟶ S)
    (G : X.Modules) [G.IsQuasicoherent]
    (h : ∀ x : X, Module.Flat (S.presheaf.stalk (f x))
      ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj
        ((RingedSpace.moduleStalkFunctor X.toRingedSpace x).obj G))) :
    G.IsFlatOver f := by
  classical
  intro V U hUV
  let R := Γ(S, V.val)
  let A := Γ(X, U.val)
  let N := Γ(G, U.val)
  let : Algebra R A := (f.appLE V.val U.val hUV).hom.toAlgebra
  let : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A N := IsScalarTower.of_compHom R A N
  let x (q : Ideal A) [q.IsMaximal] : U.val :=
    U.property.isoSpec.inv ⟨q, inferInstance⟩
  let P (q : Ideal A) [q.IsMaximal] : Type u :=
    (RingedSpace.moduleStalkFunctor X.toRingedSpace (x q).val).obj G
  let astalk (q : Ideal A) [q.IsMaximal] : Algebra A (X.presheaf.stalk (x q).val) :=
    X.presheaf.algebra_section_stalk (x q)
  let amod (q : Ideal A) [q.IsMaximal] : Module A (P q) :=
    Module.compHom _ (algebraMap A (X.presheaf.stalk (x q).val))
  have towerA (q : Ideal A) [q.IsMaximal] :
      IsScalarTower A (X.presheaf.stalk (x q).val) (P q) :=
    IsScalarTower.of_compHom A (X.presheaf.stalk (x q).val) (P q)
  let rmod (q : Ideal A) [q.IsMaximal] : Module R (P q) :=
    Module.compHom _ (algebraMap R A)
  have tower (q : Ideal A) [q.IsMaximal] : IsScalarTower R A (P q) :=
    IsScalarTower.of_compHom R A (P q)
  have prime (q : Ideal A) [q.IsMaximal] : (U.property.primeIdealOf (x q)).asIdeal = q := by
    change (U.property.isoSpec.hom (U.property.isoSpec.inv ⟨q, inferInstance⟩)).asIdeal = q
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  have loc (q : Ideal A) [q.IsMaximal] :
      IsLocalization.AtPrime (X.presheaf.stalk (x q).val) q := by
    have hl := U.property.isLocalization_stalk (x q)
    simpa only [IsLocalization.AtPrime, prime q] using hl
  have hid : ((𝟙 X : X ⟶ X).appLE U.val U.val le_rfl).hom = RingHom.id A := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_base, Scheme.Hom.id_app,
      homOfLE_refl, CategoryTheory.op_id, Category.id_comp]
    exact congrArg CommRingCat.Hom.hom (X.presheaf.map_id (Opposite.op U.val))
  have hmod : Module.compHom N ((𝟙 X : X ⟶ X).appLE U.val U.val le_rfl).hom =
      (inferInstance : Module A N) := by
    rw [hid]
    rfl
  let E (q : Ideal A) [q.IsMaximal] :
      TensorProduct A (X.presheaf.stalk (x q).val) N ≃ₗ[X.presheaf.stalk (x q).val] P q := by
    have he := affine_sections_stalk_tensor_presentation G U (x q).val (x q).property
    rw [hmod] at he
    exact he.some
  let ell (q : Ideal A) [q.IsMaximal] : N →ₗ[A] P q :=
    ((E q).restrictScalars A).toLinearMap ∘ₗ TensorProduct.mk A (X.presheaf.stalk (x q).val) N 1
  have hlocal (q : Ideal A) [q.IsMaximal] : IsLocalizedModule.AtPrime q (ell q) := by
    exact IsLocalizedModule.of_linearEquiv q.primeCompl
      (TensorProduct.mk A (X.presheaf.stalk (x q).val) N 1) ((E q).restrictScalars A)
  apply @Module.flat_of_isLocalized_maximal R A _ _ _ N _ _ _ _ P _ rmod amod
    tower ell hlocal
  intro q hq
  let y := (x q).val
  have hy : f y ∈ V.val := hUV (x q).property
  let B := S.presheaf.stalk (f y)
  let : Algebra R B := S.presheaf.algebra_section_stalk ⟨f y, hy⟩
  let : Module B (P q) := Module.compHom _ (f.stalkMap y).hom
  have hf : Module.Flat B (P q) := h y
  have := V.property.isLocalization_stalk ⟨f y, hy⟩
  have : Module.Flat R B := IsLocalization.flat B
    (V.property.primeIdealOf ⟨f y, hy⟩).asIdeal.primeCompl
  have ht : IsScalarTower R B (P q) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r m
    change (f.stalkMap y).hom ((S.presheaf.germ V.val (f y) hy).hom r) • m =
      (X.presheaf.germ U.val y (x q).property).hom ((f.appLE V.val U.val hUV).hom r) • m
    rw [f.germ_stalkMap_apply]
    congr 1
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hUV) y
      (x q).property (f.app V.val r)).symm
  exact Module.Flat.trans R B (P q)

end AlgebraicGeometry
