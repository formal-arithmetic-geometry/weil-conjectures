/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPureModel

/-!
# Tensor products of morphisms on pure tensor sections

The comparison `SheafOfModules.tensorObjIsoSheafification` of the tensor product of sheaves of
modules with the sheafification of the presheaf tensor product is natural in both factors, and
the tensor product of two morphisms sends a pure tensor section `x ⊗ y` to the pure tensor of
the images of `x` and `y`.

## Main statements

* `SheafOfModules.tensorObjIsoSheafification_hom_naturality`
* `AlgebraicGeometry.ProEtale.SpTowerProjection.ordinaryTensorHom_tensorSection`
-/
@[expose] public noncomputable section

set_option autoImplicit false

universe u v r

open CategoryTheory Opposite MonoidalCategory

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{r} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{r} RingCat.{r})]
  {R : Sheaf J CommRingCat.{r}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{r}] [HasWeakSheafify J AddCommGrpCat.{r}]

attribute [local instance] isMonoidal_W_independentCoefficients monoidalCategory

/-- The comparison of the tensor product of sheaves of modules with the sheafification of the
presheaf tensor product is natural in both factors. -/
lemma tensorObjIsoSheafification_hom_naturality
    {M N M' N' : SheafOfModules.{r} ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R)}
    (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g) ≫ (tensorObjIsoSheafification M' N').hom =
      (tensorObjIsoSheafification M N).hom ≫
        (PresheafOfModules.sheafification.{r}
          (𝟙 ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R).obj)).map
          (f.val ⊗ₘ g.val) := by
  let adj := PresheafOfModules.sheafificationAdjunction.{r}
    (𝟙 ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R).obj)
  have hc {P P' : SheafOfModules.{r} ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R)}
      (h : P ⟶ P') : h ≫ inv (adj.counit.app P') = inv (adj.counit.app P) ≫
        (PresheafOfModules.sheafification.{r}
          (𝟙 ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R).obj)).map
          ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars _).map h) := by
    rw [IsIso.comp_inv_eq, Category.assoc, adj.counit_naturality, IsIso.inv_hom_id_assoc]
  simp only [tensorObjIsoSheafification, Iso.trans_hom, Iso.symm_hom, tensorIso_inv,
    Iso.app_inv, asIso_inv, Functor.Monoidal.μIso_hom, NatIso.isIso_inv_app]
  rw [tensorHom_comp_tensorHom_assoc, hc, hc, ← tensorHom_comp_tensorHom_assoc]
  erw [Functor.LaxMonoidal.μ_natural]
  rw [Category.assoc]
  rfl

/-- The inverse comparison of the tensor product of sheaves of modules with the sheafification
of the presheaf tensor product is natural in both factors. -/
lemma tensorObjIsoSheafification_inv_naturality
    {M N M' N' : SheafOfModules.{r} ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R)}
    (f : M ⟶ M') (g : N ⟶ N') :
    (tensorObjIsoSheafification M N).inv ≫ (f ⊗ₘ g) =
      (PresheafOfModules.sheafification.{r}
          (𝟙 ((sheafCompose J (forget₂ CommRingCat.{r} RingCat.{r})).obj R).obj)).map
          (f.val ⊗ₘ g.val) ≫ (tensorObjIsoSheafification M' N').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← tensorObjIsoSheafification_hom_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end SheafOfModules

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open WeilConjectures.SemilinearSections

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{u + 1})

/-- The tensor product of morphisms of sheaves of modules sends pure tensor sections to pure
tensor sections. -/
theorem ordinaryTensorHom_tensorSection
    {M N M' N' : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} J R}
    (f : M ⟶ M') (g : N ⟶ N') (U : Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (ordinaryTensorHom.{u + 1, u, u + 1} J R f g).val.app U
        (tensorSection.{u + 1, u, u + 1} J R M N U x y) =
      tensorSection.{u + 1, u, u + 1} J R M' N' U (f.val.app U x) (g.val.app U y) := by
  let := SheafOfModules.isMonoidal_W_independentCoefficients R
  let := SheafOfModules.monoidalCategory R
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (ring.{u + 1, u, u + 1} J R).obj)
  have h1 := congrArg (fun k ↦ k.val.app U ((adj.unit.app (M.val ⊗ N.val)).app U (x ⊗ₜ y)))
    (SheafOfModules.tensorObjIsoSheafification_inv_naturality f g)
  have h2 := congrArg (fun k ↦ k.app U (x ⊗ₜ y)) (adj.unit.naturality (f.val ⊗ₘ g.val))
  refine h1.trans ?_
  exact congrArg (fun z ↦ (SheafOfModules.tensorObjIsoSheafification M' N').inv.val.app U z)
    h2.symm

end AlgebraicGeometry.ProEtale.SpTowerProjection
