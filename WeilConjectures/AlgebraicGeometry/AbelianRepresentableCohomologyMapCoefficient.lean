/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.CyclicDerivedHomComparisonMap

/-!
# Naturality of the free-representable cohomology comparison in the coefficients

The comparison `abelianRepresentableCohomologyMap h F q W`, from the raw derived `Hom`
presentation of `Hᵠ(Y ×_X W, F)` to the cohomology of `fst^* F`, is natural in the coefficient
sheaf `F`: postcomposition with a map `φ : F ⟶ G` corresponds to the map induced by
`fst^* φ` on cohomology.

## References

* Stacks Project, Tag 03Q8
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Etale

set_option backward.isDefEq.respectTransparency false in
/-- The identification of bounded below derived `Hom` with `Ext` is compatible with
postcomposition by a map of coefficients. -/
lemma abelianPlusHomExtEquiv_comp_shift_map {X : Scheme.{u}}
    {A F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (q : ℕ)
    (ξ : (DerivedCategory.Plus.singleFunctor _ 0).obj A ⟶
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) :
    abelianPlusHomExtEquiv A G q (ξ ≫ ((DerivedCategory.Plus.singleFunctor _ 0).map φ)⟦(q : ℤ)⟧') =
      (abelianPlusHomExtEquiv A F q ξ).comp (Abelian.Ext.mk₀ φ) (add_zero q) := by
  apply (Abelian.Ext.homAddEquiv).injective
  simp only [Abelian.Ext.homAddEquiv_apply, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom,
    ShiftedHom.comp_mk₀]
  unfold abelianPlusHomExtEquiv
  simp only [AddEquiv.trans_apply]
  rw [← Abelian.Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply,
    ← Abelian.Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply]
  let I := DerivedCategory.Plus.ι (C := Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
  let C := Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
  let s := DerivedCategory.Plus.singleFunctor C 0
  let j := DerivedCategory.Plus.singleFunctorιIso C 0
  have key : j.inv.app A ≫ I.map (ξ ≫ (s.map φ)⟦(q : ℤ)⟧') ≫
      ((I.commShiftIso (q : ℤ)).app (s.obj G)).hom =
      (j.inv.app A ≫ I.map ξ ≫ ((I.commShiftIso (q : ℤ)).app (s.obj F)).hom) ≫
        ((DerivedCategory.singleFunctor _ 0).map φ)⟦(q : ℤ)⟧' := by
    rw [Functor.map_comp, Category.assoc, Iso.app_hom, Iso.app_hom,
      Functor.commShiftIso_hom_naturality]
    simp only [Category.assoc]
    rfl
  exact key

/-- **Naturality of the free-representable comparison in the coefficients.** Postcomposition
with the map of shifted single complexes induced by `φ : F ⟶ G` corresponds to the map induced
on cohomology by `fst^* φ` (Stacks, Tag 03Q8). -/
theorem abelianRepresentableCohomologyMap_comp_shift_map {X Y : Scheme.{u}} (h : Y ⟶ X)
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (q : ℕ) (W : X.Etale)
    (ξ : (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((upperStar AddCommGrpCat.{u + 1} h).obj ((abelianRepresentable X).obj W)) ⟶
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) :
    abelianRepresentableCohomologyMap h G q W
        (ξ ≫ ((DerivedCategory.Plus.singleFunctor _ 0).map φ)⟦(q : ℤ)⟧') =
      Sheaf.H.map ((upperStar AddCommGrpCat.{u + 1} (pullback.fst h W.hom)).map φ) q
        (abelianRepresentableCohomologyMap h F q W ξ) := by
  simp only [abelianRepresentableCohomologyMap, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, abelianPlusHomExtEquiv_comp_shift_map]
  rw [Functor.mapExtAddHom_apply, Functor.mapExtAddHom_apply, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Sheaf.H.map_apply]
  simp only [Abelian.Ext.bilinearComp_apply_apply]
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero]

end AlgebraicGeometry.Etale
