/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.BaseChange.UnboundedComparisonBaseChange
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleLowerShriekComparison
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleLowerShriekCompactification
import WeilConjectures.SixFunctors.ProEtale.Comparison.UpperStarUnit

/-!
# The derived comparison `ν^*` and extension by zero along an étale morphism

Let `e : X ⟶ Y` be étale and `B = ModuleCat Λ`. We record how the comparison `ν^*` from the étale
to the pro-étale site intertwines the derived adjunctions `De_! ⊣ Le^*` on the unbounded derived
categories of both sites.

## Main definitions

- `AlgebraicGeometry.ProEtale.fixSiteEtaleComparison`: the isomorphism
  `Dν_Y^* ∘ De^{ét}_! ≅ De^{proét}_! ∘ Dν_X^*` induced by
  `AlgebraicGeometry.ProEtale.etaleLowerShriekComparisonUpperStarIso`.

## Main statements

- `AlgebraicGeometry.ProEtale.comparisonUpperStar_derivedEtaleLowerShriekAdjunction_unit`: the
  unit compatibility for `De_! ⊣ Le^*`.
- `AlgebraicGeometry.ProEtale.comparisonUpperStar_derivedEtaleLowerShriekAdjunction_counit`: the
  counit compatibility for `De_! ⊣ Le^*`.
- `AlgebraicGeometry.ProEtale.comparisonUpperStar_derivedEtaleLowerShriekAdjunction_homEquiv_symm`:
  the compatibility of adjoint transposes for `De_! ⊣ Le^*`.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'}

/-- Given adjunctions `F ⊣ G` and `F' ⊣ G'`, functors `N : C ⥤ C'`, `M : D ⥤ D'` and
isomorphisms `e : F ⋙ M ≅ N ⋙ F'`, `a : G ⋙ N ≅ M ⋙ G'` compatible with the units, `M` of the
counit of `F ⊣ G` is `e`, followed by `F'` of `a` and the counit of `F' ⊣ G'`. -/
lemma map_counit_app_of_unit_comp_eq (adj : F ⊣ G) (adj' : F' ⊣ G') (N : C ⥤ C') (M : D ⥤ D')
    (e : F ⋙ M ≅ N ⋙ F') (a : G ⋙ N ≅ M ⋙ G')
    (hu : ∀ X, N.map (adj.unit.app X) ≫ a.hom.app (F.obj X) ≫
      G'.map (e.hom.app X) = adj'.unit.app (N.obj X)) (Y : D) :
    M.map (adj.counit.app Y) = e.hom.app (G.obj Y) ≫
      F'.map (a.hom.app Y) ≫ adj'.counit.app (M.obj Y) := by
  rw [← cancel_epi (e.inv.app (G.obj Y))]
  simp only [Iso.inv_hom_id_app_assoc]
  apply (adj'.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  conv_lhs => rw [← hu (G.obj Y)]
  simp only [Functor.map_comp, Category.assoc]
  rw [← G'.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hn := a.hom.naturality (adj.counit.app Y)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hn
  erw [← hn]
  rw [← N.map_comp_assoc, adj.right_triangle_components]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hn' := adj'.unit.naturality (a.hom.app Y)
  dsimp only [Functor.comp_map, Functor.id_map] at hn'
  erw [← reassoc_of% hn', adj'.right_triangle_components, Category.comp_id]

/-- Under the hypotheses of `map_counit_app_of_unit_comp_eq`, `M` of the adjoint transpose of
`f : X ⟶ G Y` for `F ⊣ G` is `e`, followed by the adjoint transpose of `N f ≫ a` for
`F' ⊣ G'`. -/
lemma map_homEquiv_symm_of_unit_comp_eq (adj : F ⊣ G) (adj' : F' ⊣ G') (N : C ⥤ C')
    (M : D ⥤ D') (e : F ⋙ M ≅ N ⋙ F') (a : G ⋙ N ≅ M ⋙ G')
    (hu : ∀ X, N.map (adj.unit.app X) ≫ a.hom.app (F.obj X) ≫
      G'.map (e.hom.app X) = adj'.unit.app (N.obj X)) {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    M.map ((adj.homEquiv X Y).symm f) =
      e.hom.app X ≫ (adj'.homEquiv (N.obj X) (M.obj Y)).symm (N.map f ≫ a.hom.app Y) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    map_counit_app_of_unit_comp_eq adj adj' N M e a hu, Functor.map_comp, Category.assoc]
  have hn := e.hom.naturality f
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [reassoc_of% hn]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.ProEtale

variable (Λ : Type (u + 1)) [CommRing Λ] {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e]

/-- The derived site comparison for the extension by zero along an étale morphism,
`Dν_Y^* ∘ De^{ét}_! ≅ De^{proét}_! ∘ Dν_X^*`, the degreewise extension of the sheaf comparison
`AlgebraicGeometry.ProEtale.etaleLowerShriekComparisonUpperStarIso`. -/
noncomputable def fixSiteEtaleComparison :
    D(Etale.etaleLowerShriek (ModuleCat.{u + 1} Λ) e inferInstance) ⋙
        D(ν^*(Y)[ModuleCat.{u + 1} Λ]) ≅
      D(ν^*(X)[ModuleCat.{u + 1} Λ]) ⋙ D(weaklyEtaleLowerShriek (ModuleCat.{u + 1} Λ) e) :=
  Functor.mapDerivedCategorySquareIso
    (etaleLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} Λ) e)

/-- The derived isomorphism induced by the inverse of
`etaleLowerShriekComparisonUpperStarIso` is the inverse of `fixSiteEtaleComparison`. -/
lemma mapDerivedCategorySquareIso_etaleLowerShriekComparisonUpperStarIso_symm :
    Functor.mapDerivedCategorySquareIso
        (etaleLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} Λ) e).symm =
      (fixSiteEtaleComparison Λ e).symm := by
  apply Iso.ext
  simp only [fixSiteEtaleComparison, Functor.mapDerivedCategorySquareIso, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapDerivedCategoryNatIso_symm,
    Category.assoc]

/-- **Unit compatibility** for the derived extension by zero along an étale morphism, in the
form of the adjunctions `De_! ⊣ Le^*`: for `K ∈ D(X_ét, Λ)`, `ν_X^*` of the étale unit
`K ⟶ Le^* e_! K`, followed by the pullback comparison `ν_X^* Le^* ≅ Le^* ν_Y^*`
(`leftDerivedUpperStarComparisonIsoUnbounded`) and `Le^*` of `fixSiteEtaleComparison`, is the
pro-étale unit `ν_X^* K ⟶ Le^* e_! ν_X^* K`. -/
theorem comparisonUpperStar_derivedEtaleLowerShriekAdjunction_unit
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    D(ν^*(X)[ModuleCat.{u + 1} Λ]).map
        ((Etale.derivedEtaleLowerShriekAdjunction (ModuleCat.{u + 1} Λ) e).unit.app K) ≫
      (leftDerivedUpperStarComparisonIsoUnbounded Λ e).hom.app
        (D(Etale.etaleLowerShriek (ModuleCat.{u + 1} Λ) e inferInstance).obj K) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} Λ) e).map
        ((fixSiteEtaleComparison Λ e).hom.app K) =
    (derivedWeaklyEtaleLowerShriekAdjunction Λ e).unit.app
      (D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K) := by
  have h := comparisonUpperStar_mapDerivedCategory_unit_etaleLowerShriek Λ e K
  rw [mapDerivedCategorySquareIso_etaleLowerShriekComparisonUpperStarIso_symm] at h
  have h' := h =≫ D(ProEtale.upperStar (ModuleCat.{u + 1} Λ) e).map
    ((fixSiteEtaleComparison Λ e).hom.app K)
  rw [Category.assoc, Category.assoc, Iso.symm_hom, ← Functor.map_comp, Iso.inv_hom_id_app] at h'
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h'
  simp only [Etale.derivedEtaleLowerShriekAdjunction, Etale.derivedEtaleLowerShriekMapAdjunction,
    derivedWeaklyEtaleLowerShriekAdjunction, Adjunction.ofNatIsoRight_unit,
    NatTrans.comp_app, Functor.whiskerLeft_app, Iso.symm_hom, h',
    leftDerivedUpperStarComparisonIsoUnbounded, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.map_comp, Category.assoc,
    comparisonUpperStarCompUpperStarIso_eq]
  rw [← Functor.map_comp_assoc _ ((Etale.leftDerivedUpperStarIsoMapDerivedCategory
      (ModuleCat.{u + 1} Λ) e).inv.app _), Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [← (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) e).inv.naturality
    ((fixSiteEtaleComparison Λ e).hom.app K)]
  simp

/-- **Counit compatibility** for the derived extension by zero along an étale morphism: for
`L ∈ D(Y_ét, Λ)`, the inverse of `fixSiteEtaleComparison` followed by `ν_Y^*` of the étale counit
`e_! Le^* L ⟶ L` is `e_!` of the pullback comparison followed by the pro-étale counit. -/
theorem comparisonUpperStar_derivedEtaleLowerShriekAdjunction_counit
    (L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (fixSiteEtaleComparison Λ e).inv.app (L(Etale.upperStar (ModuleCat.{u + 1} Λ) e).obj L) ≫
      D(ν^*(Y)[ModuleCat.{u + 1} Λ]).map
        ((Etale.derivedEtaleLowerShriekAdjunction (ModuleCat.{u + 1} Λ) e).counit.app L) =
    D(weaklyEtaleLowerShriek (ModuleCat.{u + 1} Λ) e).map
        ((leftDerivedUpperStarComparisonIsoUnbounded Λ e).hom.app L) ≫
      (derivedWeaklyEtaleLowerShriekAdjunction Λ e).counit.app
        (D(ν^*(Y)[ModuleCat.{u + 1} Λ]).obj L) := by
  rw [Adjunction.map_counit_app_of_unit_comp_eq _ _ _ _ _ _
    (comparisonUpperStar_derivedEtaleLowerShriekAdjunction_unit Λ e), Iso.inv_hom_id_app_assoc]

/-- **Transpose compatibility** for the derived extension by zero along an étale morphism: for
`K ∈ D(X_ét, Λ)`, `M ∈ D(Y_ét, Λ)` and `f : K ⟶ Le^* M`, `ν_Y^*` of the adjoint transpose
`e_! K ⟶ M` of `f` is `fixSiteEtaleComparison` followed by the pro-étale adjoint transpose of
`ν_X^* f` composed with the pullback comparison `ν_X^* Le^* M ≅ Le^* ν_Y^* M`. -/
theorem comparisonUpperStar_derivedEtaleLowerShriekAdjunction_homEquiv_symm
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : K ⟶ (L(Etale.upperStar (ModuleCat.{u + 1} Λ) e)).obj M) :
    D(ν^*(Y)[ModuleCat.{u + 1} Λ]).map
        (((Etale.derivedEtaleLowerShriekAdjunction (ModuleCat.{u + 1} Λ) e).homEquiv K M).symm
          f) =
      (fixSiteEtaleComparison Λ e).hom.app K ≫
        ((derivedWeaklyEtaleLowerShriekAdjunction Λ e).homEquiv _ _).symm
          (D(ν^*(X)[ModuleCat.{u + 1} Λ]).map f ≫
            (leftDerivedUpperStarComparisonIsoUnbounded Λ e).hom.app M) :=
  Adjunction.map_homEquiv_symm_of_unit_comp_eq _ _ _ _ _ _
    (comparisonUpperStar_derivedEtaleLowerShriekAdjunction_unit Λ e) f

end AlgebraicGeometry.ProEtale
