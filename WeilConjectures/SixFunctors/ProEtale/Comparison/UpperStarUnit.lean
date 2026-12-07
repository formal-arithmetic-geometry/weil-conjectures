/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.Comparison.SectionsFunctor
public import WeilConjectures.WeilSheaf.SmoothPurityComparisonRestriction

/-!
# The unit of the comparison pullback and pullback

For `g : Y ⟶ X`, the commutation `comparisonUpperStarUpperStarIso A g : g^* ν_X^* ≅ ν_Y^* g^*` of
the comparison pullbacks with pullback is the conjugate of the identity `ν_X_* g_* = g_* ν_Y_*`.
Equivalently, its adjoint transpose for `ν_X^* ⋙ g^* ⊣ g_* ⋙ ν_X_*` is the unit of
`g^* ⋙ ν_Y^* ⊣ ν_Y_* ⋙ g_*` (`homEquiv_comparisonUpperStarUpperStarIso_hom_app`). The other
construction `comparisonUpperStarCompUpperStarIso` of this commutation is the same isomorphism
(`comparisonUpperStarCompUpperStarIso_eq`).
-/

@[expose] public section

universe u' u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  {Y X : Scheme.{u}} (g : Y ⟶ X)

/-- The two constructions of the commutation of the comparison pullbacks with pullback agree. -/
lemma comparisonUpperStarCompUpperStarIso_eq :
    comparisonUpperStarCompUpperStarIso A g = comparisonUpperStarUpperStarIso A g := by
  unfold comparisonUpperStarCompUpperStarIso comparisonUpperStarUpperStarIso
  rw [purity_lowerStarCompComparisonLowerStarIso_eq]

/-- The adjoint transpose of `comparisonUpperStarUpperStarIso A g` for
`ν_X^* ⋙ g^* ⊣ g_* ⋙ ν_X_*` is the unit of `g^* ⋙ ν_Y^* ⊣ ν_Y_* ⋙ g_*`. -/
lemma homEquiv_comparisonUpperStarUpperStarIso_hom_app (M : Sheaf X.smallEtaleTopology A) :
    ((comparisonAdjunction A X).comp (ProEtale.upperStarLowerStarAdjunction A g)).homEquiv M
        ((comparisonUpperStar A Y).obj ((Etale.upperStar A g).obj M))
        ((comparisonUpperStarUpperStarIso A g).hom.app M) =
      ((Etale.upperStarLowerStarAdjunction A g).comp (comparisonAdjunction A Y)).unit.app M := by
  have h := unit_conjugateEquiv_symm
    ((Etale.upperStarLowerStarAdjunction A g).comp (comparisonAdjunction A Y))
    ((comparisonAdjunction A X).comp (ProEtale.upperStarLowerStarAdjunction A g))
    (lowerStarComparisonLowerStarIso A g).symm.hom M
  rw [Adjunction.homEquiv_unit]
  exact (h.symm.trans (Category.comp_id _) :)

/-- Transposing `comparisonUpperStarUpperStarIso A g` followed by a map `y` along `g^* ⊣ g_*`
and `ν_X^* ⊣ ν_X_*` is transposing `y` along `ν_Y^* ⊣ ν_Y_*` and `g^* ⊣ g_*`. -/
lemma homEquiv_homEquiv_comparisonUpperStarUpperStarIso_hom_app_comp
    {M : Sheaf X.smallEtaleTopology A} {P : Sheaf (Scheme.ProEt.topology Y) A}
    (y : (comparisonUpperStar A Y).obj ((Etale.upperStar A g).obj M) ⟶ P) :
    (comparisonAdjunction A X).homEquiv _ _
        ((ProEtale.upperStarLowerStarAdjunction A g).homEquiv _ _
          ((comparisonUpperStarUpperStarIso A g).hom.app M ≫ y)) =
      (Etale.upperStarLowerStarAdjunction A g).homEquiv _ _
        ((comparisonAdjunction A Y).homEquiv _ _ y) := by
  have h : (comparisonAdjunction A X).homEquiv _ _
      ((ProEtale.upperStarLowerStarAdjunction A g).homEquiv _ _
        ((comparisonUpperStarUpperStarIso A g).hom.app M ≫ y)) =
      ((comparisonAdjunction A X).comp (ProEtale.upperStarLowerStarAdjunction A g)).homEquiv _ _
        ((comparisonUpperStarUpperStarIso A g).hom.app M ≫ y) := by
    rw [Adjunction.comp_homEquiv]
    rfl
  rw [h, Adjunction.homEquiv_naturality_right]
  erw [homEquiv_comparisonUpperStarUpperStarIso_hom_app]
  rw [Adjunction.comp_unit_app, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_comp, Category.assoc]
  rfl

end AlgebraicGeometry.ProEtale
