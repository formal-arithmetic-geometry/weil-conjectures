/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeIsoMate
public import WeilConjectures.SixFunctors.Etale.Derived.DualBaseChange
public import WeilConjectures.CategoryTheory.Adjunction.ConjugateCompIso

/-!
# Dual base change along a square of isomorphisms

For a cartesian square `i ≫ c = i ≫ c` of isomorphisms, the dual base change map
`Ri_* Ri^! ⟶ Rc^! Rc_*` (`AlgebraicGeometry.Etale.rightDerivedUpperShriekLowerStarBaseChangeMap`)
is, through the identifications `Ri_! ≅ Ri_*` and `Rc_! ≅ Rc_*`, the counit of `Ri_! ⊣ Ri^!`
followed by the unit of `Rc_! ⊣ Rc^!`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekLowerStarBaseChangeMap_app_of_isIso`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- **Dual base change along a square of isomorphisms**: for isomorphisms `i : F ⟶ S` and
`c : S ⟶ P` with `i ≫ c = i ≫ c` cartesian, the dual base change map `Ri_* Ri^! ⟶ Rc^! Rc_*` is
`Ri_* Ri^! ≅ Ri_! Ri^! ⟶ 𝟭 ⟶ Rc^! Rc_! ≅ Rc^! Rc_*`. -/
lemma rightDerivedUpperShriekLowerStarBaseChangeMap_app_of_isIso {F S P : Scheme.{u}}
    (i : F ⟶ S) (c : S ⟶ P) [IsIso i] [IsIso c] (sq : IsPullback i i c c)
    (N : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq).app N =
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).inv.app
          ((R(i)^![Λ]).obj N) ≫
        (rightDerivedUpperShriekAdjunction Λ i).counit.app N ≫
        (rightDerivedUpperShriekAdjunction Λ c).unit.app N ≫
        (R(c)^![Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c).hom.app
            N) := by
  have hB : rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq = conjugateEquiv
      ((@id (L((i)^*[ModuleCat.{u + 1} Λ]) ⊣ R((i)_*[ModuleCat.{u + 1} Λ]))
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i)).comp
        (rightDerivedUpperShriekAdjunction Λ i))
      ((rightDerivedUpperShriekAdjunction Λ c).comp
        (@id (L((c)^*[ModuleCat.{u + 1} Λ]) ⊣ R((c)_*[ModuleCat.{u + 1} Λ]))
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c)))
      (rightDerivedLowerShriekBaseChangeMap Λ sq) := by
    unfold rightDerivedUpperShriekLowerStarBaseChangeMap
    congr 1
  rw [hB]
  refine conjugateEquiv_comp_app_of_unit_comp_map _ _ _ _
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c) _ (fun X ↦ ?_) N
  have hu := unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app Λ sq X
  rw [rightDerivedLowerShriekCongrIso_hom_app_self, Category.id_comp, Iso.inv_hom_id_app_assoc]
    at hu
  exact hu

end AlgebraicGeometry.Etale
