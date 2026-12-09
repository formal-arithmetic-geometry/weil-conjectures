/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelHomUncurry
public import WeilConjectures.CategoryTheory.Adjunction.SectionUnitComp
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
import WeilConjectures.Tactic.TransportExact

/-!
# Units and counits of proper pushforwards along composites

For proper `f : X ⟶ Y`, `g : Y ⟶ Z` and `h = f ≫ g`, the transported units
`M ⟶ Rf_* Lf^* M ≅ Rf_! Lf^* M` compose to the transported unit of `h`
(`AlgebraicGeometry.Etale.unit_comp_inv_app_comp_map_unit_comp_inv_app`), and the counits of
`Rf_! ⊣ Rf^!` compose to the counit of `h`
(`AlgebraicGeometry.Etale.map_map_comp_counit_comp_counit`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

-- As in `WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelHomUncurry`.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {X Y Z : Scheme.{u}}

/-- **Composition of the units of the proper pushforwards**, read through `Rf_! ≅ Rf_*`: for
proper `f : X ⟶ Y`, `g : Y ⟶ Z` and `h = f ≫ g`, the composite
`M ⟶ Rg_! Lg^* M ⟶ Rg_! Rf_! Lf^* Lg^* M` is `M ⟶ Rh_! Lh^* M` followed by the composition
isomorphisms. -/
lemma unit_comp_inv_app_comp_map_unit_comp_inv_app (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : h = f ≫ g) [IsProper f] [IsProper g] [IsProper h] [IsProper (f ≫ g)]
    (M : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app M ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g).inv.app
          ((L((g)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
        (R(g)_![ModuleCat.{u + 1} Λ]).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app
              ((L((g)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
            (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).inv.app
              ((L((f)^*[ModuleCat.{u + 1} Λ])).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj M))) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app M ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) h).inv.app
          ((L((h)^*[ModuleCat.{u + 1} Λ])).obj M) ≫
        (R(h)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g h e).hom.app M) ≫
        (rightDerivedLowerShriekCongrIso Λ e).hom.app _ ≫
        (rightDerivedLowerShriekCompIso Λ f g).hom.app _ := by
  subst e
  rw [rightDerivedLowerShriekCongrIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  transport_exact Adjunction.unit_comp_inv_app_comp_map_unit_comp_inv_app
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (f ≫ g))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (f ≫ g))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f g (f ≫ g) rfl)
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f g (f ≫ g) rfl) rfl
    (rightDerivedLowerShriekCompIso Λ f g)
    (fun K ↦ rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar Λ f g K) M

/-- **Composition of the counits of the exceptional pushforwards**: for `f : X ⟶ Y`,
`g : Y ⟶ Z` and `h = f ≫ g`, the composite
`Rg_! Rf_! Rh^! N ≅ Rg_! Rf_! Rf^! Rg^! N ⟶ Rg_! Rg^! N ⟶ N` is
`Rg_! Rf_! ≅ Rh_!` followed by the counit of `Rh_! ⊣ Rh^!`. -/
lemma map_map_comp_counit_comp_counit (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (e : h = f ≫ g)
    [HasCompactification f] [HasCompactification g] [HasCompactification h]
    [HasCompactification (f ≫ g)] [QuasiCompact (f ≫ g)]
    (N : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(g)_![ModuleCat.{u + 1} Λ]).map ((R(f)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekIsoOfEq (Λ := Λ) e).hom.app N ≫
          (rightDerivedUpperShriekCompIso Λ f g).hom.app N) ≫
        (rightDerivedUpperShriekAdjunction Λ f).counit.app ((R(g)^![Λ]).obj N)) ≫
        (rightDerivedUpperShriekAdjunction Λ g).counit.app N =
      (rightDerivedLowerShriekCompIso Λ f g).inv.app _ ≫
        (rightDerivedLowerShriekCongrIso Λ e).inv.app _ ≫
        (rightDerivedUpperShriekAdjunction Λ h).counit.app N := by
  subst e
  rw [rightDerivedLowerShriekCongrIso_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
  have h₁ : (rightDerivedUpperShriekIsoOfEq (Λ := Λ) (rfl : f ≫ g = f ≫ g)).hom.app N = 𝟙 _ :=
    rfl
  rw [h₁, Category.id_comp, rightDerivedUpperShriekCompIso]
  transport_exact Adjunction.map_map_rightAdjointUniq_hom_app_comp_counit
    (rightDerivedUpperShriekAdjunction Λ f) (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedUpperShriekAdjunction Λ (f ≫ g)) (rightDerivedLowerShriekCompIso Λ f g) N


omit [Finite Λ] in
/-- The congruence isomorphism of the lower shriek along `e.symm` is the inverse of the one
along `e`. -/
lemma rightDerivedLowerShriekCongrIso_symm {f f' : X ⟶ Y} [HasCompactification f]
    [HasCompactification f'] (e : f = f') :
    rightDerivedLowerShriekCongrIso Λ e.symm = (rightDerivedLowerShriekCongrIso Λ e).symm := by
  subst e
  rfl

/-- The composition isomorphism of the lower shriek is natural in the first morphism with
respect to the congruence isomorphisms. -/
lemma map_congrIso_hom_app_comp_compIso_inv_app {f f' : X ⟶ Y} (g : Y ⟶ Z) (e : f = f')
    [HasCompactification f] [HasCompactification f'] [HasCompactification g]
    [HasCompactification (f ≫ g)] [HasCompactification (f' ≫ g)] [QuasiCompact (f ≫ g)]
    [QuasiCompact (f' ≫ g)]
    (P : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(g)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedLowerShriekCongrIso Λ e).hom.app P) ≫
        (rightDerivedLowerShriekCompIso Λ f' g).inv.app P =
      (rightDerivedLowerShriekCompIso Λ f g).inv.app P ≫
        (rightDerivedLowerShriekCongrIso Λ (congrArg (· ≫ g) e)).hom.app P := by
  subst e
  simp [rightDerivedLowerShriekCongrIso_refl]

end AlgebraicGeometry.Etale
