/-
Copyright (c) 2026 Weil conjectures project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weil conjectures project
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeIsoMate
public import WeilConjectures.SixFunctors.Etale.Derived.UnboundedCompactSupportFormalism
public import WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarAdjunctionCompat
public import WeilConjectures.SixFunctors.LowerShriek.Formalism.BaseChangeMate
import all WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement

/-!
# Compact-support base change along proper vertical maps

Let `Λ` be a finite coefficient ring and `g ≫ a = a' ≫ h` a cartesian square of schemes with `g`
and `h` proper. The compact-support base change map `Ex_! : Lh^* Ra_! ⟶ Ra'_! Lg^*`
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekBaseChangeMap`) is adjoint, under
`Lh^* ⊣ Rh_*`, to the composite
```
Ra_! ⟶ Ra_! Rg_* Lg^* ≅ Ra_! Rg_! Lg^* ≅ R(g ≫ a)_! Lg^* = R(a' ≫ h)_! Lg^* ≅ Rh_! Ra'_! Lg^*
  ≅ Rh_* Ra'_! Lg^*
```
of the unit of `Lg^* ⊣ Rg_*`, the identifications `Rg_! ≅ Rg_*`, `Rh_! ≅ Rh_*` and the
composition isomorphisms of the lower shriek
(`AlgebraicGeometry.Etale.unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app_of_isProper`).
This generalizes
`AlgebraicGeometry.Etale.unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app`, where `g`
and `h` are isomorphisms.

The proof transports the statement to the compact support formalism of the unbounded étale derived
categories (`AlgebraicGeometry.Etale.unboundedCompactSupportFormalism`), where it is
`AlgebraicGeometry.CompactSupportFormalism.mateEquiv_lowerShriekBaseChange`.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- The formalism `AlgebraicGeometry.Etale.unboundedCompactSupportFormalism`. -/
local notation "𝔽" => unboundedCompactSupportFormalism Λ

section Formalism

variable {X Y : Scheme.{u}}

/-- The identification `Rf_! ≅ f_*` of a proper `f` in the unbounded étale formalism is
`AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar`. -/
lemma unboundedCompactSupportFormalism_lowerShriekIsoPfOfIsProper (f : X ⟶ Y) [IsProper f]
    [HasCompactification f] :
    (𝔽).lowerShriekIsoPfOfIsProper f =
      rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f := by
  refine Iso.ext ?_
  rw [rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_eq_shriekIso Λ f
    (HasCompactification.compactification f), CompactSupportFormalism.shriekIso_refl]
  simp [CompactSupportFormalism.lowerShriekIsoPfOfIsProper]

omit [Finite Λ] in
/-- The isomorphism `Rf_! ≅ Rf'_!` for `f = f'` of the unbounded étale formalism is
`AlgebraicGeometry.Etale.rightDerivedLowerShriekCongrIso`. -/
lemma unboundedCompactSupportFormalism_lowerShriekCongr {f f' : X ⟶ Y} [HasCompactification f]
    [HasCompactification f'] (e : f = f') :
    (𝔽).lowerShriekCongr e = rightDerivedLowerShriekCongrIso Λ e := by
  subst e
  rfl

end Formalism

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}

/-- The compact-support base change of the unbounded étale formalism is
`AlgebraicGeometry.Etale.rightDerivedLowerShriekBaseChangeMap`, transported along the
identifications `Lg^* ≅ D(g^*)` of the derived pullbacks. -/
lemma unboundedCompactSupportFormalism_lowerShriekBaseChange [HasCompactification f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback g' f' f g) :
    (𝔽).lowerShriekBaseChange sq =
      Functor.whiskerLeft (R(f)_![ModuleCat.{u + 1} Λ])
          (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g).inv ≫
        rightDerivedLowerShriekBaseChangeMap Λ sq ≫
        Functor.whiskerRight
          (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g').hom _ :=
  unbounded_chosen_base_change Λ sq

/-- The mate of `AlgebraicGeometry.Etale.rightDerivedLowerShriekBaseChangeMap` under
`Lg'^* ⊣ Rg'_*` and `Lg^* ⊣ Rg_*` is the mate of the compact-support base change of the
unbounded étale formalism. -/
lemma mateEquiv_rightDerivedLowerShriekBaseChangeMap [HasCompactification f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback g' f' f g) :
    mateEquiv (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g')
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
        (rightDerivedLowerShriekBaseChangeMap Λ sq) =
      mateEquiv ((𝔽).adj g') ((𝔽).adj g) ((𝔽).lowerShriekBaseChange sq) := by
  change _ = mateEquiv (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g')
    (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g) _
  rw [mapDerivedUpperStarLowerStarAdjunction_eq, mapDerivedUpperStarLowerStarAdjunction_eq,
    mate_ofNatIsoLeft, unboundedCompactSupportFormalism_lowerShriekBaseChange]
  congr 1
  ext K
  simp

section Generic

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ S₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ S₂ : D ⥤ C}
  {P Q : B ⥤ C}

/-- If the mate of a 2-square `α : G ⋙ L₂ ⟶ L₁ ⋙ H` is a composite
`R₁ ⋙ G ≅ S₁ ⋙ G ≅ P ≅ Q ≅ H ⋙ S₂ ≅ H ⋙ R₂` of isomorphisms, then the adjunct of `α` under
`L₂ ⊣ R₂` is the unit of `L₁ ⊣ R₁` followed by this composite. -/
private lemma unit_app_comp_map_app_eq_of_mateEquiv_eq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (ι₁ : S₁ ≅ R₁) (ι₂ : S₂ ≅ R₂) (c₁ : P ≅ S₁ ⋙ G) (e : P ≅ Q)
    (c₂ : Q ≅ H ⋙ S₂)
    (hα : mateEquiv adj₁ adj₂ α = Functor.whiskerRight ι₁.inv G ≫ c₁.inv ≫ e.hom ≫ c₂.hom ≫
      Functor.whiskerLeft H ι₂.hom) (K : A) :
    adj₂.unit.app (G.obj K) ≫ R₂.map (α.app K) =
      G.map (adj₁.unit.app K) ≫ G.map (ι₁.inv.app (L₁.obj K)) ≫ c₁.inv.app (L₁.obj K) ≫
        e.hom.app (L₁.obj K) ≫ c₂.hom.app (L₁.obj K) ≫ ι₂.hom.app (H.obj (L₁.obj K)) := by
  refine (unit_mateEquiv adj₁ adj₂ α K).symm.trans ?_
  rw [hα]
  simp

end Generic

section ProperUnit

variable {X X' s s' : Scheme.{u}} {g : X' ⟶ X} {h : s' ⟶ s} {a : X ⟶ s} {a' : X' ⟶ s'}
  [QuasiCompact a] [HasCompactification a] [QuasiCompact a'] [HasCompactification a']

/-- **Compact-support base change is adjoint to the composition isomorphism** along proper
vertical maps: for a cartesian square `g ≫ a = a' ≫ h` with `g` and `h` proper,
`Ex_! : Lh^* Ra_! ⟶ Ra'_! Lg^*` is adjoint, under `Lh^* ⊣ Rh_*`, to the composite
```
Ra_! ⟶ Ra_! Rg_* Lg^* ≅ Ra_! Rg_! Lg^* ≅ R(g ≫ a)_! Lg^* = R(a' ≫ h)_! Lg^* ≅ Rh_! Ra'_! Lg^*
  ≅ Rh_* Ra'_! Lg^*.
``` -/
theorem unit_app_comp_map_rightDerivedLowerShriekBaseChangeMap_app_of_isProper [IsProper g]
    [IsProper h] (sq : IsPullback g a' a h) [HasCompactification (a' ≫ h)]
    [QuasiCompact (a' ≫ h)] [HasCompactification (g ≫ a)] [QuasiCompact (g ≫ a)]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (R((h)_*[ModuleCat.{u + 1} Λ])).map ((rightDerivedLowerShriekBaseChangeMap Λ sq).app K) =
      (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).unit.app K) ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g).inv.app
            ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
        (rightDerivedLowerShriekCompIso Λ g a).inv.app ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekCongrIso Λ sq.w).hom.app ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekCompIso Λ a' h).hom.app ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) h).hom.app
          ((R(a')_![ModuleCat.{u + 1} Λ]).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)) := by
  have hg := rightDerivedLowerShriekCompIso_eq_symm (Λ := Λ) g a
  have ha := rightDerivedLowerShriekCompIso_eq_symm (Λ := Λ) a' h
  rw [← unboundedCompactSupportFormalism_lowerShriekCompIso] at hg ha
  have key : mateEquiv (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h)
      (rightDerivedLowerShriekBaseChangeMap Λ sq) =
      Functor.whiskerRight
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g).inv
          (R(a)_![ModuleCat.{u + 1} Λ]) ≫
        (rightDerivedLowerShriekCompIso Λ g a).inv ≫ (rightDerivedLowerShriekCongrIso Λ sq.w).hom ≫
        (rightDerivedLowerShriekCompIso Λ a' h).hom ≫
        Functor.whiskerLeft (R(a')_![ModuleCat.{u + 1} Λ])
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) h).hom := by
    rw [mateEquiv_rightDerivedLowerShriekBaseChangeMap, (𝔽).mateEquiv_lowerShriekBaseChange sq,
      unboundedCompactSupportFormalism_lowerShriekIsoPfOfIsProper,
      unboundedCompactSupportFormalism_lowerShriekIsoPfOfIsProper,
      unboundedCompactSupportFormalism_lowerShriekCongr, hg, ha]
    rfl
  exact unit_app_comp_map_app_eq_of_mateEquiv_eq (L₁ := L((g)^*[ModuleCat.{u + 1} Λ]))
    (L₂ := L((h)^*[ModuleCat.{u + 1} Λ]))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h)
    (rightDerivedLowerShriekBaseChangeMap Λ sq)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) h)
    (rightDerivedLowerShriekCompIso Λ g a) (rightDerivedLowerShriekCongrIso Λ sq.w)
    (rightDerivedLowerShriekCompIso Λ a' h) key K

end ProperUnit

end AlgebraicGeometry.Etale
