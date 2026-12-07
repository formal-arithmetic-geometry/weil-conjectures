/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ExceptionalBaseChangePasteHoriz
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangePaste
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekCanonicalMaps

/-!
# Horizontal pasting of the exceptional base change maps

For two cartesian squares side by side, the exceptional base change map
`Lg'^* Rf^! ⟶ Rf'^! Lg^*` (`AlgebraicGeometry.Etale.rightDerivedUpperShriekBaseChangeMap`) of the
outer square is the composite of those of the two squares, up to the composition isomorphisms of
the derived pullbacks (`AlgebraicGeometry.Etale.rightDerivedUpperShriekBaseChangeMap_paste_horiz`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

/-- **Horizontal pasting of the exceptional base change maps**: for cartesian squares
`sq₁ : v' ≫ f = f' ≫ v` and `sq₂ : w' ≫ f' = f'' ≫ w` side by side, with outer square
`sq₃ : v₀' ≫ f = f'' ≫ v₀` where `v₀ = w ≫ v` and `v₀' = w' ≫ v'`, the exceptional base change
map of `sq₃` is `Lw'^*` of that of `sq₁` followed by that of `sq₂`:
```
L(v₀')^* Rf^! ≅ Lw'^* Lv'^* Rf^! ⟶ Lw'^* Rf'^! Lv^* ⟶ Rf''^! Lw^* Lv^* ≅ Rf''^! L(v₀)^*
``` -/
theorem rightDerivedUpperShriekBaseChangeMap_paste_horiz
    {X X' X'' Y Y' Y'' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}
    {v : Y' ⟶ Y} {w : Y'' ⟶ Y'} {v₀ : Y'' ⟶ Y} {v' : X' ⟶ X} {w' : X'' ⟶ X'}
    {v₀' : X'' ⟶ X} [HasCompactification f] [HasCompactification f'] [HasCompactification f'']
    [QuasiCompact f] [QuasiCompact f'] [QuasiCompact f'']
    (sq₁ : IsPullback v' f' f v) (sq₂ : IsPullback w' f'' f' w) (sq₃ : IsPullback v₀' f'' f v₀)
    (hv : v₀ = w ≫ v) (hv' : v₀' = w' ≫ v')
    (N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekBaseChangeMap Λ sq₃).app N =
      (leftDerivedUpperStarComp _ w' v' v₀' hv').hom.app ((R(f)^![Λ]).obj N) ≫
        L((w')^*[ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sq₁).app N) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ sq₂).app (L((v)^*[ModuleCat.{u + 1} Λ]).obj N) ≫
        (R(f'')^![Λ]).map ((leftDerivedUpperStarComp _ w v v₀ hv).inv.app N) := by
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq₁
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq₂
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq₃
  have h := Adjunction.exceptionalBaseChange_paste_horiz' (rightDerivedUpperShriekAdjunction Λ f'')
    (rightDerivedUpperShriekAdjunction Λ f') (rightDerivedUpperShriekAdjunction Λ f)
    (leftDerivedUpperStarComp _ w' v' v₀' hv') (leftDerivedUpperStarComp _ w v v₀ hv)
    (rightDerivedLowerShriekBaseChangeMap Λ sq₂) (rightDerivedLowerShriekBaseChangeMap Λ sq₁)
    (rightDerivedLowerShriekBaseChangeMap Λ sq₃)
    (fun K ↦ (rightDerivedLowerShriekBaseChangeMap_paste_horiz sq₁ sq₂ sq₃ hv hv' K).symm) N
  simp only [Adjunction.exceptionalBaseChange_eq_mateEquiv_inv_app] at h
  exact h

end AlgebraicGeometry.Etale
