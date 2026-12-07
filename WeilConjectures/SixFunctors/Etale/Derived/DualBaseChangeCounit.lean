/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.BaseChangeCounit
public import WeilConjectures.SixFunctors.Etale.Derived.DualBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeProperMate
public import WeilConjectures.Tactic.ExactModProofs
import all WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedEtaleCompactSupportComparisonsSupplement

/-!
# Dual base change and the counits along proper maps

Let `Λ` be a finite coefficient ring and `ι ≫ c = d ≫ Δ` a cartesian square of schemes with `ι`
and `Δ` proper. This file proves that the dual base change `Rd^! RΔ_* ⟶ ... `, more precisely
`Rι_* Rd^! ⟶ Rc^! RΔ_*`, followed by `Rc^!` of the counit of `RΔ_! ⊣ RΔ^!`, is the composition
isomorphism `Rd^! RΔ^! ≅ Rι^! Rc^!` of the exceptional inverse images followed by the counit of
`Rι_! ⊣ Rι^!`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekLowerStarBaseChangeMap_app_comp_counit`).

## Implementation details

The compact-support base change of the square is the mate of the composition law
`Rι_! Rc_! ≅ R(ι ≫ c)_! = R(d ≫ Δ)_! ≅ Rd_! RΔ_!`
(`AlgebraicGeometry.Etale.mateEquiv_rightDerivedLowerShriekBaseChangeMap_of_isProper`), and the
statement is `CategoryTheory.Adjunction.conjugateEquiv_baseChange_app_comp_counit`.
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

variable {X X' s s' : Scheme.{u}} {g : X' ⟶ X} {h : s' ⟶ s} {a : X ⟶ s} {a' : X' ⟶ s'}
  [QuasiCompact a] [HasCompactification a] [QuasiCompact a'] [HasCompactification a']

/-- **Compact-support base change along proper vertical maps is the mate of the composition
law**: for a cartesian square `g ≫ a = a' ≫ h` with `g` and `h` proper, the mate of
`Ex_! : Ra_! ⋙ Lh^* ⟶ Lg^* ⋙ Ra'_!` under `Lg^* ⊣ Rg_*` and `Lh^* ⊣ Rh_*` is
```
Rg_* ⋙ Ra_! ≅ Rg_! ⋙ Ra_! ≅ R(g ≫ a)_! = R(a' ≫ h)_! ≅ Ra'_! ⋙ Rh_! ≅ Ra'_! ⋙ Rh_*.
``` -/
theorem mateEquiv_rightDerivedLowerShriekBaseChangeMap_of_isProper [IsProper g] [IsProper h]
    (sq : IsPullback g a' a h) [HasCompactification (a' ≫ h)] [QuasiCompact (a' ≫ h)]
    [HasCompactification (g ≫ a)] [QuasiCompact (g ≫ a)] :
    mateEquiv (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h)
        (rightDerivedLowerShriekBaseChangeMap Λ sq) =
      Functor.whiskerRight
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g).inv
          (R(a)_![ModuleCat.{u + 1} Λ]) ≫
        (rightDerivedLowerShriekCompIso Λ g a).inv ≫ (rightDerivedLowerShriekCongrIso Λ sq.w).hom ≫
        (rightDerivedLowerShriekCompIso Λ a' h).hom ≫
        Functor.whiskerLeft (R(a')_![ModuleCat.{u + 1} Λ])
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) h).hom := by
  have hg := rightDerivedLowerShriekCompIso_eq_symm (Λ := Λ) g a
  have ha := rightDerivedLowerShriekCompIso_eq_symm (Λ := Λ) a' h
  rw [← unboundedCompactSupportFormalism_lowerShriekCompIso] at hg ha
  rw [mateEquiv_rightDerivedLowerShriekBaseChangeMap, (𝔽).mateEquiv_lowerShriekBaseChange sq,
    unboundedCompactSupportFormalism_lowerShriekIsoPfOfIsProper,
    unboundedCompactSupportFormalism_lowerShriekIsoPfOfIsProper,
    unboundedCompactSupportFormalism_lowerShriekCongr, hg, ha]
  rfl

variable {F C P : Scheme.{u}} {ι : F ⟶ C} {d : F ⟶ X} {c : C ⟶ P} {Δ : X ⟶ P}

section Square

variable [HasCompactification ι] [HasCompactification Δ] [HasCompactification c]
  [HasCompactification d] [HasCompactification (ι ≫ c)] [QuasiCompact (ι ≫ c)]
  [HasCompactification (d ≫ Δ)] [QuasiCompact (d ≫ Δ)]

/-- The composition law `Rι_! ⋙ Rc_! ≅ R(ι ≫ c)_! = R(d ≫ Δ)_! ≅ Rd_! ⋙ RΔ_!` of a commutative
square `ι ≫ c = d ≫ Δ`. -/
noncomputable def rightDerivedLowerShriekSquareIso (w : ι ≫ c = d ≫ Δ) :
    R(ι)_![ModuleCat.{u + 1} Λ] ⋙ R(c)_![ModuleCat.{u + 1} Λ] ≅
      R(d)_![ModuleCat.{u + 1} Λ] ⋙ R(Δ)_![ModuleCat.{u + 1} Λ] :=
  (rightDerivedLowerShriekCompIso Λ ι c).symm ≪≫ rightDerivedLowerShriekCongrIso Λ w ≪≫
    rightDerivedLowerShriekCompIso Λ d Δ

end Square

variable [IsProper ι] [IsProper Δ] [HasCompactification c] [QuasiCompact c] [HasCompactification d]
  [QuasiCompact d] [HasCompactification (ι ≫ c)] [QuasiCompact (ι ≫ c)]
  [HasCompactification (d ≫ Δ)] [QuasiCompact (d ≫ Δ)]

/-- **Dual base change and the exceptional counits**: for a cartesian square `ι ≫ c = d ≫ Δ` with
`ι` and `Δ` proper and `M ∈ D(P_ét, Λ)`,
```
Rι_* Rd^! RΔ^! M ⟶ Rc^! RΔ_* RΔ^! M ≅ Rc^! RΔ_! RΔ^! M --Rc^! ε_Δ--> Rc^! M
```
is the conjugate `Rd^! RΔ^! ⟶ Rι^! Rc^!` of the composition law of the square, followed by
`Rι_* ≅ Rι_!` and the counit of `Rι_! ⊣ Rι^!`. -/
theorem rightDerivedUpperShriekLowerStarBaseChangeMap_app_comp_counit (sq : IsPullback ι d c Δ)
    (M : DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq).app ((R(Δ)^![Λ]).obj M) ≫
        (R(c)^![Λ]).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ).inv.app _ ≫
            (rightDerivedUpperShriekAdjunction Λ Δ).counit.app M) =
      (R((ι)_*[ModuleCat.{u + 1} Λ])).map
          ((conjugateEquiv ((rightDerivedUpperShriekAdjunction Λ d).comp
              (rightDerivedUpperShriekAdjunction Λ Δ))
            ((rightDerivedUpperShriekAdjunction Λ ι).comp (rightDerivedUpperShriekAdjunction Λ c))
            (rightDerivedLowerShriekSquareIso Λ sq.w).hom).app M) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι).inv.app
          ((R(ι)^![Λ]).obj ((R(c)^![Λ]).obj M)) ≫
        (rightDerivedUpperShriekAdjunction Λ ι).counit.app ((R(c)^![Λ]).obj M) := by
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  have key := mateEquiv_rightDerivedLowerShriekBaseChangeMap_of_isProper Λ sq
  have hmain := Adjunction.conjugateEquiv_baseChange_app_comp_counit
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ)
    (rightDerivedUpperShriekAdjunction Λ c) (rightDerivedUpperShriekAdjunction Λ d)
    (rightDerivedUpperShriekAdjunction Λ ι) (rightDerivedUpperShriekAdjunction Λ Δ)
    (rightDerivedLowerShriekSquareIso Λ sq.w) (rightDerivedLowerShriekBaseChangeMap Λ sq)
    (key.trans (by simp [rightDerivedLowerShriekSquareIso])) _ rfl M
  rw [show rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq = conjugateEquiv
      ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι).comp
        (rightDerivedUpperShriekAdjunction Λ d))
      ((rightDerivedUpperShriekAdjunction Λ c).comp
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) Δ))
      (rightDerivedLowerShriekBaseChangeMap Λ sq) from rfl]
  exact hmain

end AlgebraicGeometry.Etale
