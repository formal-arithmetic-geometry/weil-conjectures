/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Triangulated.BoundaryComparison
public import WeilConjectures.SixFunctors.Etale.Derived.AdjunctionShift
public import WeilConjectures.SixFunctors.Etale.Derived.Localization
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeShift

/-!
# The supported localization boundary through the open–closed triangle

Let `i : Z ⟶ X` be a closed immersion with complementary open immersion `j : U ⟶ X`. For
`M, L ∈ D(X_ét, Λ)` compare the open–closed triangle

```
  j_! j^* M ⟶ M ⟶ Ri_* i^* M --w--> (j_! j^* M)[1]
```

with the supported localization triangle

```
  Ri_! Ri^! L --ε--> L --η--> Rj_* Lj^* L --δ--> (Ri_! Ri^! L)[1].
```

Given `a : M ⟶ Rj_* Lj^* L` and `a' : j_! j^* M ⟶ L` compatible with the first maps, every
`c : Ri_* i^* M ⟶ (Ri_! Ri^! L)[1]` with `(M ⟶ Ri_* i^* M) ≫ c = a ≫ δ` forgets supports to
`-(w ≫ a'[1])` (`AlgebraicGeometry.Etale.comp_shift_counit_eq_neg_of_supportedLocalization`).
This identifies the boundary of the supported localization triangle with the extension class of
the open–closed triangle, up to the sign `-1`. The boundary of `L[1]` is the negative of the
shifted boundary of `L` (`AlgebraicGeometry.Etale.supportedLocalizationBoundary_shift_one`).

## Main statements

- `AlgebraicGeometry.Etale.subsingleton_hom_openImmersionLowerShriek_rightDerivedLowerShriek`
- `AlgebraicGeometry.Etale.comp_shift_counit_eq_neg_of_supportedLocalization`
- `AlgebraicGeometry.Etale.supportedLocalizationBoundary_shift_one`
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {U Z X : Scheme.{u}}

omit [Finite Λ] in
/-- **No maps from the open side to the closed side.** Let `i : Z ⟶ X` be compactifiable and
`j : U ⟶ X` an open immersion, with disjoint ranges. Then `Hom((j_! K)[n], (Ri_! B)[n]) = 0`. -/
theorem subsingleton_hom_openImmersionLowerShriek_rightDerivedLowerShriek (i : Z ⟶ X)
    [HasCompactification i] (j : U ⟶ X) [IsOpenImmersion j]
    (hij : Disjoint (Set.range i.base) (Set.range j.base))
    (K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (B : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) (n : ℤ) :
    Subsingleton (((D((j)_!open[ModuleCat.{u + 1} Λ])).obj K)⟦n⟧ ⟶
      ((R(i)_![ModuleCat.{u + 1} Λ]).obj B)⟦n⟧) := by
  refine ⟨fun k k' ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (shiftFunctor _ n).map_surjective k
  obtain ⟨k', rfl⟩ := (shiftFunctor _ n).map_surjective k'
  congr 1
  exact ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).homEquiv
    _ _).injective ((isZero_upperStar_rightDerivedLowerShriek _ i j hij B).eq_of_tgt _ _)

/-- **The supported localization boundary through the open–closed triangle.** Let
`j_! j^* M ⟶ M ⟶ Ri_* i^* M --w--> (j_! j^* M)[1]` be the open–closed triangle of `M` and let
`a : M ⟶ Rj_* Lj^* L`, `a' : j_! j^* M ⟶ L` be compatible with the first maps, through the
unit `η : L ⟶ Rj_* Lj^* L`. If `c : Ri_* i^* M ⟶ (Ri_! Ri^! L)[1]` satisfies
`(M ⟶ Ri_* i^* M) ≫ c = a ≫ δ` for the supported localization boundary `δ`, then
`c ≫ ε[1] = -(w ≫ a'[1])`, where `ε : Ri_! Ri^! L ⟶ L` is the counit. -/
theorem comp_shift_counit_eq_neg_of_supportedLocalization (i : Z ⟶ X) (j : U ⟶ X)
    [IsClosedImmersion i] [HasCompactification i] [IsOpenImmersion j]
    (hij : Set.range i.base = (Set.range j.base)ᶜ)
    {M L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {w : (R((i)_*[ModuleCat.{u + 1} Λ])).obj ((D((i)^*[ModuleCat.{u + 1} Λ])).obj M) ⟶
      ((D((j)_!open[ModuleCat.{u + 1} Λ])).obj ((D((j)^*[ModuleCat.{u + 1} Λ])).obj M))⟦(1 : ℤ)⟧}
    (hw : Triangle.mk
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app M)
      ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app M) w ∈
        distTriang _)
    (a' : (D((j)_!open[ModuleCat.{u + 1} Λ])).obj ((D((j)^*[ModuleCat.{u + 1} Λ])).obj M) ⟶ L)
    (a : M ⟶ (R((j)_*[ModuleCat.{u + 1} Λ])).obj ((L((j)^*[ModuleCat.{u + 1} Λ])).obj L))
    (ha : (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        M ≫ a = a' ≫ (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app L)
    (c : (R((i)_*[ModuleCat.{u + 1} Λ])).obj ((D((i)^*[ModuleCat.{u + 1} Λ])).obj M) ⟶
      ((R(i)_![ModuleCat.{u + 1} Λ]).obj ((R(i)^![Λ]).obj L))⟦(1 : ℤ)⟧)
    (hc : (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app M ≫ c =
      a ≫ supportedLocalizationBoundary Λ i j hij L) :
    c ≫ ((rightDerivedUpperShriekAdjunction Λ i).counit.app L)⟦(1 : ℤ)⟧' = -(w ≫ a'⟦(1 : ℤ)⟧') :=
  have hd : Disjoint (Set.range i.base) (Set.range j.base) := hij ▸ disjoint_compl_left
  comp_shift_map_eq_neg_of_distTriang hw
    (supportedLocalizationTriangle_mem_distTriang Λ i j hij L) a' a ha
    (fun _ ↦ @Subsingleton.elim _
      (subsingleton_hom_openImmersionLowerShriek_rightDerivedLowerShriek Λ i j hd
        ((D((j)^*[ModuleCat.{u + 1} Λ])).obj M) ((R(i)^![Λ]).obj L) 1) _ _) c hc

/-- **The supported localization boundary of a shift.** The boundary of the supported
localization triangle of `L[1]` is the negative of the shifted boundary of `L`, read through the
shift isomorphisms of `Rj_* Lj^*` and `Ri_! Ri^!`. -/
theorem supportedLocalizationBoundary_shift_one (i : Z ⟶ X) (j : U ⟶ X)
    [IsClosedImmersion i] [HasCompactification i] [IsOpenImmersion j]
    (hij : Set.range i.base = (Set.range j.base)ᶜ)
    (L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    supportedLocalizationBoundary Λ i j hij (L⟦(1 : ℤ)⟧) =
      -((((L((j)^*[ModuleCat.{u + 1} Λ])) ⋙ R((j)_*[ModuleCat.{u + 1} Λ])).commShiftIso
          (1 : ℤ)).hom.app L ≫ (supportedLocalizationBoundary Λ i j hij L)⟦(1 : ℤ)⟧' ≫
        ((((R(i)^![Λ]) ⋙ R(i)_![ModuleCat.{u + 1} Λ]).commShiftIso (1 : ℤ)).inv.app
          L)⟦(1 : ℤ)⟧') := by
  refine (existsUnique_distTriang_supportedLocalization Λ i j hij _).unique
    (supportedLocalizationTriangle_mem_distTriang Λ i j hij _) ?_
  refine isomorphic_distinguished _ (Triangle.shift_distinguished _
    (supportedLocalizationTriangle_mem_distTriang Λ i j hij L) 1) _ ?_
  refine Triangle.isoMk _ _ ((((R(i)^![Λ]) ⋙ R(i)_![ModuleCat.{u + 1} Λ]).commShiftIso
      (1 : ℤ)).app L) ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
    ((((L((j)^*[ModuleCat.{u + 1} Λ])) ⋙ R((j)_*[ModuleCat.{u + 1} Λ])).commShiftIso
      (1 : ℤ)).app L) ?_ ?_ ?_
  · simp [Triangle.shiftFunctor]
  · simp [Triangle.shiftFunctor]
  · simp [Triangle.shiftFunctor]

end AlgebraicGeometry.Etale
