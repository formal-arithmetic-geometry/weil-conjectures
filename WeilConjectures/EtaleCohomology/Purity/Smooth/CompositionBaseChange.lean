/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalBaseChange
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Trace

/-!
# Base change coherences for the composition of smooth morphisms

This file collects two compatibilities of the exceptional base change
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekBaseChangeMap`) used to compare the canonical
orientation of a composite `f ≫ g` with those of `f` and `g`:

* `AlgebraicGeometry.Etale.rightDerivedUpperShriekCompIsoOfLowerShriek_baseChange`: for two
  vertically stacked cartesian squares, the exceptional base change of the pasted square is the
  pasting of the exceptional base changes, through the composition isomorphisms
  `Rg^! ⋙ Rf^! ≅ R(f ≫ g)^!`
  (`AlgebraicGeometry.Etale.rightDerivedUpperShriekCompIsoOfLowerShriek`).
* `AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_baseChange`: for
  a smooth `g : V ⟶ B` with a section `s` and a base change `g'`, `s'` of both, the composition
  isomorphisms `Rs^! ω_g ≅ Λ_B` and `Rs'^! ω_{g'} ≅ Λ_{B'}`
  (`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`) are compatible
  with the exceptional base change. This is the hypothesis `hε` of
  `AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection_baseChange`; it generalizes
  `rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_diagonal_baseChange`.
  It is specialized to the section `(𝟙, f) : X ⟶ X ×_Z Y` of the first projection, the base
  change of the diagonal of `g : Y ⟶ Z` along `f : X ⟶ Y`
  (`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_graph_baseChange`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme IsoSquare

section Paste

/-- **The exceptional base change of a vertical pasting**: for two stacked cartesian squares
`sqf`, `sqg` and their pasting `sqgf`, the exceptional base change of `sqgf` is the pasting of
those of `sqf` and `sqg`, through the composition isomorphisms `Rg^! ⋙ Rf^! ≅ R(f ≫ g)^!`
conjugate to `AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso`. -/
theorem rightDerivedUpperShriekCompIsoOfLowerShriek_baseChange (Λ : Type (u + 1)) [CommRing Λ]
    [Finite Λ] [HasTateTwist Λ] {X X' Y Y' Z Z' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Y ⟶ Z} {g' : Y' ⟶ Z'} {vX : X' ⟶ X} {vY : Y' ⟶ Y} {vZ : Z' ⟶ Z}
    [QuasiCompact f] [QuasiCompact (f ≫ g)] [QuasiCompact f'] [QuasiCompact g']
    [QuasiCompact (f' ≫ g')]
    [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]
    [HasCompactification f'] [HasCompactification g'] [HasCompactification (f' ≫ g')]
    (sqf : IsPullback vX f' f vY) (sqg : IsPullback vY g' g vZ)
    (sqgf : IsPullback vX (f' ≫ g') (f ≫ g) vZ)
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((vX)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
          (rightDerivedLowerShriekCompIso Λ f g)).hom.app K) ≫
      (rightDerivedUpperShriekBaseChangeMap Λ sqgf).app K =
    (rightDerivedUpperShriekBaseChangeMap Λ sqf).app ((R(g)^![Λ]).obj K) ≫
      (R(f')^![Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sqg).app K) ≫
      (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f' g'
        (rightDerivedLowerShriekCompIso Λ f' g')).hom.app
        ((L((vZ)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sqf
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sqg
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sqgf
  have key := Adjunction.mateEquiv_inv_comp_conjugate (rightDerivedUpperShriekAdjunction Λ f)
    (rightDerivedUpperShriekAdjunction Λ g) (rightDerivedUpperShriekAdjunction Λ (f ≫ g))
    (rightDerivedUpperShriekAdjunction Λ f') (rightDerivedUpperShriekAdjunction Λ g')
    (rightDerivedUpperShriekAdjunction Λ (f' ≫ g')) _ _ _ _ _
    (exchangeCompCompatible_of_paste_vert (Λ := Λ) sqf sqg sqgf) K
  rw [← cancel_epi ((L((vX)^*[ModuleCat.{u + 1} Λ])).map
    ((rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
      (rightDerivedLowerShriekCompIso Λ f g)).inv.app K)), ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  unfold rightDerivedUpperShriekCompIsoOfLowerShriek rightDerivedUpperShriekBaseChangeMap
  rw [reassoc_of% key, Iso.inv_hom_id_app, Category.comp_id]

end Paste

section Section

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- **Vertical pasting of `Ex_!` along `s ≫ g = 𝟙`**: for a cartesian square `sqV` of `g` and a
section `s` of `g` with base change `s'`, the compactly supported base change maps of the squares
of `s`, `g` and `𝟙 = s ≫ g` are compatible with the composition isomorphisms. -/
theorem exchangeCompCompatible_section_baseChange {V B V' B' : Scheme.{u}} {eV : V' ⟶ V}
    {g' : V' ⟶ B'} {g : V ⟶ B} {eB : B' ⟶ B} (sqV : IsPullback eV g' g eB) {s : B ⟶ V}
    {s' : B' ⟶ V'} (hs : s ≫ g = 𝟙 B) (hs' : s' ≫ g' = 𝟙 B') (hsq : IsPullback eB s' s eV)
    [HasCompactification g] [HasCompactification g'] [HasCompactification s]
    [HasCompactification s'] [QuasiCompact s] [QuasiCompact s'] [QuasiCompact g'] :
    Adjunction.ExchangeCompCompatible (rightDerivedLowerShriekBaseChangeMap Λ hsq)
      (rightDerivedLowerShriekBaseChangeMap Λ sqV)
      (rightDerivedLowerShriekBaseChangeMap Λ (IsPullback.id_vert eB))
      (rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 B) hs)
      (rightDerivedLowerShriekCompIsoOfEq Λ s' g' (𝟙 B') hs') := by
  refine exchangeCompCompatible_of_eq hs hs' _ _ (IsPullback.id_vert eB)
    (by simpa only [hs, hs'] using IsPullback.id_vert eB) ?_
  have : HasCompactification (s ≫ g) := HasCompactification.of_eq hs.symm
  have : HasCompactification (s' ≫ g') := HasCompactification.of_eq hs'.symm
  have : QuasiCompact (s ≫ g) := by
    rw [hs]
    infer_instance
  have : QuasiCompact (s' ≫ g') := by
    rw [hs']
    infer_instance
  exact exchangeCompCompatible_of_paste_vert _ _ _

-- the ascription compares `dualizingComplex` with `R^!` of `constantComplex` (deep, fast)
set_option maxRecDepth 20000 in
/-- The pasting of the exceptional base changes along `s ≫ g = 𝟙` at the unit, through the
conjugates of the composition isomorphisms. -/
lemma mate_paste_unit_section {V B V' B' : Scheme.{u}} {eV : V' ⟶ V}
    {g' : V' ⟶ B'} {g : V ⟶ B} {eB : B' ⟶ B} (sqV : IsPullback eV g' g eB) {s : B ⟶ V}
    {s' : B' ⟶ V'} (hs : s ≫ g = 𝟙 B) (hs' : s' ≫ g' = 𝟙 B') (hsq : IsPullback eB s' s eV)
    [HasCompactification g] [HasCompactification g'] [HasCompactification s]
    [HasCompactification s'] [QuasiCompact s] [QuasiCompact s'] [QuasiCompact g'] :
    (L((eB)^*[ModuleCat.{u + 1} Λ])).map
        ((conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ s).comp
          (rightDerivedUpperShriekAdjunction Λ g)) (rightDerivedUpperShriekAdjunction Λ (𝟙 B))
          (rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 B) hs)).inv.app (constantComplex Λ B)) ≫
      (rightDerivedUpperShriekBaseChangeMap Λ hsq).app (dualizingComplex Λ g) ≫
      (R(s')^![Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sqV).app (constantComplex Λ B)) =
      (rightDerivedUpperShriekBaseChangeMap Λ (IsPullback.id_vert eB)).app (constantComplex Λ B) ≫
        (conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ s').comp
          (rightDerivedUpperShriekAdjunction Λ g')) (rightDerivedUpperShriekAdjunction Λ (𝟙 B'))
          (rightDerivedLowerShriekCompIsoOfEq Λ s' g' (𝟙 B') hs')).inv.app
          ((L((eB)^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ B)) :=
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ hsq
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sqV
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ (IsPullback.id_vert eB)
  Adjunction.mateEquiv_inv_comp_conjugate _ _ _ _ _ _ _ _ _ _ _
    (exchangeCompCompatible_section_baseChange Λ sqV hs hs' hsq) (constantComplex Λ B)

-- the ascriptions compare `constantComplex` with the tensor unit (deep, fast)
set_option maxRecDepth 20000 in
/-- The exceptional base change of the dualizing complexes
`AlgebraicGeometry.Etale.dualizingComplexBaseChangeIso`, through
`AlgebraicGeometry.Etale.rightDerivedUpperShriekBaseChangeMap`. -/
lemma dualizingComplexBaseChangeIso_hom_eq {V B V' B' : Scheme.{u}} {eV : V' ⟶ V}
    {g' : V' ⟶ B'} {g : V ⟶ B} {eB : B' ⟶ B} (sqV : IsPullback eV g' g eB) (c : ℕ)
    [SmoothOfRelativeDimension c g] [SmoothOfRelativeDimension c g'] [HasCompactification g]
    [HasCompactification g'] [HasInvertibleExponent Λ V] [HasInvertibleExponent Λ V']
    [QuasiSeparatedSpace B] [QuasiSeparatedSpace B'] [QuasiCompact g] [QuasiCompact g'] :
    (dualizingComplexBaseChangeIso Λ sqV c).hom =
      (rightDerivedUpperShriekBaseChangeMap Λ sqV).app (constantComplex Λ B) ≫
        (R(g')^![Λ]).map (leftDerivedUpperStarConstantComplexIso Λ eB).hom := by
  rw [dualizingComplexBaseChangeIso, asIso_hom, upperShriekBaseChangeMap_eq,
    leftDerivedUpperStarConstantComplexIso_hom]

/-- **The composition isomorphisms `Rs^! ω_g ≅ Λ_B` of a section are compatible with base
change** (`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`), through
the exceptional base change and the identification `vω : LeV^* ω_g ≅ ω_{g'}` of
`AlgebraicGeometry.Etale.dualizingComplexBaseChangeIso`:
```
LeB^* Rs^! ω_g ───────────LeB^* ε───────────▶ LeB^* Λ_B
         β │                                      │ ≅
           ▼                                      ▼
Rs'^! LeV^* ω_g ──Rs'^! vω──▶ Rs'^! ω_{g'} ──ε'──▶ Λ_{B'}
```
This is the hypothesis `hε` of
`AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection_baseChange`. -/
theorem rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_baseChange {V B V' B' : Scheme.{u}}
    {eV : V' ⟶ V} {g' : V' ⟶ B'} {g : V ⟶ B} {eB : B' ⟶ B} (sqV : IsPullback eV g' g eB)
    (c : ℕ) [SmoothOfRelativeDimension c g] [SmoothOfRelativeDimension c g']
    [HasCompactification g] [HasCompactification g'] [HasInvertibleExponent Λ V]
    [HasInvertibleExponent Λ V'] [QuasiSeparatedSpace B] [QuasiSeparatedSpace B']
    [QuasiCompact g] [QuasiCompact g'] {s : B ⟶ V} {s' : B' ⟶ V'} (hs : s ≫ g = 𝟙 B)
    (hs' : s' ≫ g' = 𝟙 B') (hsq : IsPullback eB s' s eV) [HasCompactification s]
    [HasCompactification s'] [QuasiCompact s] [QuasiCompact s'] :
    (L((eB)^*[ModuleCat.{u + 1} Λ])).map
          (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g s hs).hom ≫
        (leftDerivedUpperStarConstantComplexIso Λ eB).hom =
      ((rightDerivedUpperShriekBaseChangeMap Λ hsq).app (dualizingComplex Λ g) ≫
          (R(s')^![Λ]).map (dualizingComplexBaseChangeIso Λ sqV c).hom) ≫
        (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g' s' hs').hom := by
  have key := mate_paste_unit_section Λ sqV hs hs' hsq
  have key' : (rightDerivedUpperShriekBaseChangeMap Λ hsq).app (dualizingComplex Λ g) ≫
      (R(s')^![Λ]).map
        ((rightDerivedUpperShriekBaseChangeMap Λ sqV).app (constantComplex Λ B)) =
      (L((eB)^*[ModuleCat.{u + 1} Λ])).map
          ((conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ s).comp
            (rightDerivedUpperShriekAdjunction Λ g)) (rightDerivedUpperShriekAdjunction Λ (𝟙 B))
            (rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 B) hs)).hom.app
              (constantComplex Λ B)) ≫
        (rightDerivedUpperShriekBaseChangeMap Λ (IsPullback.id_vert eB)).app
          (constantComplex Λ B) ≫
        (conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ s').comp
          (rightDerivedUpperShriekAdjunction Λ g')) (rightDerivedUpperShriekAdjunction Λ (𝟙 B'))
          (rightDerivedLowerShriekCompIsoOfEq Λ s' g' (𝟙 B') hs')).inv.app
          ((L((eB)^*[ModuleCat.{u + 1} Λ])).obj (constantComplex Λ B)) := by
    rw [← key, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hnat := (conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ s').comp
      (rightDerivedUpperShriekAdjunction Λ g')) (rightDerivedUpperShriekAdjunction Λ (𝟙 B'))
      (rightDerivedLowerShriekCompIsoOfEq Λ s' g' (𝟙 B') hs')).inv.naturality
    (leftDerivedUpperStarConstantComplexIso Λ eB).hom
  simp only [Functor.comp_map] at hnat
  have hid := (rightDerivedUpperShriekIdIso Λ B').hom.naturality
    (leftDerivedUpperStarConstantComplexIso Λ eB).hom
  simp only [Functor.id_map] at hid
  rw [dualizingComplexBaseChangeIso_hom_eq, compEqId_eq, compEqId_eq]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% key', ← reassoc_of% hnat, Iso.inv_hom_id_app_assoc, hid,
    reassoc_of% (rightDerivedUpperShriekBaseChangeMap_id_app_comp Λ eB (IsPullback.id_vert eB)
      (constantComplex Λ B))]

end Section

section Graph

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The base change `X ×_Z Y ⟶ Y ×_Z Y` along `f : X ⟶ Y` of the first projection. -/
lemma isPullback_pullbackMap_fst :
    IsPullback (pullback.map (f ≫ g) g g g f (𝟙 Y) (𝟙 Z) (by simp) (by simp))
      (pullback.fst (f ≫ g) g) (pullback.fst g g) f := by
  have S₀ : IsPullback (pullback.snd g g) (pullback.fst g g) g g :=
    (IsPullback.of_hasPullback g g).flip
  refine IsPullback.of_right ?_ (by simp) S₀
  simpa using (IsPullback.of_hasPullback (f ≫ g) g).flip

/-- The graph `(𝟙, f) : X ⟶ X ×_Z Y`, a section of the first projection, is the base change of
the diagonal of `g` along `f`. -/
lemma isPullback_graph_diagonal :
    IsPullback f (pullback.lift (𝟙 X) f (by simp) : X ⟶ pullback (f ≫ g) g)
      (pullback.diagonal g) (pullback.map (f ≫ g) g g g f (𝟙 Y) (𝟙 Z) (by simp) (by simp)) :=
  IsPullback.of_bot
    (by simpa only [pullback.lift_fst, pullback.diagonal_fst] using IsPullback.id_vert f)
    (by ext <;> simp) (isPullback_pullbackMap_fst f g)

/-- The graph `(𝟙, f) : X ⟶ X ×_Z Y` of `f` over a separated `g` is a closed immersion, as the base
change of the diagonal of `g`. -/
instance isClosedImmersion_graph [IsSeparated g] :
    IsClosedImmersion (pullback.lift (𝟙 X) f (by simp) : X ⟶ pullback (f ≫ g) g) :=
  MorphismProperty.of_isPullback (isPullback_graph_diagonal f g) inferInstance

/-- **The composition isomorphisms `Rs^! ω_{p₁} ≅ Λ` are compatible with the base change of the
diagonal of `g : Y ⟶ Z` along `f : X ⟶ Y`**: the graph `(𝟙, f) : X ⟶ X ×_Z Y`, a section of the
first projection, is the base change of the diagonal `Y ⟶ Y ×_Z Y` along `f`
(`AlgebraicGeometry.Etale.isPullback_graph_diagonal`), so that
`AlgebraicGeometry.Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_baseChange` applies.
This is the hypothesis `hε` of
`AlgebraicGeometry.Etale.sectionInvariantTwistShiftIsoOfSection_baseChange` for this square. -/
theorem rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_graph_baseChange
    (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] (c : ℕ) [SmoothOfRelativeDimension c g]
    [HasCompactification g] [IsSeparated g] [QuasiCompact g]
    [HasInvertibleExponent Λ (pullback g g)] [HasInvertibleExponent Λ (pullback (f ≫ g) g)]
    [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] :
    (L((f)^*[ModuleCat.{u + 1} Λ])).map
          (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (pullback.fst g g)
            (pullback.diagonal g) (pullback.diagonal_fst g)).hom ≫
        (leftDerivedUpperStarConstantComplexIso Λ f).hom =
      ((rightDerivedUpperShriekBaseChangeMap Λ (isPullback_graph_diagonal f g)).app
          (dualizingComplex Λ (pullback.fst g g)) ≫
          (R(pullback.lift (f := f ≫ g) (g := g) (𝟙 X) f (by simp))^![Λ]).map
            (dualizingComplexBaseChangeIso Λ (isPullback_pullbackMap_fst f g) c).hom) ≫
        (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (pullback.fst (f ≫ g) g)
          (pullback.lift (𝟙 X) f (by simp)) (pullback.lift_fst _ _ _)).hom :=
  rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_baseChange Λ
    (isPullback_pullbackMap_fst f g) c (pullback.diagonal_fst g) (pullback.lift_fst _ _ _)
    (isPullback_graph_diagonal f g)

end Graph

end AlgebraicGeometry.Etale
