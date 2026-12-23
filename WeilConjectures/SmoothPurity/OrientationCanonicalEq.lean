/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.Defs
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalCompatible
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalUnique

/-!
# The smooth orientation is the canonical orientation

For `f : X ⟶ Y` smooth of pure relative dimension `d`, an invertible canonical orientation
`ℚ̄_ℓ,X(d)[2d] ⟶ Rf^! ℚ̄_ℓ,Y` exists (`exists_isIso_isCanonicalSmoothOrientation`) and is unique
(`eq_of_isCanonicalSmoothOrientation`). Hence:

- `smoothOrientationOfSmooth_eq_iff`: a morphism is the canonical orientation if and only if it is
  `smoothOrientationOfSmooth`; in particular `smoothOrientationOfSmooth` is always canonical
  (`isCanonicalSmoothOrientation_smoothOrientationOfSmooth'`).
- `smoothOrientation_eq_smoothOrientationOfSmooth_comp`: for the chosen image factorization
  `f = g ≫ ι` (`smoothImageFactor`), with `g` not an open immersion in relative dimension zero,
  the orientation `smoothOrientation` of `f` is the canonical orientation of `g` transported along
  `Rg^! ℚ̄_ℓ ≅ Rf^! ℚ̄_ℓ`; equivalently, it is any canonical orientation of `g` transported in
  this way (`smoothOrientation_eq_of_isCanonicalSmoothOrientation`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]

/-- A canonical orientation is `smoothOrientationOfSmooth`. -/
theorem IsCanonicalSmoothOrientation.eq_smoothOrientationOfSmooth
    {φ : boundedConstructibleTateTwist ℓ X d (2 * d) ⟶
      (boundedConstructibleUpperShriek ℓ f).obj
        (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧))}
    (hφ : IsCanonicalSmoothOrientation ℓ f d φ) : φ = smoothOrientationOfSmooth ℓ f d :=
  eq_of_isCanonicalSmoothOrientation ℓ f d hφ
    (isCanonicalSmoothOrientation_smoothOrientationOfSmooth ℓ f d
      (exists_isIso_isCanonicalSmoothOrientation ℓ f d))

/-- The orientation `smoothOrientationOfSmooth` is the canonical orientation. -/
theorem isCanonicalSmoothOrientation_smoothOrientationOfSmooth' :
    IsCanonicalSmoothOrientation ℓ f d (smoothOrientationOfSmooth ℓ f d) :=
  isCanonicalSmoothOrientation_smoothOrientationOfSmooth ℓ f d
    (exists_isIso_isCanonicalSmoothOrientation ℓ f d)

/-- A morphism `ℚ̄_ℓ,X(d)[2d] ⟶ Rf^! ℚ̄_ℓ,Y` is `smoothOrientationOfSmooth` if and only if it is
the canonical orientation. -/
theorem smoothOrientationOfSmooth_eq_iff
    (φ : boundedConstructibleTateTwist ℓ X d (2 * d) ⟶
      (boundedConstructibleUpperShriek ℓ f).obj
        (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧))) :
    smoothOrientationOfSmooth ℓ f d = φ ↔ IsCanonicalSmoothOrientation ℓ f d φ :=
  ⟨fun h ↦ h ▸ isCanonicalSmoothOrientation_smoothOrientationOfSmooth' ℓ f d,
    fun h ↦ h.eq_smoothOrientationOfSmooth.symm⟩

/-- Unless `f` is an open immersion in relative dimension zero, `smoothOrientationBase` is the
canonical orientation `smoothOrientationOfSmooth`. -/
theorem smoothOrientationBase_eq_smoothOrientationOfSmooth
    (h : ¬(d = 0 ∧ IsOpenImmersion f.left)) :
    smoothOrientationBase ℓ f d = smoothOrientationOfSmooth ℓ f d := by
  rw [smoothOrientationBase, dite_eq_right h]

omit [SmoothOfRelativeDimension d f.left] in
/-- **The orientation of `f` is the canonical orientation of its surjective factor**: for the
chosen image factorization `f = g ≫ ι` (`smoothImageFactor`), with `g` not an open immersion in
relative dimension zero, `smoothOrientation` is the canonical orientation
`smoothOrientationOfSmooth` of `g` followed by `Rg^! ℚ̄_ℓ ≅ R(g ≫ ι)^! ℚ̄_ℓ = Rf^! ℚ̄_ℓ`
(`boundedConstructibleUpperShriekUnitCompIso_padicAlgCl`). -/
theorem smoothOrientation_eq_smoothOrientationOfSmooth_comp {U : Over (Spec (.of k))}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom] (g : X ⟶ U)
    [SmoothOfRelativeDimension d g.left] (ι : U ⟶ Y) [IsOpenImmersion ι.left] (h : g ≫ ι = f)
    (e : smoothImageFactor f d = ⟨U, g⟩) (hp : IsSmoothImageFactor f d ⟨U, g⟩)
    (hg : ¬(d = 0 ∧ IsOpenImmersion g.left)) :
    smoothOrientation ℓ f d = smoothOrientationOfSmooth ℓ g d ≫
      (boundedConstructibleUpperShriekUnitCompIso_padicAlgCl ℓ g ι).inv ≫ eqToHom (by rw [h]) := by
  rw [smoothOrientation_eq_smoothOrientationOfFactor ℓ f d g ι h e hp, smoothOrientationOfFactor,
    smoothOrientationBase_eq_smoothOrientationOfSmooth ℓ g d hg]

omit [SmoothOfRelativeDimension d f.left] in
/-- **Characterisation of the orientation by the canonical orientation**: for the chosen image
factorization `f = g ≫ ι` (`smoothImageFactor`), with `g` not an open immersion in relative
dimension zero, and any canonical orientation `φ` of `g` (`IsCanonicalSmoothOrientation`),
`smoothOrientation` is `φ` followed by `Rg^! ℚ̄_ℓ ≅ R(g ≫ ι)^! ℚ̄_ℓ = Rf^! ℚ̄_ℓ`. -/
theorem smoothOrientation_eq_of_isCanonicalSmoothOrientation {U : Over (Spec (.of k))}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom] (g : X ⟶ U)
    [SmoothOfRelativeDimension d g.left] (ι : U ⟶ Y) [IsOpenImmersion ι.left] (h : g ≫ ι = f)
    (e : smoothImageFactor f d = ⟨U, g⟩) (hp : IsSmoothImageFactor f d ⟨U, g⟩)
    (hg : ¬(d = 0 ∧ IsOpenImmersion g.left))
    {φ : boundedConstructibleTateTwist ℓ X d (2 * d) ⟶
      (boundedConstructibleUpperShriek ℓ g).obj
        (𝟙_ (Dᵇc(U.left)⟦Profinite.padicAlgClRingObj ℓ⟧))}
    (hφ : IsCanonicalSmoothOrientation ℓ g d φ) :
    smoothOrientation ℓ f d = φ ≫
      (boundedConstructibleUpperShriekUnitCompIso_padicAlgCl ℓ g ι).inv ≫ eqToHom (by rw [h]) := by
  rw [smoothOrientation_eq_smoothOrientationOfSmooth_comp ℓ f d g ι h e hp hg,
    hφ.eq_smoothOrientationOfSmooth]

end AlgebraicGeometry.ProEtale.CondensedRing
