/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.CanonicalPurityComposition
public import WeilConjectures.EtaleCohomology.Purity.Smooth.CanonicalPurityIso
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationCoefficients

/-!
# The purity isomorphism oriented by the standard cycle class

The canonical orientation `θ_f : ω_f ≅ Λ_X(d)[2d]`
(`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso`) of a smooth morphism `f : X ⟶ Y` of
pure relative dimension `d` is built from the frame classes `∂κ(f₁) ∪ ⋯ ∪ ∂κ(f_d)` of the
diagonal, products of Kummer boundaries. A Kummer boundary `∂κ(t)` forgets supports to
`-c₁(𝒪(V(t)))`, so this frame class is `(-1)^d` times the standard cycle class of the diagonal.
The *standard orientation* is the orientation by the standard cycle class,

`θ^std_f = (-1)^d • θ_f`,

and the *standard purity isomorphism* is the purity isomorphism it defines,

`γ^std_f = (-1)^d • γ_f : Lf^*(-)(d)[2d] ≅ Rf^!`,

where `γ_f` is the canonical purity isomorphism
(`AlgebraicGeometry.Etale.canonicalSmoothPurityIso`). With the standard orientation the smooth
trace of the affine line is the trace map `Tr_p` built from the standard trace of the
projective line (`AlgebraicGeometry.Etale.affineLineTrace`), whereas the canonical one gives
`-Tr_p`.

The standard purity isomorphism inherits the compatibilities of the canonical one: with base
change, with composition (the signs `(-1)^d` and `(-1)^e` multiply to `(-1)^(d + e)`) and with
change of coefficients.

## Main definitions

- `AlgebraicGeometry.Etale.standardDualizingComplexTwistShiftIso`: the standard orientation
  `θ^std_f : ω_f ≅ Λ_X(d)[2d]`.
- `AlgebraicGeometry.Etale.standardSmoothPurityIso`: the standard purity isomorphism
  `γ^std_f : Lf^*(-)(d)[2d] ≅ Rf^!`.

## Main statements

- `AlgebraicGeometry.Etale.standardSmoothPurityIso_hom_app_baseChange`: compatibility with base
  change.
- `AlgebraicGeometry.Etale.standardSmoothPurityIso_hom_app_comp`: compatibility with
  composition.
- `AlgebraicGeometry.Etale.SupportedCoefficientChange.map_standardDualizingComplexTwistShiftIso`:
  compatibility of the standard orientation with change of coefficients.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

-- The instances of `WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientation`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

instance additive_twistShift (Λ : Type (u + 1)) [CommRing Λ] [HasTateTwist Λ] (X : Scheme.{u})
    (m : ℤ) : (twistShift Λ X m).Additive :=
  have : (tateTwist Λ X m).Additive :=
    inferInstanceAs ((derivedTensor (ModuleCat.{u + 1} Λ) X).flip.obj (tateObject Λ X m)).Additive
  inferInstanceAs (tateTwist Λ X m ⋙ shiftFunctor _ (2 * m)).Additive

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [HasKummerClass Λ]
  [HasKummerClass.IsNormalized Λ]

section Definition

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f] [IsSeparated f]
  [HasCompactification f] [HasInvertibleExponent Λ X] {k : Type u} [Field k]
  (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]

/-- The *standard orientation* `θ^std_f = (-1)^d • θ_f : ω_f ≅ Λ_X(d)[2d]` of a smooth morphism
of pure relative dimension `d`: the orientation by the standard cycle class of the diagonal,
which is `(-1)^d` times the frame class of Kummer boundaries defining the canonical orientation
`θ_f` (`AlgebraicGeometry.Etale.dualizingComplexTwistShiftIso`). -/
noncomputable def standardDualizingComplexTwistShiftIso :
    dualizingComplex Λ f ≅ (twistShift Λ X d).obj (constantComplex Λ X) :=
  ((-1 : ℤˣ) ^ d) • dualizingComplexTwistShiftIso Λ f d aY

@[simp]
lemma standardDualizingComplexTwistShiftIso_hom :
    (standardDualizingComplexTwistShiftIso Λ f d aY).hom =
      ((-1 : ℤˣ) ^ d) • (dualizingComplexTwistShiftIso Λ f d aY).hom :=
  rfl

@[simp]
lemma standardDualizingComplexTwistShiftIso_inv :
    (standardDualizingComplexTwistShiftIso Λ f d aY).inv =
      ((-1 : ℤˣ) ^ d) • (dualizingComplexTwistShiftIso Λ f d aY).inv := by
  simp [standardDualizingComplexTwistShiftIso, ← inv_pow]

/-- **The standard purity isomorphism** `γ^std_f = (-1)^d • γ_f : Lf^*(-)(d)[2d] ≅ Rf^!` of a
smooth separated morphism of pure relative dimension `d`, finite coefficients: the purity
isomorphism oriented by the standard cycle class, `(-1)^d` times the canonical purity
isomorphism `γ_f` (`AlgebraicGeometry.Etale.canonicalSmoothPurityIso`). -/
noncomputable def standardSmoothPurityIso :
    L((f)^*[ModuleCat.{u + 1} Λ]) ⋙ twistShift Λ X d ≅ R(f)^![Λ] :=
  ((-1 : ℤˣ) ^ d) • canonicalSmoothPurityIso Λ f d aY

lemma standardSmoothPurityIso_hom_app
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (standardSmoothPurityIso Λ f d aY).hom.app K =
      ((-1 : ℤˣ) ^ d) • canonicalSmoothPurityMap Λ f d aY K := by
  simp only [standardSmoothPurityIso, Preadditive.smul_iso_hom, Units.smul_def, NatTrans.app_zsmul,
    canonicalSmoothPurityIso_hom_app]

/-- The standard purity isomorphism is the purity map of the standard orientation:
`Lf^* K(d)[2d] ≅ Lf^* K ⊗ᴸ Λ_X(d)[2d] ≅ Lf^* K ⊗ᴸ ω_f ≅ ω_f ⊗ᴸ Lf^* K ⟶ Rf^! K`, through
`(θ^std_f)⁻¹` (`AlgebraicGeometry.Etale.standardDualizingComplexTwistShiftIso`). -/
lemma standardSmoothPurityIso_hom_app_eq
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (standardSmoothPurityIso Λ f d aY).hom.app K =
      (twistShiftObjIso Λ X d _).hom ≫
        ((derivedTensor _ X).obj _).map (standardDualizingComplexTwistShiftIso Λ f d aY).inv ≫
          (derivedTensorBraidingIso _ X _ _).hom ≫ dualizingComplexTensorMap Λ f K := by
  rw [standardSmoothPurityIso_hom_app, standardDualizingComplexTwistShiftIso_inv,
    canonicalSmoothPurityMap, Units.smul_def, Units.smul_def, Functor.map_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]

/-- At `K = Λ_Y`, the standard purity isomorphism is the inverse of the standard orientation,
read through `Lf^* Λ_Y ≅ Λ_X`. -/
lemma standardSmoothPurityIso_hom_app_unit :
    (standardSmoothPurityIso Λ f d aY).hom.app (𝟙_ _) =
      (twistShift Λ X d).map (leftDerivedUpperStarUnitIso _ f).hom ≫
        (standardDualizingComplexTwistShiftIso Λ f d aY).inv := by
  rw [standardSmoothPurityIso_hom_app, canonicalSmoothPurityMap_unit,
    standardDualizingComplexTwistShiftIso_inv, Units.smul_def, Units.smul_def,
    Preadditive.comp_zsmul]

/-- The smooth trace of the standard purity isomorphism is `(-1)^d` times the smooth trace of
the canonical one. -/
lemma smoothPurityTrace_standardSmoothPurityIso
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    smoothPurityTrace Λ d f ((standardSmoothPurityIso Λ f d aY).app K) =
      ((-1 : ℤˣ) ^ d) • smoothPurityTrace Λ d f ((canonicalSmoothPurityIso Λ f d aY).app K) := by
  simp only [smoothPurityTrace, Iso.app_hom, standardSmoothPurityIso_hom_app,
    canonicalSmoothPurityIso_hom_app, Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp]

end Definition

section BaseChange

variable {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
  {f : X ⟶ Y} {g : Y' ⟶ Y} (d : ℕ) [SmoothOfRelativeDimension d f]
  [SmoothOfRelativeDimension d f'] [IsSeparated f] [IsSeparated f'] [HasCompactification f]
  [HasCompactification f'] [QuasiCompact f'] [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ X'] {k k' : Type u} [Field k] [Field k']

/-- **Compatibility of the standard purity isomorphism with base change.** For a cartesian square
`g' ≫ f = f' ≫ g` with `f` and `f'` smooth separated of relative dimension `d`, identify the
sources by `Lg'^* Lf^* ≅ Lf'^* Lg^*`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarTwistShiftBaseChangeIso`) and the targets by the
exceptional base change map (`AlgebraicGeometry.Etale.upperShriekBaseChangeMap`). Then
`g'^* γ^std_f(K) = γ^std_{f'}(g^* K)`. -/
theorem standardSmoothPurityIso_hom_app_baseChange (sq : IsPullback g' f' f g)
    (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]
    (aY' : Y' ⟶ Spec (.of k')) [IsSeparated aY'] [LocallyOfFiniteType aY']
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((g')^*[ModuleCat.{u + 1} Λ])).map ((standardSmoothPurityIso Λ f d aY).hom.app K) ≫
        (upperShriekBaseChangeMap Λ sq).app K =
      (leftDerivedUpperStarTwistShiftBaseChangeIso Λ d f sq.toCommSq K).hom ≫
        (standardSmoothPurityIso Λ f' d aY').hom.app
          ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  rw [standardSmoothPurityIso_hom_app, standardSmoothPurityIso_hom_app, Units.smul_def,
    Units.smul_def, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    canonicalSmoothPurityMap_baseChange Λ d sq aY aY' K]

end BaseChange

section Composition

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
  [SmoothOfRelativeDimension d f] [SmoothOfRelativeDimension e g] [IsSeparated f] [IsSeparated g]
  [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]
  [QuasiCompact (f ≫ g)] [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y]
  {k : Type u} [Field k] (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY]
  (aZ : Z ⟶ Spec (.of k)) [IsSeparated aZ] [LocallyOfFiniteType aZ]

/-- **Compatibility of the standard purity isomorphism with composition**, finite coefficients.
For `K ∈ D(Z_ét, Λ)`,

`γ^std_{f ≫ g}(K) = c_{g,f}⁻¹ ∘ γ^std_f(Rg^! K) ∘ Lf^*(γ^std_g(K))(d)[2d]`

after the identification `L(f ≫ g)^* K(d + e)[2d + 2e] ≅ Lf^*(Lg^* K(e)[2e])(d)[2d]`
(`AlgebraicGeometry.Etale.twistShiftCompIso`), where `c_{g,f}⁻¹ : Rf^! Rg^! ≅ R(f ≫ g)^!` is the
composition isomorphism conjugate to `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!`. The sign `(-1)^(d + e)` of
`γ^std_{f ≫ g}` is the product of the signs `(-1)^d` and `(-1)^e`. -/
theorem standardSmoothPurityIso_hom_app_comp
    (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (standardSmoothPurityIso Λ (f ≫ g) (d + e) aZ).hom.app K =
      (twistShiftCompIso Λ f g d e K).hom ≫
        (twistShift Λ X d).map
          ((L((f)^*[ModuleCat.{u + 1} Λ])).map ((standardSmoothPurityIso Λ g e aZ).hom.app K)) ≫
        (standardSmoothPurityIso Λ f d aY).hom.app ((R(g)^![Λ]).obj K) ≫
        (rightDerivedUpperShriekCompIsoOfLowerShriek Λ f g
          (rightDerivedLowerShriekCompIso Λ f g)).hom.app K := by
  simp only [standardSmoothPurityIso_hom_app, Units.smul_def, Functor.map_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, canonicalSmoothPurityMap_comp Λ f g d e aY aZ K,
    smul_smul, pow_add, Units.val_mul]

end Composition

namespace SupportedCoefficientChange

variable {Λ} {Λ' : Type (u + 1)} [CommRing Λ'] [Finite Λ'] [HasKummerClass Λ']
  [HasKummerClass.IsNormalized Λ'] (Φ : SupportedCoefficientChange Λ Λ')
  [∀ X, (Φ.functor X).Additive]

/-- **The standard orientation `ω_f ≅ Λ_X(d)[2d]` is compatible with the change of
coefficients**, under the hypotheses of
`AlgebraicGeometry.Etale.SupportedCoefficientChange.map_dualizingComplexTwistShiftIso` for the
canonical orientation: the compatibility of the frame classes (`hframe`), of the smooth base
change identifications (`hC`), of the composition isomorphisms (`hε`) and of the section
invariant construction (`hL`). Then
`vω ≫ θ'^std_f = Ψ θ^std_f ≫ (Ψ(Λ_X(d)[2d]) ≅ Λ'_X(d)[2d])`. -/
theorem map_standardDualizingComplexTwistShiftIso {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d f] [HasCompactification f] [IsSeparated f]
    [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X] {k : Type u} [Field k]
    (aY : Y ⟶ Spec (.of k)) [IsSeparated aY] [LocallyOfFiniteType aY] [QuasiSeparatedSpace Y]
    [QuasiCompact f] [HasInvertibleExponent Λ (pullback f f)]
    [HasInvertibleExponent Λ' (pullback f f)]
    (vω : (Φ.functor X).obj (dualizingComplex Λ f) ≅ dualizingComplex Λ' f)
    (vω₁ : (Φ.functor (pullback f f)).obj (dualizingComplex Λ (pullback.fst f f)) ≅
      dualizingComplex Λ' (pullback.fst f f))
    (hframe : ∀ F : (pullback.diagonal f).EtaleFrame d, IsOpenImmersion F.e →
      Φ.mapSupportedClass _ (Φ.tateShiftIso F.U d) (frameClass Λ F) = frameClass Λ' F)
    (hC : (Φ.functor X).map (sectionInvariantDiagonalIso Λ f d).hom ≫ vω.hom =
      ((Φ.pullbackIso (pullback.diagonal f)).hom.app _ ≫
          (L((pullback.diagonal f)^*[ModuleCat.{u + 1} Λ'])).map vω₁.hom) ≫
        (sectionInvariantDiagonalIso Λ' f d).hom)
    (hε : (Φ.functor X).map (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ
          (pullback.fst f f) (pullback.diagonal f) (pullback.diagonal_fst f)).hom ≫
        (Φ.constantComplexIso X).hom =
      ((Φ.upperShriekMap (pullback.diagonal f)).app (dualizingComplex Λ (pullback.fst f f)) ≫
          (R(pullback.diagonal f)^![Λ']).map vω₁.hom) ≫
        (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ' (pullback.fst f f)
          (pullback.diagonal f) (pullback.diagonal_fst f)).hom)
    (hL : Φ.PreservesSectionInvariantIso (pullback.diagonal f)) :
    (Φ.functor X).map (standardDualizingComplexTwistShiftIso Λ f d aY).hom ≫
        (Φ.twistShiftConstantComplexIso X d).hom =
      vω.hom ≫ (standardDualizingComplexTwistShiftIso Λ' f d aY).hom := by
  simp only [standardDualizingComplexTwistShiftIso_hom, Units.smul_def, Functor.map_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Φ.map_dualizingComplexTwistShiftIso f d aY vω vω₁ hframe hC hε hL]

end SupportedCoefficientChange

end AlgebraicGeometry.Etale
