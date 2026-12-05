/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeLowerStar
public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeUpperShriek
public import WeilConjectures.SixFunctors.Etale.Derived.Stability.Reduction
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekCanonicalMapsCoherence

/-!
# Extension of finite coefficients commutes with the étale `Rf^!` on `Dctf`

Let `R ⟶ S` be a homomorphism of finite commutative rings and write `Ψ = - ⊗ᴸ_R S` for derived
extension of scalars of étale sheaves. For a morphism `f : X ⟶ Y` with a compactification, the
base change map `b : Ψ (Rf_! K) ⟶ Rf_!(Ψ K)` is an isomorphism, since the proper direct image
commutes with `Ψ` (`AlgebraicGeometry.Etale.isIso_rightDerivedLowerStarExtendScalarsMap_app`).
Its mate along `Rf_! ⊣ Rf^!` is the base change map

`c : Ψ (Rf^! L) ⟶ Rf^!(Ψ L)`,

which is an isomorphism for `L ∈ Dctf(Y, R)` when `f` is a separated morphism of finite-type
schemes over a field in which the exponent of `R` is invertible
(`AlgebraicGeometry.Etale.isIso_rightDerivedUpperShriekExtendScalarsMapOfFinite_app`).

## Main definitions and results

- `AlgebraicGeometry.Etale.rightDerivedUpperShriekExtendScalarsMapOfFinite`: the base change map
  `c : Ψ (Rf^! L) ⟶ Rf^!(Ψ L)`.
- `AlgebraicGeometry.Etale.map_rightDerivedUpperShriekExtendScalarsMapOfFinite_app_comp_counit`:
  its counit equation.
- `AlgebraicGeometry.Etale.isIso_rightDerivedUpperShriekExtendScalarsMapOfFinite_app`: it is an
  isomorphism on `Dctf`.

## Implementation details

The proof is that of `AlgebraicGeometry.Etale.isIso_rightDerivedUpperShriekExtendScalarsMap_app`,
with the dualizability of `S_Y` replaced by the finiteness of `R`. Restricted back to `R`, the map
`c` is identified with the mate `Rf^! L ⊗ᴸ S_X ⟶ Rf^!(L ⊗ᴸ S_Y)` of the inverse of the projection
map of `Rf_!` at `S_Y`, which is the exceptional tensor map for the finite constant coefficient `S`
(`AlgebraicGeometry.Etale.isIso_rightDerivedUpperShriekTensorMap_constantSingle`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- Use the monoidal structure of the derived tensor product of étale sheaves, see
-- `WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
attribute [local instance 2000] CommRing.toRing

namespace AlgebraicGeometry.Etale

open Scheme

section TensorMap

variable {A : Type*} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] [Etale.UpperStarPreservesFlat A]
  {FC : A → A → Type*} {CC : A → Type (u + 1)}
  [∀ (P Q : A), FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{u + 1} A FC]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u + 1, u + 1} (CategoryTheory.forget A)]
  [∀ Z : Scheme.{u}, Z.smallEtaleTopology.HasSheafCompose (CategoryTheory.forget A)]
  {X Y : Scheme.{u}} {f : X ⟶ Y} [HasCompactification f] [IsIso (projectionMap A f)]

/-- The mate along `Rf_! ⊣ G` of the inverse of the comparison `Rf_!K ⊗ᴸ N_Y ⟶ Rf_!(K ⊗ᴸ N_X)` is
the tensor map `G M ⊗ᴸ Lf^* N_Y ⟶ G(M ⊗ᴸ N_Y)`, read through `a : Lf^* N_Y ≅ N_X`. -/
lemma mateEquiv_inv_rightDerivedLowerShriekDerivedTensorRightMap_app
    {G : DerivedCategory (Sheaf Y.smallEtaleTopology A) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology A)} (adj : R(f)_![A] ⊣ G)
    {NY : DerivedCategory (Sheaf Y.smallEtaleTopology A)}
    {NX : DerivedCategory (Sheaf X.smallEtaleTopology A)} (a : L((f)^*[A]).obj NY ≅ NX)
    [IsIso (rightDerivedLowerShriekDerivedTensorRightMap A
      (HasCompactification.compactification f) a.hom)]
    (M : DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    (mateEquiv adj adj (inv (rightDerivedLowerShriekDerivedTensorRightMap A
      (HasCompactification.compactification f) a.hom))).app M =
      G.obj M ◁ a.inv ≫ lowerShriekRightAdjointTensorMap adj M NY := by
  apply Adjunction.ext_of_comp_counit (adj := adj)
  rw [mateEquiv_counit, Functor.map_comp, Category.assoc]
  erw [Adjunction.map_projectionTensorMap_comp_counit]
  have key : R(f)_![A].map (G.obj M ◁ a.hom) ≫ R(f)_![A].map (G.obj M ◁ a.inv) = 𝟙 _ := by
    rw [← Functor.map_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id]
  rw [NatIso.isIso_inv_app, IsIso.inv_comp_eq, rightDerivedLowerShriekDerivedTensorRightMap_app,
    Category.assoc]
  erw [reassoc_of% key]
  erw [IsIso.hom_inv_id_assoc]
  rfl

omit [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u + 1, u + 1} (CategoryTheory.forget A)]
  [∀ Z : Scheme.{u}, Z.smallEtaleTopology.HasSheafCompose (CategoryTheory.forget A)] in
omit [HasCompactification f] [IsIso (projectionMap A f)] in
/-- If the projection map of `Rg_*` is an isomorphism, then so is the comparison
`Rg_* M ⊗ᴸ N_Y ⟶ Rg_*(M ⊗ᴸ N_Z)` for every `a : Lg^* N_Y ≅ N_Z`. -/
lemma isIso_rightDerivedLowerStarDerivedTensorRightMap_of_isIso {Z : Scheme.{u}} (g : Z ⟶ Y)
    [IsIso (rightDerivedLowerStarProjectionMap A g)]
    {NY : DerivedCategory (Sheaf Y.smallEtaleTopology A)}
    {NZ : DerivedCategory (Sheaf Z.smallEtaleTopology A)} (a : L((g)^*[A]).obj NY ≅ NZ) :
    IsIso (rightDerivedLowerStarDerivedTensorRightMap A g a.hom) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun _ ↦ inferInstanceAs (IsIso (_ ≫ _))

omit [HasCompactification f] [IsIso (projectionMap A f)] in
/-- If the projection map of `Rf_!` is an isomorphism, then so is the comparison
`Rf_! K ⊗ᴸ N_Y ⟶ Rf_!(K ⊗ᴸ N_X)` for every `a : Lf^* N_Y ≅ N_X`. -/
lemma isIso_rightDerivedLowerShriekDerivedTensorRightMap_of_isIso [HasCompactification f]
    [IsIso (projectionMap A f)]
    {NY : DerivedCategory (Sheaf Y.smallEtaleTopology A)}
    {NX : DerivedCategory (Sheaf X.smallEtaleTopology A)} (a : L((f)^*[A]).obj NY ≅ NX) :
    IsIso (rightDerivedLowerShriekDerivedTensorRightMap A
      (HasCompactification.compactification f) a.hom) :=
  isIso_rightDerivedLowerShriekDerivedTensorRightMap A _ a fun K ↦
    (inferInstance : IsIso (((projectionMap A f).app K).app NY))

end TensorMap

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S] [Finite R]

set_option hygiene false in
/-- Derived extension of scalars on `X`. -/
local notation "Ψ[" X "]" => L(sheafExtendScalars (algebraMap R S) X)

set_option hygiene false in
/-- The adjunction between derived extension and restriction of scalars on `X`. -/
local notation "𝓐[" X "]" => leftDerivedEtaleSheafExtendScalarsAdjunction (algebraMap R S) X

set_option hygiene false in
/-- The complex `S_X` of `R`-modules. -/
local notation "𝓝[" X "]" => derivedSingle (sheafRestrictScalarsUnit R S X)

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]

/-- For a finite ring `R`, the base change map `Ψ (Rf_! K) ⟶ Rf_!(Ψ K)` is an isomorphism. -/
instance isIso_rightDerivedLowerShriekExtendScalarsMap_of_finite :
    IsIso (rightDerivedLowerShriekExtendScalarsMap R S f) := by
  let c := HasCompactification.compactification f
  have := c.isProper
  have : IsIso (rightDerivedLowerStarExtendScalarsMap (algebraMap R S) c.g) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K ↦
      isIso_rightDerivedLowerStarExtendScalarsMap_app (algebraMap R S) c.g K
  rw [rightDerivedLowerShriekExtendScalarsMap]
  infer_instance

/-- **Derived extension of finite coefficients commutes with `Rf_!`**: for a finite ring `R`, the
inverse `Ψ ⋙ Rf_! ≅ Rf_! ⋙ Ψ` of the base change map
`AlgebraicGeometry.Etale.rightDerivedLowerShriekExtendScalarsMap`. -/
noncomputable def rightDerivedLowerShriekExtendScalarsIsoOfFinite :
    Ψ[X] ⋙ R(f)_![ModuleCat.{u + 1} S] ≅ R(f)_![ModuleCat.{u + 1} R] ⋙ Ψ[Y] :=
  (asIso (rightDerivedLowerShriekExtendScalarsMap R S f)).symm

/-- The base change map followed by its inverse is the identity. -/
@[reassoc (attr := simp)]
lemma rightDerivedLowerShriekExtendScalarsMap_app_comp_isoOfFinite_hom_app
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    (rightDerivedLowerShriekExtendScalarsMap R S f).app K ≫
      (rightDerivedLowerShriekExtendScalarsIsoOfFinite R S f).hom.app K = 𝟙 _ :=
  Iso.hom_inv_id_app (asIso (rightDerivedLowerShriekExtendScalarsMap R S f)) K

variable [Finite S]

/-- The **base change map** `Ψ (Rf^! L) ⟶ Rf^!(Ψ L)` of derived extension of finite coefficients
along the exceptional inverse image: the mate of the commutation
`AlgebraicGeometry.Etale.rightDerivedLowerShriekExtendScalarsIsoOfFinite` of `Ψ` with `Rf_!`
along the adjunctions `Rf_! ⊣ Rf^!`. -/
noncomputable def rightDerivedUpperShriekExtendScalarsMapOfFinite :
    R(f)^![R] ⋙ Ψ[X] ⟶ Ψ[Y] ⋙ R(f)^![S] :=
  mateEquiv (rightDerivedUpperShriekAdjunction R f) (rightDerivedUpperShriekAdjunction S f)
    (rightDerivedLowerShriekExtendScalarsIsoOfFinite R S f).hom

/-- The **counit equation** of the base change map `c : Ψ (Rf^! L) ⟶ Rf^!(Ψ L)`:
`ε_S(Ψ L) ∘ Rf_!(c) = Ψ(ε_R(L)) ∘ b(Rf^! L)⁻¹`. -/
@[reassoc]
lemma map_rightDerivedUpperShriekExtendScalarsMapOfFinite_app_comp_counit
    (L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    (R(f)_![ModuleCat.{u + 1} S]).map
        ((rightDerivedUpperShriekExtendScalarsMapOfFinite R S f).app L) ≫
      (rightDerivedUpperShriekAdjunction S f).counit.app (Ψ[Y].obj L) =
    (rightDerivedLowerShriekExtendScalarsIsoOfFinite R S f).hom.app ((R(f)^![R]).obj L) ≫
      Ψ[Y].map ((rightDerivedUpperShriekAdjunction R f).counit.app L) :=
  mateEquiv_counit _ _ _ _

/-- **Derived extension of finite coefficients commutes with `Rf^!` on `Dctf`.** For a
homomorphism `R ⟶ S` of finite rings, a field `k` in which the exponent of `R` is invertible, a
separated finite-type `k`-scheme `Y` and a separated morphism `f : X ⟶ Y` of finite type, the base
change map `Ψ (Rf^! L) ⟶ Rf^!(Ψ L)` is an isomorphism for `L ∈ Dctf(Y, R)`. -/
theorem isIso_rightDerivedUpperShriekExtendScalarsMapOfFinite_app {k : Type u} [Field k]
    [HasInvertibleExponent R (Spec (.of k))] (aY : Y ⟶ Spec (.of k)) [IsSeparated aY]
    [LocallyOfFiniteType aY] [QuasiCompact aY] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f]
    {L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))}
    (hL : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} R) Y L) :
    IsIso ((rightDerivedUpperShriekExtendScalarsMapOfFinite R S f).app L) := by
  let c := HasCompactification.compactification f
  have := c.isProper
  have : IsIso (rightDerivedLowerStarExtendScalarsMap (algebraMap R S) c.g) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K ↦
      isIso_rightDerivedLowerStarExtendScalarsMap_app (algebraMap R S) c.g K
  have := isIso_rightDerivedLowerStarProjectionMap_of_finite R c.g
  have := isIso_rightDerivedLowerStarDerivedTensorRightMap_of_isIso c.g
    (leftDerivedUpperStarDerivedSingleRestrictScalarsUnitIso R S c.g)
  have := isIso_projectionMap_of_finite R f
  have := isIso_rightDerivedLowerShriekDerivedTensorRightMap_of_isIso
    (leftDerivedUpperStarRestrictScalarsUnitIso R S f)
  have hcomp : Adjunction.TransportCompatible 𝓐[X] 𝓐[Y]
      (derivedTensorRightExtendScalarsProjection R S X)
      (derivedTensorRightExtendScalarsProjection R S Y) R(f)_![ModuleCat.{u + 1} R]
      R(f)_![ModuleCat.{u + 1} S] (rightDerivedLowerShriekExtendScalarsIsoOfFinite R S f).hom
      (inv (rightDerivedLowerShriekDerivedTensorRightMap _ c
        (leftDerivedUpperStarRestrictScalarsUnitIso R S f).hom)) := by
    refine (transportCompatible_openImmersionLowerShriek R S c.i).comp
      (transportCompatible_rightDerivedLowerStar R S c.g) (fun K ↦ ?_) (fun K ↦ ?_)
    · simp only [rightDerivedLowerShriekExtendScalarsIsoOfFinite, Iso.symm_hom, asIso_inv,
        NatIso.isIso_inv_app]
      apply IsIso.inv_eq_of_hom_inv_id
      rw [rightDerivedLowerShriekExtendScalarsMap_app]
      simp
      rfl
    · rw [NatIso.isIso_inv_app, NatIso.isIso_inv_app]
      apply IsIso.inv_eq_of_hom_inv_id
      rw [← Category.assoc, rightDerivedLowerShriekDerivedTensorRightMap_app_comp_map]
      exact IsIso.hom_inv_id _
  -- the tensor map at the finite constant coefficient `S`
  have : HasInvertibleExponent R Y := .of_hom aY
  have : Module.Finite R
      ((ModuleCat.restrictScalars.{u + 1} (algebraMap R S)).obj (𝟙_ (ModuleCat.{u + 1} S))) :=
    have : Finite ((ModuleCat.restrictScalars.{u + 1} (algebraMap R S)).obj
      (𝟙_ (ModuleCat.{u + 1} S))) := inferInstanceAs (Finite S)
    Module.Finite.of_finite
  have hT := isIso_rightDerivedUpperShriekTensorMap_constantSingle R (f ≫ aY) aY f rfl hL
    ((ModuleCat.restrictScalars.{u + 1} (algebraMap R S)).obj (𝟙_ (ModuleCat.{u + 1} S)))
  have hT' : IsIso (lowerShriekRightAdjointTensorMap (rightDerivedUpperShriekAdjunction R f) L
      𝓝[Y]) :=
    isIso_lowerShriekRightAdjointTensorMap_of_iso_right
      (rightDerivedUpperShriekAdjunction R f) (derivedSingleSheafRestrictScalarsUnitIso R S Y).symm
  have : IsIso ((mateEquiv (rightDerivedUpperShriekAdjunction R f)
      (rightDerivedUpperShriekAdjunction R f) (inv (rightDerivedLowerShriekDerivedTensorRightMap _
        c (leftDerivedUpperStarRestrictScalarsUnitIso R S f).hom))).app L) := by
    rw [mateEquiv_inv_rightDerivedLowerShriekDerivedTensorRightMap_app]
    infer_instance
  exact Adjunction.isIso_mateEquiv_app_of_isIso_mateEquiv_app _ _ 𝓐[X] 𝓐[Y] _
    (derivedTensorRightExtendScalarsProjection R S X)
    (derivedTensorRightExtendScalarsProjection R S Y) _
    (fun K ↦ Adjunction.map_comp_mateEquiv_app_comp_map_of_transpose _ _ _ _ _ _ K (hcomp K)) L

end AlgebraicGeometry.Etale
