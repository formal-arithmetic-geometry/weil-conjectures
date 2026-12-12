/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionMonoidal
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionPullbackMonoidal
public import WeilConjectures.Tactic.ExactModProofs

/-!
# The reduction of coefficients as a monoidal change of coefficients

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars of étale sheaves
(`AlgebraicGeometry.Etale.derivedExtendScalars`). This file proves the compatibilities of the
comparison `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N`
(`AlgebraicGeometry.Etale.derivedExtendScalarsDerivedTensorIso`) required by the fields of
`AlgebraicGeometry.Etale.MonoidalSupportedCoefficientChange` for
`AlgebraicGeometry.Etale.reductionSupportedCoefficientChange`:

* the compatibility with the symmetries `derivedTensorBraidingIso`
  (`AlgebraicGeometry.Etale.derivedExtendScalars_map_derivedTensorBraidingIso_hom`);
* the compatibility with the left unitors through the identification `Ψ Λ_X ≅ Λ'_X` of
  `AlgebraicGeometry.Etale.reductionSupportedCoefficientChange`, which is the unit comparison of
  `Ψ` (`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexIso_eq`);
* towards the compatibility with the tensor maps `Ri^! M ⊗ᴸ Li^* N ⟶ Ri^!(M ⊗ᴸ N)` of closed
  immersions: `Ψ` carries the projection maps `Rg_* M ⊗ᴸ L ⟶ Rg_*(M ⊗ᴸ Lg^* L)` to the projection
  maps (`AlgebraicGeometry.Etale.derivedExtendScalars_map_rightDerivedLowerStarProjectionMap`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

-- The braiding of `ModuleCat` through its symmetric structure and the braiding
-- `Etale.sheafBraidedCategory` of étale sheaves, as in `ReductionMonoidal`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

namespace CategoryTheory

/-- Transport of a compatibility of an exchange map with projection maps along isomorphisms.
Let `Ψ_Z`, `Ψ_X` be functors, `e : R_s ≅ R_p` and `e' : R'_s ≅ R'_p` isomorphisms of functors,
`β : R_p ⋙ Ψ_X ⟶ Ψ_Z ⋙ R'_p` an exchange map and `Ex : R_s ⋙ Ψ_X ⟶ Ψ_Z ⋙ R'_s` the exchange map
obtained from `β` through `e` and `e'`. If `Ψ_X` carries the projection map `π_p` to `π'_p`
through `β`, a comparison `m` natural in its first variable and `c`, and the projection maps
`π_s`, `π'_s` correspond to `π_p`, `π'_p` through `e` and `e'`, then `Ψ_X` carries `π_s` to `π'_s`
through `Ex`, `m` and `c`.

For the derived extension of scalars, `R_s = Ri_!` and `R_p = Ri_*` for a closed immersion `i`.
Stated over general functors, so that the kernel never compares `(Ψ_Z ⋙ R'_p).obj K` with the
unfolded functors. -/
lemma map_comp_exchange_comp_map_eq_of_iso
    {CZ CX CZ' CX' : Type*} [Category* CZ] [Category* CX] [Category* CZ'] [Category* CX']
    (TX : CX ⥤ CX ⥤ CX) (TX' : CX' ⥤ CX' ⥤ CX')
    {ΨZ : CZ ⥤ CZ'} {ΨX : CX ⥤ CX'} {Rs Rp : CZ ⥤ CX} {Rs' Rp' : CZ' ⥤ CX'}
    (e : Rs ≅ Rp) (e' : Rs' ≅ Rp') (β : Rp ⋙ ΨX ⟶ ΨZ ⋙ Rp') (Ex : Rs ⋙ ΨX ⟶ ΨZ ⋙ Rs')
    (hEx : ∀ K, Ex.app K = ΨX.map (e.hom.app K) ≫ β.app K ≫ e'.inv.app (ΨZ.obj K))
    {M W : CZ} {N : CX} {W' : CZ'} {N' : CX'}
    (πs : (TX.obj (Rs.obj M)).obj N ⟶ Rs.obj W) (πp : (TX.obj (Rp.obj M)).obj N ⟶ Rp.obj W)
    (πs' : (TX'.obj (Rs'.obj (ΨZ.obj M))).obj N' ⟶ Rs'.obj W')
    (πp' : (TX'.obj (Rp'.obj (ΨZ.obj M))).obj N' ⟶ Rp'.obj W')
    (c : ΨZ.obj W ⟶ W') (m : ∀ K, ΨX.obj ((TX.obj K).obj N) ⟶ (TX'.obj (ΨX.obj K)).obj N')
    (hm : ∀ {K K' : CX} (φ : K ⟶ K'),
      ΨX.map ((TX.map φ).app N) ≫ m K' = m K ≫ (TX'.map (ΨX.map φ)).app N')
    (P : πs ≫ e.hom.app W = (TX.map (e.hom.app M)).app N ≫ πp)
    (P' : πs' ≫ e'.hom.app W' = (TX'.map (e'.hom.app (ΨZ.obj M))).app N' ≫ πp')
    (Q : ΨX.map πp ≫ β.app W ≫ Rp'.map c =
      m (Rp.obj M) ≫ (TX'.map (β.app M)).app N' ≫ πp') :
    ΨX.map πs ≫ Ex.app W ≫ Rs'.map c = m (Rs.obj M) ≫ (TX'.map (Ex.app M)).app N' ≫ πs' := by
  have P'' : (TX'.map (e'.inv.app (ΨZ.obj M))).app N' ≫ πs' = πp' ≫ e'.inv.app W' := by
    rw [← cancel_mono (e'.hom.app W'), Category.assoc, Category.assoc, P', Iso.inv_hom_id_app,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id,
      NatTrans.id_app, Category.id_comp, Category.comp_id]
  simp only [hEx, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [P'', ← e'.inv.naturality c, ← Functor.map_comp_assoc, P, Functor.map_comp_assoc,
    reassoc_of% Q, reassoc_of% (hm (e.hom.app M))]

end CategoryTheory

namespace AlgebraicGeometry

open Scheme

namespace Etale

set_option hygiene false in
/-- The derived category `D(X_ét, Λ)` of étale sheaves of `Λ`-modules on `X`. -/
local notation "𝐃(" X ", " Λ ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a})

/-- The monoidal structure `derivedExtendScalarsMonoidal` unfolded. Rewriting with this equation,
rather than unfolding it by definitional unfolding, keeps the kernel from unfolding the monoidal
structure of the left derived functor. -/
lemma derivedExtendScalarsMonoidal_eq (X : Scheme.{u}) :
    derivedExtendScalarsMonoidal hρ ha X =
      have := preservesKFlatQuasiIso_extendScalars hρ ha X
      (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorMonoidal :=
  rfl

/-- `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` is compatible with the symmetries `σ` of `⊗ᴸ`:
`Ψ σ_{M,N} ≫ (Ψ(N ⊗ᴸ M) ≅ Ψ N ⊗ᴸ Ψ M) = (Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N) ≫ σ_{Ψ M, Ψ N}`. -/
lemma derivedExtendScalars_map_derivedTensorBraidingIso_hom (X : Scheme.{u}) (M N : 𝐃(X, Λ)) :
    (derivedExtendScalars hρ ha X).map
        (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) X M N).hom ≫
      (derivedExtendScalarsDerivedTensorIso hρ ha X N M).hom =
    (derivedExtendScalarsDerivedTensorIso hρ ha X M N).hom ≫
      (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ') X _ _).hom := by
  let := _root_.DerivedCategory.braidedCategory' (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
  let := _root_.DerivedCategory.braidedCategory'
    (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ'))
  have h₁ : (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) X M N).hom = (β_ M N).hom := by
    simp only [derivedTensorBraidingIso, derivedTensorBraiding, Iso.app_hom,
      BraidedCategory.curriedBraidingNatIso_hom_app_app]
  have h₂ : (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ') X
      ((derivedExtendScalars hρ ha X).obj M) ((derivedExtendScalars hρ ha X).obj N)).hom =
      (β_ _ _).hom := by
    simp only [derivedTensorBraidingIso, derivedTensorBraiding, Iso.app_hom,
      BraidedCategory.curriedBraidingNatIso_hom_app_app]
  have h : letI := derivedExtendScalarsMonoidal hρ ha X
      (derivedExtendScalars hρ ha X).map (β_ M N).hom ≫ δ (derivedExtendScalars hρ ha X) N M =
        δ (derivedExtendScalars hρ ha X) M N ≫ (β_ _ _).hom := by
    rw [derivedExtendScalarsMonoidal_eq]
    exact derivedExtendScalars_map_braiding_hom_δ hρ ha X M N
  rw [h₁, h₂, derivedExtendScalarsDerivedTensorIso_hom, derivedExtendScalarsDerivedTensorIso_hom]
  exact h

/-- **The identification `Ψ Λ_X ≅ Λ'_X` of the reduction of coefficients is the unit comparison of
`Ψ`.** The identification pulled back from the terminal scheme
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexIso`) is the unit comparison of the
monoidal structure of `Ψ` (`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso`),
since the latter is compatible with the derived pullbacks
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexEtaIso_hom_pullback`). -/
lemma derivedExtendScalarsConstantComplexIso_eq (X : Scheme.{u}) :
    derivedExtendScalarsConstantComplexIso hρ ha X =
      derivedExtendScalarsConstantComplexEtaIso hρ ha X := by
  ext
  simp only [derivedExtendScalarsConstantComplexIso,
    derivedExtendScalarsConstantComplexIsoOfPullback, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_hom, derivedExtendScalarsPullbackIso_hom]
  rw [← derivedExtendScalarsConstantComplexEtaIso_hom_pullback, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` is compatible with the left unitors, through the identification
`Ψ Λ_X ≅ Λ'_X` of the reduction of coefficients
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexIso`). -/
lemma map_derivedTensorLeftUnitor_hom_derivedExtendScalarsConstantComplexIso (X : Scheme.{u})
    (M : 𝐃(X, Λ)) :
    (derivedExtendScalars hρ ha X).map (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X M).hom =
      (derivedExtendScalarsDerivedTensorIso hρ ha X (constantComplex Λ X) M).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ') X).map
          (derivedExtendScalarsConstantComplexIso hρ ha X).hom).app _ ≫
          (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ') X _).hom := by
  rw [derivedExtendScalarsConstantComplexIso_eq]
  exact derivedExtendScalars_map_derivedTensorLeftUnitor_hom hρ ha X M

section General

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [iA : IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] [Etale.UpperStarPreservesFlat A]
  (B : Type*) [Category.{u + 1} B] [Abelian B] [iB : IsGrothendieckAbelian.{u + 1} B]
  [MonoidalCategory B] [MonoidalPreadditive B] [SymmetricCategory B] [MonoidalClosed B]
  [Abelian.HasFunctorialFlatResolution B] [Etale.UpperStarPreservesFlat B]
  {Z Y : Scheme.{u}} (g : Z ⟶ Y)
  {N_Y : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A) ⥤
    _root_.DerivedCategory (Sheaf Y.smallEtaleTopology B)}
  {N_Z : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology A) ⥤
    _root_.DerivedCategory (Sheaf Z.smallEtaleTopology B)}
  {α : N_Y ⋙ L((g)^*[B]) ≅ L((g)^*[A]) ⋙ N_Z}
  {m_Z : (Functor.postcompose₂.obj N_Z).obj (-⊗ᴸ-(Z)[A]) ≅
    (((Functor.whiskeringLeft₂ _).obj N_Z).obj N_Z).obj (-⊗ᴸ-(Z)[B])}
  {m_Y : (Functor.postcompose₂.obj N_Y).obj (-⊗ᴸ-(Y)[A]) ≅
    (((Functor.whiskeringLeft₂ _).obj N_Y).obj N_Y).obj (-⊗ᴸ-(Y)[B])}

include A B in
/-- Let `N_Y`, `N_Z` be functors between derived categories of étale sheaves with tensor
isomorphisms `m`, commuting with the derived pullbacks through `α` compatibly with the tensor
comparisons. Then `N_Y` carries the projection map `Rg_* M ⊗ᴸ L ⟶ Rg_*(M ⊗ᴸ Lg^* L)` to the
projection map at `(N_Z M, N_Y L)`, through the base change map `N_Y Rg_* ⟶ Rg_* N_Z` (the mate of
`α`), `m` and `α`. Stated over general coefficient categories, so that the kernel checks it
there. -/
lemma map_rightDerivedLowerStarProjectionMap_comp_mateEquiv
    (H : Adjunction.ComparisonCompatible α (leftDerivedUpperStarTensorComparison A g)
      (leftDerivedUpperStarTensorComparison B g) m_Z m_Y)
    (M : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology A))
    (L : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    N_Y.map (((rightDerivedLowerStarProjectionMap A g).app M).app L) ≫
      (mateEquiv (derivedUpperStarLowerStarAdjunction A g)
        (derivedUpperStarLowerStarAdjunction B g) α.hom).app _ ≫
        (R((g)_*[B])).map ((m_Z.hom.app M).app _ ≫
          ((-⊗ᴸ-(Z)[B]).obj (N_Z.obj M)).map (α.inv.app L)) =
      (m_Y.hom.app _).app L ≫
        ((-⊗ᴸ-(Y)[B]).map ((mateEquiv (derivedUpperStarLowerStarAdjunction A g)
          (derivedUpperStarLowerStarAdjunction B g) α.hom).app M)).app _ ≫
          ((rightDerivedLowerStarProjectionMap B g).app _).app _ :=
  (derivedUpperStarLowerStarAdjunction A g).map_rightAdjointProjectionMap_comp_mateEquiv
    (derivedUpperStarLowerStarAdjunction B g) H M L

end General

section LowerStar

/-- The comparison `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` is the tensor comparison of the left derived functor
of the extension of scalars of étale sheaves `AlgebraicGeometry.Etale.sheafExtendScalars`. -/
lemma derivedExtendScalarsDerivedTensorIso_hom_eq (X : Scheme.{u}) (M N : 𝐃(X, Λ)) :
    (derivedExtendScalarsDerivedTensorIso hρ ha X M N).hom =
      ((sheafExtendScalars ρ X).leftDerivedTensorComparison.app M).app N := by
  -- in two steps, each of which the kernel checks quickly
  have h₁ : (derivedExtendScalarsDerivedTensorIso hρ ha X M N).hom =
      have := preservesKFlatQuasiIso_extendScalars hρ ha X
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedTensorComparison.app M).app N := by
    rw [derivedExtendScalarsDerivedTensorIso_hom, derivedExtendScalarsMonoidal_eq]
    rfl
  have h₂ : (have := preservesKFlatQuasiIso_extendScalars hρ ha X
      (Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedTensorComparison) =
        (sheafExtendScalars ρ X).leftDerivedTensorComparison := rfl
  rw [h₁, ← h₂]

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The inverse of the commutation `Lg^* ⋙ Ψ ≅ Ψ ⋙ Lg^*` of the reduction of coefficients is the
commutation `AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso`. -/
lemma derivedExtendScalarsPullbackIso_inv :
    (derivedExtendScalarsPullbackIso hρ ha g).inv =
      (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g).hom := by
  rw [← cancel_epi (derivedExtendScalarsPullbackIso hρ ha g).hom, Iso.hom_inv_id,
    derivedExtendScalarsPullbackIso_hom, derivedExtendScalarsPullbackMap_eq, Iso.inv_hom_id]

/-- The comparison `Ψ Rg_* ⟶ Rg_* Ψ` of the reduction of coefficients is the mate, along
`Lg^* ⊣ Rg_*`, of `AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso`. -/
lemma derivedExtendScalarsLowerStarMap_eq :
    derivedExtendScalarsLowerStarMap hρ ha g =
      mateEquiv (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g)
        (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g).hom := by
  rw [derivedExtendScalarsLowerStarMap, derivedExtendScalarsPullbackIso_inv]
  rfl

/-- **The reduction of coefficients carries the projection maps of `Rg_*` to the projection
maps**: through `Ψ Rg_* ⟶ Rg_* Ψ`, `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` and `Ψ Lg^* ≅ Lg^* Ψ`, the image
under `Ψ` of the projection map `Rg_* M ⊗ᴸ L ⟶ Rg_*(M ⊗ᴸ Lg^* L)` is the projection map at
`(Ψ M, Ψ L)`. -/
lemma derivedExtendScalars_map_rightDerivedLowerStarProjectionMap
    (M : 𝐃(Z, Λ)) (L : 𝐃(Y, Λ)) :
    (derivedExtendScalars hρ ha Y).map
        (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) g).app M).app L) ≫
      (derivedExtendScalarsLowerStarMap hρ ha g).app
        (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj M).obj
          ((L((g)^*[ModuleCat.{u + 1} Λ])).obj L)) ≫
        (R((g)_*[ModuleCat.{u + 1} Λ'])).map
          ((derivedExtendScalarsDerivedTensorIso hρ ha Z M _).hom ≫
            ((derivedTensor (ModuleCat.{u + 1} Λ') Z).obj _).map
              ((derivedExtendScalarsPullbackMap hρ ha g).app L)) =
      (derivedExtendScalarsDerivedTensorIso hρ ha Y _ L).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ') Y).map
          ((derivedExtendScalarsLowerStarMap hρ ha g).app M)).app _ ≫
          ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ') g).app _).app _ := by
  rw [derivedExtendScalarsLowerStarMap_eq, derivedExtendScalarsPullbackMap_eq,
    derivedExtendScalarsDerivedTensorIso_hom_eq, derivedExtendScalarsDerivedTensorIso_hom_eq]
  -- restated with the instances of this file, which the kernel then compares cheaply
  have H : Adjunction.ComparisonCompatible (leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g)
      (leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) g)
      (leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ') g)
      (asIso (sheafExtendScalars ρ Z).leftDerivedTensorComparison)
      (asIso (sheafExtendScalars ρ Y).leftDerivedTensorComparison) :=
    comparisonCompatible_leftDerivedUpperStarEtaleSheafExtendScalarsIso ρ g
  -- the derived categories here are built on the shortcut instance
  -- `ModuleCat.isGrothendieckAbelian_of_commRing`, which instance search does not find
  exact map_rightDerivedLowerStarProjectionMap_comp_mateEquiv
    (iA := ModuleCat.isGrothendieckAbelian_of_commRing Λ)
    (iB := ModuleCat.isGrothendieckAbelian_of_commRing Λ') _ _ g H M L

end LowerStar

section LowerShriek

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- **The reduction of coefficients carries the projection maps of `Ri_!` to the projection
maps**, for a closed immersion `i`: through `Ψ Ri_! ≅ Ri_! Ψ`, `Ψ(M ⊗ᴸ N) ≅ Ψ M ⊗ᴸ Ψ N` and
`Ψ Li^* ≅ Li^* Ψ`, the image under `Ψ` of the projection map
`Ri_! M ⊗ᴸ N ⟶ Ri_!(M ⊗ᴸ Li^* N)` is the projection map at `(Ψ M, Ψ N)`. It follows from the
case of `Ri_*`
(`AlgebraicGeometry.Etale.derivedExtendScalars_map_rightDerivedLowerStarProjectionMap`)
through `Ri_! ≅ Ri_*`. -/
lemma derivedExtendScalars_map_projectionMap (M : 𝐃(Z, Λ)) (N : 𝐃(X, Λ)) :
    (derivedExtendScalars hρ ha X).map (((projectionMap (ModuleCat.{u + 1} Λ) i).app M).app N) ≫
      (derivedExtendScalarsLowerShriekIso hρ ha i).hom.app
        (((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj M).obj
          ((L((i)^*[ModuleCat.{u + 1} Λ])).obj N)) ≫
        (R(i)_![ModuleCat.{u + 1} Λ']).map
          ((derivedExtendScalarsDerivedTensorIso hρ ha Z M _).hom ≫
            ((derivedTensor (ModuleCat.{u + 1} Λ') Z).obj _).map
              ((derivedExtendScalarsPullbackMap hρ ha i).app N)) =
      (derivedExtendScalarsDerivedTensorIso hρ ha X _ N).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ') X).map
          ((derivedExtendScalarsLowerShriekIso hρ ha i).hom.app M)).app _ ≫
          ((projectionMap (ModuleCat.{u + 1} Λ') i).app _).app _ := by
  have P : ((projectionMap (ModuleCat.{u + 1} Λ) i).app M).app N ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app
        ((-⊗ᴸ-(Z)[ModuleCat.{u + 1} Λ].obj M).obj (L((i)^*[ModuleCat.{u + 1} Λ]).obj N)) =
      (-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ].map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app M)).app
          N ≫ ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) i).app M).app N := by
    cast_proofs projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
      (ModuleCat.{u + 1} Λ) i M N
  have P' : ((projectionMap (ModuleCat.{u + 1} Λ') i).app
        ((derivedExtendScalars hρ ha Z).obj M)).app ((derivedExtendScalars hρ ha X).obj N) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ') i).hom.app
        ((-⊗ᴸ-(Z)[ModuleCat.{u + 1} Λ'].obj ((derivedExtendScalars hρ ha Z).obj M)).obj
          (L((i)^*[ModuleCat.{u + 1} Λ']).obj ((derivedExtendScalars hρ ha X).obj N))) =
      (-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ'].map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ') i).hom.app
          ((derivedExtendScalars hρ ha Z).obj M))).app ((derivedExtendScalars hρ ha X).obj N) ≫
        ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ') i).app
          ((derivedExtendScalars hρ ha Z).obj M)).app ((derivedExtendScalars hρ ha X).obj N) := by
    cast_proofs projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar
      (ModuleCat.{u + 1} Λ') i ((derivedExtendScalars hρ ha Z).obj M)
        ((derivedExtendScalars hρ ha X).obj N)
  have hE (K : 𝐃(Z, Λ)) : (derivedExtendScalarsLowerShriekIso hρ ha i).hom.app K =
      (derivedExtendScalars hρ ha X).map
          ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i).hom.app K) ≫
        (derivedExtendScalarsLowerStarMap hρ ha i).app K ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ') i).inv.app _ := by
    rw [derivedExtendScalarsLowerShriekIso_hom, NatTrans.comp_app, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app]
  -- the objects are given explicitly: inferring them from the projection maps makes the kernel
  -- compare their types with the unfolded functors
  exact map_comp_exchange_comp_map_eq_of_iso (-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ])
    (-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ']) (M := M) (N := N)
    (W := ((derivedTensor (ModuleCat.{u + 1} Λ) Z).obj M).obj
      ((L((i)^*[ModuleCat.{u + 1} Λ])).obj N))
    (W' := ((derivedTensor (ModuleCat.{u + 1} Λ') Z).obj ((derivedExtendScalars hρ ha Z).obj M)).obj
      ((L((i)^*[ModuleCat.{u + 1} Λ'])).obj ((derivedExtendScalars hρ ha X).obj N)))
    (N' := (derivedExtendScalars hρ ha X).obj N)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) i)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ') i)
    (derivedExtendScalarsLowerStarMap hρ ha i) (derivedExtendScalarsLowerShriekIso hρ ha i).hom hE
    _ _ _ _ _ (fun K ↦ (derivedExtendScalarsDerivedTensorIso hρ ha X K N).hom)
    (fun φ ↦ derivedExtendScalarsDerivedTensorIso_hom_naturality_left hρ ha X φ N) P P'
    (derivedExtendScalars_map_rightDerivedLowerStarProjectionMap hρ ha i M N)

end LowerShriek

end Etale

end AlgebraicGeometry
