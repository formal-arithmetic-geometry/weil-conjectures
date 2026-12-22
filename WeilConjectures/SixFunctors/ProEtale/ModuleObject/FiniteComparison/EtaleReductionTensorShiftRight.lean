/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorShift

/-!
# The tensor isomorphism of the reduction modulo `ℓⁿ` commutes with the shifts in both variables

The canonical tensor isomorphism `red(K ⊗ᴸ M) ≅ red K ⊗ᴸ red M` of the reduction modulo `ℓⁿ` read
on the étale site commutes with the shifts in the second variable
(`ProEtale.CondensedRing.etaleReduction_map_commShiftIso_tensorLeft`). This file deduces, through
the Koszul braidings, that it commutes with the shifts in the first variable
(`ProEtale.CondensedRing.etaleReduction_map_commShiftIso_tensorRight`), and records the
naturality of `red(K⟦m⟧) ≅ (red K)⟦m⟧` and its compatibility with the additivity of the shifts.

## Implementation details

The commutations with the shifts of the étale derived tensor products are written on the derived
category of étale sheaves of modules over `Λ = 𝒪_E ⧸ ℓⁿ` with the ring structure of `Λ` spelled
as the one of a commutative ring, the braiding of `ModuleCat Λ` being the one of its symmetric
structure: this is the spelling of `Etale.derivedTensor`, through which the étale Tate twists are
defined, so that these commutations agree with the ones of `Etale.derivedTensor` by `rfl`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- Naturality of `etaleReductionShiftIso`. -/
@[reassoc]
lemma etaleReductionShiftIso_hom_naturality
    {K K' : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (f : K ⟶ K') (m : ℤ) :
    (etaleReduction ℓ E n Y).map (f⟦m⟧') ≫ (etaleReductionShiftIso ℓ E n K' m).hom =
      (etaleReductionShiftIso ℓ E n K m).hom ≫
        (shiftFunctor _ m).map ((etaleReduction ℓ E n Y).map f) := by
  rw [← commShiftIso_hom_app_eq_etaleReductionShiftIso_hom,
    ← commShiftIso_hom_app_eq_etaleReductionShiftIso_hom]
  exact ((((boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙
    (boundedConstructible _).ι) ⋙ ambientEtaleReading ℓ E n Y)).commShiftIso_hom_naturality f m)

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The commutation of the reduction modulo `ℓⁿ` with the shifts is compatible with the
additivity of the shifts. -/
@[reassoc]
lemma etaleReduction_map_shiftFunctorAdd'_inv_app_comp
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (a b c : ℤ) (h : a + b = c) :
    (etaleReduction ℓ E n Y).map ((shiftFunctorAdd' _ a b c h).inv.app K) ≫
        (etaleReductionShiftIso ℓ E n K c).hom =
      (etaleReductionShiftIso ℓ E n (K⟦a⟧) b).hom ≫
        (shiftFunctor _ b).map (etaleReductionShiftIso ℓ E n K a).hom ≫
        (shiftFunctorAdd' _ a b c h).inv.app ((etaleReduction ℓ E n Y).obj K) := by
  rw [← commShiftIso_hom_app_eq_etaleReductionShiftIso_hom,
    ← commShiftIso_hom_app_eq_etaleReductionShiftIso_hom,
    ← commShiftIso_hom_app_eq_etaleReductionShiftIso_hom, Functor.commShiftIso_add' _ h,
    Functor.CommShift.isoAdd'_hom_app]
  have hF : (etaleReduction ℓ E n Y).map ((shiftFunctorAdd' _ a b c h).inv.app K) =
      (((boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙
        (boundedConstructible _).ι) ⋙ ambientEtaleReading ℓ E n Y)).map
        ((shiftFunctorAdd' _ a b c h).inv.app K) := rfl
  rw [hF, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

section Braiding

attribute [local instance] PadicIntegersRingObj.boundedConstructibleBraiding
  DerivedCategory.braidedCategory'

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
attribute [local instance 10000] SymmetricCategory.toBraidedCategory in
attribute [local instance 20000] Etale.sheafBraidedCategory in
attribute [local instance 10000] CommRing.toRing in
/-- `etaleReduction_map_commShiftIso_tensorLeft`, in the étale derived category with the ring
structure of the coefficients spelled as a commutative ring. -/
theorem etaleReduction_map_commShiftIso_tensorLeft'
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (m : ℤ) :
    (etaleReduction ℓ E n Y).map ((((curriedTensor _).obj K).commShiftIso m).hom.app M) ≫
        (etaleReductionShiftIso ℓ E n (K ⊗ M) m).hom ≫
        (etaleReductionTensorIso ℓ E n K M).hom⟦m⟧' =
      (etaleReductionTensorIso ℓ E n K (M⟦m⟧)).hom ≫
        ((etaleReduction ℓ E n Y).obj K : DerivedCategory (Sheaf Y.left.smallEtaleTopology
          (@ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n) CommRing.toRing))) ◁
          (etaleReductionShiftIso ℓ E n M m).hom ≫
        (((curriedTensor (DerivedCategory (Sheaf Y.left.smallEtaleTopology
          (@ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n) CommRing.toRing)))).obj
            ((etaleReduction ℓ E n Y).obj K)).commShiftIso m).hom.app
          ((etaleReduction ℓ E n Y).obj M) :=
  etaleReduction_map_commShiftIso_tensorLeft ℓ E n K M m

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
attribute [local instance 10000] SymmetricCategory.toBraidedCategory in
attribute [local instance 20000] Etale.sheafBraidedCategory in
attribute [local instance 10000] CommRing.toRing in
/-- **The canonical tensor isomorphism of the reduction modulo `ℓⁿ` commutes with the shifts in
the first variable**: for `K` fixed, the isomorphisms `red(M ⊗ K) ≅ red M ⊗ red K` are compatible
with `M⟦m⟧ ⊗ K ≅ (M ⊗ K)⟦m⟧`, `(red M)⟦m⟧ ⊗ red K ≅ (red M ⊗ red K)⟦m⟧` and
`σ_m : red(-⟦m⟧) ≅ (red -)⟦m⟧`. The étale tensor products are written with the ring
structure of the coefficients spelled as a commutative ring. -/
theorem etaleReduction_map_commShiftIso_tensorRight
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (m : ℤ) :
    (etaleReduction ℓ E n Y).map ((((curriedTensor _).flip.obj K).commShiftIso m).hom.app M) ≫
        (etaleReductionShiftIso ℓ E n (M ⊗ K) m).hom ≫
        (etaleReductionTensorIso ℓ E n M K).hom⟦m⟧' =
      (etaleReductionTensorIso ℓ E n (M⟦m⟧) K).hom ≫
        MonoidalCategoryStruct.whiskerRight (C := DerivedCategory (Sheaf Y.left.smallEtaleTopology
          (@ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n) CommRing.toRing)))
          (etaleReductionShiftIso ℓ E n M m).hom ((etaleReduction ℓ E n Y).obj K) ≫
        (((curriedTensor (DerivedCategory (Sheaf Y.left.smallEtaleTopology
          (@ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n) CommRing.toRing)))).flip.obj
            ((etaleReduction ℓ E n Y).obj K)).commShiftIso m).hom.app
          ((etaleReduction ℓ E n Y).obj M) := by
  rw [← cancel_epi ((etaleReduction ℓ E n Y).map (β_ K (M⟦m⟧)).hom), ← Functor.map_comp_assoc,
    PadicIntegersRingObj.boundedConstructible_braiding_hom_commShiftIso_hom_app,
    Functor.map_comp_assoc, etaleReductionShiftIso_hom_naturality_assoc, ← Functor.map_comp,
    etaleReduction_map_braiding_hom, Functor.map_comp]
  erw [reassoc_of% (etaleReduction_map_commShiftIso_tensorLeft' ℓ E n K M m)]
  rw [reassoc_of% (etaleReduction_map_braiding_hom ℓ E n K (M⟦m⟧))]
  erw [← BraidedCategory.braiding_naturality_right_assoc]
  exact congrArg (_ ≫ _ ≫ ·) (DerivedCategory.braiding_hom_commShiftIso_hom_app _ _ m).symm

end Braiding

end AlgebraicGeometry.ProEtale.CondensedRing
