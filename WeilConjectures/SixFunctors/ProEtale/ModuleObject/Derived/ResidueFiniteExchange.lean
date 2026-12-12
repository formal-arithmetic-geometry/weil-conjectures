/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldTransportDerivedBaseChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
public import WeilConjectures.AlgebraicGeometry.ChosenCartesianSquare
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.SmoothPadicAlgCl
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldTransportSection
import WeilConjectures.Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-! # Residue-field comparison for finite base change -/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme CondensedRing PadicAlgCl

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The base-change morphism of module objects over `𝔽_E` is invertible at `M` if the derived
base change map of pro-étale sheaves of `𝔽_E`-modules is invertible at `D(G_X) M`. -/
theorem isIso_exchangeRight_residueField_of_derivedBaseChangeMap (sq : CommSq g' f' f g)
    (M : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (residueFieldRingObj X ℓ E)))
    (h : IsIso ((ProEtale.derivedBaseChangeMap
      (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) sq).app
        ((residueFieldModuleSheaf X ℓ E).mapDerivedCategory.obj M))) :
    IsIso ((Adjunction.exchangeRight
      (CondensedRing.derivedUpperStarLowerStarAdjunction
        (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) f)
      (CondensedRing.derivedUpperStarLowerStarAdjunction
        (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) f')
      (pullbackSquareComparison
        (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) sq)).app M) :=
  isIso_of_reflected_arrowIso (residueFieldModuleSheaf Y' ℓ E).mapDerivedCategory _
    (nonempty_arrowIso_map_exchangeRight_residueField_derivedBaseChangeMap sq M) h

end AlgebraicGeometry.ProEtale
