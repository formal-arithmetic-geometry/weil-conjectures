/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerStarDualizable

/-!
# Extension of scalars of the unit of `Lg^* ⊣ Rg_*`, for sheaves of modules

Let `R ⟶ S` be a homomorphism of commutative rings, `Ψ = - ⊗ᴸ_R S` the derived extension of
scalars of pro-étale sheaves of modules, `c_F : Lg^* ∘ Ψ ≅ Ψ ∘ Lg^*` the comparison
`AlgebraicGeometry.ProEtale.leftDerivedUpperStarExtendScalarsIso` and
`c_G : Ψ ∘ Rg_* ⟶ Rg_* ∘ Ψ` its mate
`AlgebraicGeometry.ProEtale.rightDerivedLowerStarExtendScalarsMap`. Then the extension of
scalars of the unit of `Lg^* ⊣ Rg_*` over `R` is the unit over `S`:
`Rg_*(c_F(M)) ∘ c_G(Lg^* M) ∘ Ψ(η_M) = η'_{Ψ M}`
(`AlgebraicGeometry.ProEtale.map_derivedUpperStarLowerStarAdjunction_unit_app`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S] {Y Z : Scheme.{u}}
  (g : Z ⟶ Y)

/-- **Extension of scalars of the unit of `Lg^* ⊣ Rg_*`**: for a homomorphism `R ⟶ S` of
commutative rings, with `c_F` the comparison for `Lg^*` and `c_G` the one for `Rg_*`, its mate,
one has `Rg_*(c_F(M)) ∘ c_G(Lg^* M) ∘ Ψ(η_M) = η'_{Ψ M}`. -/
theorem map_derivedUpperStarLowerStarAdjunction_unit_app
    (M : DerivedCategory (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} R))) :
    L(sheafExtendScalars (algebraMap R S) Y).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g).unit.app M) ≫
      (rightDerivedLowerStarExtendScalarsMap R S g).app (L((g)^*[ModuleCat.{u + 1} R]).obj M) ≫
        R((g)_*[ModuleCat.{u + 1} S]).map
          ((leftDerivedUpperStarExtendScalarsIso R S g).inv.app M) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} S) g).unit.app
        (L(sheafExtendScalars (algebraMap R S) Y).obj M) := by
  rw [rightDerivedLowerStarExtendScalarsMap, ← Category.assoc, unit_mateEquiv]
  simp [← Functor.map_comp]

end AlgebraicGeometry.ProEtale
