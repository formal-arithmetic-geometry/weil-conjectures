/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.IdComonoidal
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Unitor

/-!
# The unit isomorphism of the derived pullback along an identity

The isomorphism `L(𝟙 S)^* Λ_S ≅ Λ_S` is the identification `L(𝟙 S)^* ≅ 𝟭` at the unit
(`AlgebraicGeometry.Etale.leftDerivedUpperStarUnitIso_id_hom`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- `L(𝟙 S)^* Λ_S ≅ Λ_S` is `L(𝟙 S)^* ≅ 𝟭` at the unit. -/
lemma leftDerivedUpperStarUnitIso_id_hom (S : Scheme.{u}) :
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (𝟙 S)).hom =
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app (𝟙_ _) := by
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ) (𝟙 S)
  have := isIso_leftDerivedUpperStarOplaxMonoidal_δ (ModuleCat.{u + 1} Λ) (𝟙 S)
  rw [leftDerivedUpperStarUnitIso_hom_eq_η]
  exact Functor.OplaxMonoidal.η_eq_of_δ_comp_tensorHom _
    (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S)
    (leftDerivedUpperStar_δ_comp_leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S _ _)

end AlgebraicGeometry.Etale
