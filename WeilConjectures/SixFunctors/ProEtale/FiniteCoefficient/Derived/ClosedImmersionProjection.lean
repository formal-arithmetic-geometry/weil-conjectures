/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerStarProjection
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Localization
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapIsIso
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.FlatModuleCat

/-!
# The projection formula for a closed immersion

Let `i : Z ⟶ X` be a closed immersion into a noetherian scheme. The projection map
`Ri_* M ⊗ᴸ L ⟶ Ri_*(M ⊗ᴸ Li^* L)` (`AlgebraicGeometry.ProEtale.rightDerivedLowerStarProjectionMap`)
is an isomorphism for all `M` in `D(Z_proét)` and `L` in `D(X_proét)`, with no boundedness,
constructibility or Tor-finiteness assumption.

Since `Ri_*` is fully faithful, the counit of `Li^* ⊣ Ri_*` is invertible, and it suffices that
the unit is invertible at `Ri_* M ⊗ᴸ L`. The restriction of `Ri_* M ⊗ᴸ L` to the open complement
`j : U ⟶ X` of `i` is `Lj^* Ri_* M ⊗ᴸ Lj^* L = 0`, so `Ri_* M ⊗ᴸ L` lies in the essential image of
`Ri_*` (`AlgebraicGeometry.ProEtale.rightDerivedFunctor_lowerStar_essImage_of_isZero`), on which
the unit is invertible.

## Main statements

* `AlgebraicGeometry.ProEtale.isIso_rightDerivedLowerStarProjectionMap_of_isClosedImmersion`
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace ProEtale

variable (R : Type (u + 1)) [CommRing R] {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The counit `Li^* Ri_* ⟶ 𝟭` of the derived adjunction along a closed immersion is an
isomorphism, since `Ri_*` is fully faithful. -/
instance isIso_derivedUpperStarLowerStarAdjunction_counit_of_isClosedImmersion :
    IsIso (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} R) i).counit :=
  (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} R) i).counit_isIso_of_R_fully_faithful
/-- For a closed immersion `i : Z ⟶ X` into a noetherian scheme, the unit of `Li^* ⊣ Ri_*` is an
isomorphism at `Ri_* M ⊗ᴸ L`: the restriction of `Ri_* M ⊗ᴸ L` to the open complement of `i` is
zero, so `Ri_* M ⊗ᴸ L` lies in the essential image of `Ri_*`. -/
theorem isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isClosedImmersion [IsNoetherian X]
    (M : DerivedCategory (Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} R)))
    (L : DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} R))) :
    IsIso ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} R) i).unit.app
      (((-⊗ᴸ-(X)[ModuleCat.{u + 1} R]).obj (R((i)_*[ModuleCat.{u + 1} R]).obj M)).obj L)) := by
  let U : X.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hij : IsCompl (Set.range i.base) (Set.range U.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact isCompl_compl
  let adj := derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} R) i
  let Y := ((-⊗ᴸ-(X)[ModuleCat.{u + 1} R]).obj (R((i)_*[ModuleCat.{u + 1} R]).obj M)).obj L
  have hY : IsZero (D((U.ι)^*[ModuleCat.{u + 1} R]).obj Y) := by
    have h₀ : IsZero (L((U.ι)^*[ModuleCat.{u + 1} R]).obj (R((i)_*[ModuleCat.{u + 1} R]).obj M)) :=
      (isZero_mapDerivedCategoryUpperStar_obj_rightDerivedFunctor_lowerStar i U.ι hij M).of_iso
        ((leftDerivedUpperStarIsoMapDerivedCategory _ U.ι).app _)
    have h₁ : IsZero ((-⊗ᴸ-(U.toScheme)[ModuleCat.{u + 1} R]).obj
        (L((U.ι)^*[ModuleCat.{u + 1} R]).obj (R((i)_*[ModuleCat.{u + 1} R]).obj M)) |>.obj
          (L((U.ι)^*[ModuleCat.{u + 1} R]).obj L)) := by
      simp only [derivedTensor, MonoidalCategory.curriedTensor_obj_obj]
      rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, h₀.eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.zero_whiskerRight]
    exact (h₁.of_iso (leftDerivedUpperStarTensorIso _ U.ι _ L)).of_iso
      ((leftDerivedUpperStarIsoMapDerivedCategory _ U.ι).app Y).symm
  obtain ⟨N, ⟨e⟩⟩ := rightDerivedFunctor_lowerStar_essImage_of_isZero i U.ι hij hY
  have : IsIso (adj.unit.app ((R((i)_*[ModuleCat.{u + 1} R])).obj N)) := by
    have h := adj.right_triangle_components N
    have : IsIso (adj.unit.app ((R((i)_*[ModuleCat.{u + 1} R])).obj N) ≫
        (R((i)_*[ModuleCat.{u + 1} R])).map (adj.counit.app N)) := by
      rw [h]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ ((R((i)_*[ModuleCat.{u + 1} R])).map (adj.counit.app N))
  exact (NatTrans.isIso_app_iff_of_iso adj.unit e).1 inferInstance

/-- **The projection formula for a closed immersion.** For a closed immersion `i : Z ⟶ X` into
a noetherian scheme, the projection map `Ri_* M ⊗ᴸ L ⟶ Ri_*(M ⊗ᴸ Li^* L)` is an isomorphism for
all `M` in `D(Z_proét)` and `L` in `D(X_proét)`. -/
theorem isIso_rightDerivedLowerStarProjectionMap_of_isClosedImmersion [IsNoetherian X]
    (M : DerivedCategory (Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} R)))
    (L : DerivedCategory (Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} R))) :
    IsIso (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} R) i).app M).app L) :=
  have := isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isClosedImmersion R i M L
  (derivedUpperStarLowerStarAdjunction _ i).isIso_rightAdjointProjectionMap_app_app_of_isIso_unit
    _ M L

end ProEtale

end AlgebraicGeometry
