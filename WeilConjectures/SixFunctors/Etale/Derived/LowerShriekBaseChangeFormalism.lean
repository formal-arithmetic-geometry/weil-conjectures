/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeProperMate

/-!
# The étale compact-support base change through any compactification

For a cartesian square `g' ≫ f = f' ≫ g` of schemes and finite coefficients `Λ`, the compact-support
base change map `Ex_! : Lg^* Rf_! ⟶ Rf'_! Lg'^*`
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekBaseChangeMap`) is the compact-support exchange
map of the unbounded étale formalism along any compactification `c` of `f` and its base change,
conjugated by the identifications `Lg^* ≅ D(g^*)` and the comparison isomorphisms of
compactifications
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekBaseChangeMap_app_eq_shriekBaseChange`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- The formalism `AlgebraicGeometry.Etale.unboundedCompactSupportFormalism`. -/
local notation "𝔽" => unboundedCompactSupportFormalism Λ

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X}

/-- **`Ex_!` through a compactification**: for a compactification `c` of `f` and a
compactification `c'` of `f'`, the compact-support base change map is the exchange map of the
unbounded étale formalism along `c` and its base change, conjugated by the identifications
`Lg^* ≅ D(g^*)`, `Lg'^* ≅ D(g'^*)` and the comparisons of `c` with the chosen compactification of
`f` and of the base change of `c` with `c'` and with the chosen compactification of `f'`. -/
lemma rightDerivedLowerShriekBaseChangeMap_app_eq_shriekBaseChange [HasCompactification f]
    [HasCompactification f'] [QuasiCompact f] [QuasiCompact f'] (sq : IsPullback g' f' f g)
    (c : Compactification f) (c' : Compactification f')
    (N : DerivedCategoryModule Λ X) :
    (rightDerivedLowerShriekBaseChangeMap Λ sq).app N =
      (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g).hom.app _ ≫
        ((𝔽).pb g).map (((𝔽).shriekIso c (HasCompactification.compactification f)).inv.app N) ≫
        ((𝔽).shriekBaseChangeOfIsPullback sq c).app N ≫
        ((𝔽).shriekIso (c.ofIsPullback sq) c').hom.app _ ≫
        ((𝔽).shriekIso c' (HasCompactification.compactification f')).hom.app _ ≫
        (R(f')_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g').inv.app N) := by
  have hU := congr_app (unboundedCompactSupportFormalism_lowerShriekBaseChange Λ sq) N
  rw [CompactSupportFormalism.lowerShriekBaseChange_eq _ sq c,
    ← CompactSupportFormalism.shriekIso_symm,
    ← CompactSupportFormalism.shriekIso_trans _ (c.ofIsPullback sq) c'] at hU
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom, Iso.trans_hom,
    Category.assoc] at hU
  rw [reassoc_of% hU, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact (Iso.hom_inv_id_app_assoc
    (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g)
    ((R(f)_![ModuleCat.{u + 1} Λ]).obj N) _).symm

/-- **`Ex_!` through a compactification**, as an identity of natural transformations
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekBaseChangeMap_app_eq_shriekBaseChange`). -/
lemma rightDerivedLowerShriekBaseChangeMap_eq_shriekBaseChange [HasCompactification f]
    [HasCompactification f'] [QuasiCompact f] [QuasiCompact f'] (sq : IsPullback g' f' f g)
    (c : Compactification f) (c' : Compactification f') :
    rightDerivedLowerShriekBaseChangeMap Λ sq =
      Functor.whiskerLeft ((𝔽).shriek (HasCompactification.compactification f))
          (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g).hom ≫
        Functor.whiskerRight ((𝔽).shriekIso c (HasCompactification.compactification f)).inv
          ((𝔽).pb g) ≫
        (𝔽).shriekBaseChangeOfIsPullback sq c ≫
        Functor.whiskerLeft ((𝔽).pb g') ((𝔽).shriekIso (c.ofIsPullback sq) c').hom ≫
        Functor.whiskerLeft ((𝔽).pb g')
          ((𝔽).shriekIso c' (HasCompactification.compactification f')).hom ≫
        Functor.whiskerRight
          (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g').inv
          (R(f')_![ModuleCat.{u + 1} Λ]) := by
  ext N
  rw [rightDerivedLowerShriekBaseChangeMap_app_eq_shriekBaseChange Λ sq c c' N]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]

end AlgebraicGeometry.Etale
