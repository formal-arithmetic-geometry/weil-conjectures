/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalizationTriangle
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativeFrobenius
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekLowerStarExchange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarCompCoherence

/-!
# The closed unit and pushforwards of Frobenius correspondences

Let `i : Z ⟶ X` be a closed immersion of separated schemes of finite type over a field,
compatible with finite universal homeomorphisms `Φ_Z`, `Φ_X`. For a correspondence
`ψ : LΦ_X^* K ⟶ K` with finite coefficients, the unit `K ⟶ Ri_! Li^* K`
(`AlgebraicGeometry.Etale.lowerShriekClosedUnit`) intertwines `ψ` with the pushforward
`ψ'_Z = Ri_! ψ_{|Z} ∘ θ_{i,1}` (`AlgebraicGeometry.Etale.lowerShriekFrobeniusCorrespondence`)
of the restriction of `ψ` to `Z`.

## Main statements

- `AlgebraicGeometry.Etale.lowerShriekClosedUnit_comp_eq`
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

section General

variable {S T S' : Scheme.{u}}

omit [Finite Λ] in
/-- The unit of `Lf^* ⊣ Rf_*` for `f = r ≫ f'` is the unit of the composite adjunction
`Lf'^* ⋙ Lr^* ⊣ Rr_* ⋙ Rf'_*`, through the composition isomorphisms. -/
lemma derivedUpperStarLowerStarAdjunction_unit_app_eq_of_comp (r : S ⟶ S') (f' : S' ⟶ T)
    (f : S ⟶ T) (h : r ≫ f' = f)
    (Q : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app Q =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f').unit.app Q ≫
        R((f')_*[ModuleCat.{u + 1} Λ]).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) r).unit.app
            (L((f')^*[ModuleCat.{u + 1} Λ]).obj Q)) ≫
        (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) r f' f h).hom.app _ ≫
        R((f)_*[ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r f' f h.symm).inv.app Q) := by
  have := unit_conjugateEquiv
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f').comp
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) r))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r f' f h.symm).hom Q
  rw [Adjunction.comp_unit_app] at this
  rw [rightDerivedLowerStarCompIsoOfComp, conjugateIsoEquiv_apply_hom]
  simp only [Category.assoc] at this ⊢
  rw [reassoc_of% this, ← Functor.map_comp, Iso.hom_inv_id_app]
  simp

/-- The inverse form of
`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq`:
the identifications `Rf_! ≅ Rf_*` of proper morphisms are compatible with the composition
isomorphisms. -/
@[reassoc]
lemma map_isoRightDerivedLowerStar_inv_app_comp_rightDerivedLowerShriekCompIso_inv_app
    (r : S ⟶ S') (f' : S' ⟶ T) (f : S ⟶ T) (h : r ≫ f' = f) [IsProper r] [IsProper f']
    [IsProper f]
    (P : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    R((f')_*[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar _ r).inv.app P) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f').inv.app
        ((R(r)_![ModuleCat.{u + 1} Λ]).obj P) ≫
      (rightDerivedLowerShriekCompIso Λ r f').inv.app P ≫
      (rightDerivedLowerShriekCongrIso Λ h).hom.app P =
    (rightDerivedLowerStarCompIsoOfComp _ r f' f h).hom.app P ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f).inv.app P := by
  have E := rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq Λ r f' f h P
  rw [← cancel_epi ((rightDerivedLowerShriekCongrIso Λ h).inv.app P ≫
      (rightDerivedLowerShriekCompIso Λ r f').hom.app P ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f').hom.app _ ≫
      R((f')_*[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar _ r).hom.app P))]
  conv_rhs => rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% E]
  simp

omit [Finite Λ] in
/-- **Coherence of the composition isomorphisms around a relative Frobenius**: for a commutative
square `p ≫ f = f' ≫ φ_T` and `r` with `r ≫ p = φ_S`, `r ≫ f' = f`, the two identifications
`Lr^* Lf'^* Lφ_T^* M ≅ Lφ_S^* Lf^* M`, through the square isomorphism and through
`Lf^* Lφ_T^* ≅ L(f ≫ φ_T)^* = L(φ_S ≫ f)^* ≅ Lφ_S^* Lf^*`, agree. -/
lemma leftDerivedUpperStarComp_hom_app_comp_map_derivedSquareUpperStarIso_hom_app
    {φS : S ⟶ S} {φT : T ⟶ T} {f : S ⟶ T} {p : S' ⟶ S} {f' : S' ⟶ T} (sq : CommSq p f' f φT)
    (r : S ⟶ S') (hrp : r ≫ p = φS) (hrf : r ≫ f' = f)
    (M : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r f' f hrf.symm).hom.app
        (L((φT)^*[ModuleCat.{u + 1} Λ]).obj M) ≫
      L((r)^*[ModuleCat.{u + 1} Λ]).map
        ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq).hom.app M) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r p φS hrp.symm).inv.app
        (L((f)^*[ModuleCat.{u + 1} Λ]).obj M) =
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f φT).inv.app M ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φS f (f ≫ φT)
        (by rw [← hrp, Category.assoc, sq.w, ← Category.assoc, hrf])).hom.app M := by
  have h₁ := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) r f' φT f (p ≫ f)
    (f ≫ φT) hrf.symm sq.w rfl M
  have h₂ := leftDerivedUpperStarComp_assoc'_app (ModuleCat.{u + 1} Λ) r p f φS (p ≫ f)
    (f ≫ φT) hrp.symm rfl (by rw [← hrp, Category.assoc, sq.w, ← Category.assoc, hrf]) M
  rw [← cancel_epi ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f φT).hom.app M),
    Iso.hom_inv_id_app_assoc, derivedSquareUpperStarIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.map_comp, ← reassoc_of% h₁, Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app_assoc, reassoc_of% h₂, Iso.hom_inv_id_app]
  simp

end General

variable {Ω : Type u} [Field Ω] {X Z : Over (Spec (.of Ω))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  (ΦX : X ⟶ X) (ΦZ : Z ⟶ Z) [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left]
  [IsFinite ΦZ.left] [IsUniversalHomeomorphism ΦZ.left]

attribute [local instance] HasCompactification.of_over

/-- **The closed unit intertwines a correspondence with the pushforward of its restriction**: for
a closed immersion `i : Z ⟶ X` with `Φ_Z ≫ i = i ≫ Φ_X` and a correspondence
`ψ : LΦ_X^* K ⟶ K`, the unit `K ⟶ Ri_! Li^* K` is compatible with `ψ` and with the pushforward
`ψ'_Z = Ri_! ψ_{|Z} ∘ θ_{i,1}` of the restriction `ψ_{|Z}` of `ψ`. -/
theorem lowerShriekClosedUnit_comp_eq {i : Z ⟶ X} (hi : ΦZ ≫ i = i ≫ ΦX)
    [IsClosedImmersion i.left]
    {K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    ψ ≫ lowerShriekClosedUnit Λ i.left K =
      L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).map (lowerShriekClosedUnit Λ i.left K) ≫
        lowerShriekFrobeniusCorrespondence Λ ΦZ ΦX hi
          (upperStarRestrict _ (congrArg CommaMorphism.left hi).symm ψ) := by
  sorry

end AlgebraicGeometry.Etale
