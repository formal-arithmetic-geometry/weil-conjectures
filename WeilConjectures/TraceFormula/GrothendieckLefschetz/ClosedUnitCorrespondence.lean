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
import WeilConjectures.Tactic.HEqCongr
import WeilConjectures.Tactic.TransportExact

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

-- The proofs in this file were developed with the default transparency settings.
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 1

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
`rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq`:
the identifications `Rf_! ≅ Rf_*` of proper morphisms are compatible with the composition
isomorphisms. -/
@[reassoc]
lemma map_isoRightDerivedLowerStar_inv_app_comp_rightDerivedLowerShriekCompIso_inv_app
    (r : S ⟶ S') (f' : S' ⟶ T) (f : S ⟶ T) (h : r ≫ f' = f) [IsProper r] [IsProper f']
    [IsProper f] [hr : HasCompactification r] [hf' : HasCompactification f']
    [hf : HasCompactification f] [hrf : HasCompactification (r ≫ f')]
    (P : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    R((f')_*[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar _ r).inv.app P) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f').inv.app
        ((R(r)_![ModuleCat.{u + 1} Λ]).obj P) ≫
      (rightDerivedLowerShriekCompIso Λ r f').inv.app P ≫
      (rightDerivedLowerShriekCongrIso Λ h).hom.app P =
    (rightDerivedLowerStarCompIsoOfComp _ r f' f h).hom.app P ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f).inv.app P := by
  obtain rfl : hr = HasCompactification.of_isProper r := Subsingleton.elim _ _
  obtain rfl : hf' = HasCompactification.of_isProper f' := Subsingleton.elim _ _
  obtain rfl : hf = HasCompactification.of_isProper f := Subsingleton.elim _ _
  obtain rfl : hrf = HasCompactification.of_isProper (r ≫ f') := Subsingleton.elim _ _
  have E := rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar_of_eq Λ r f' f h P
  rw [← cancel_epi ((rightDerivedLowerShriekCongrIso Λ h).inv.app P ≫
      (rightDerivedLowerShriekCompIso Λ r f').hom.app P ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f').hom.app _ ≫
      R((f')_*[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar _ r).hom.app P))]
  conv_rhs => rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% E]
  simp

omit [Finite Λ] in
/-- **Coherence of the composition isomorphisms around a relative Frobenius**, with the
intermediate objects left implicit: for a commutative
square `p ≫ f = f' ≫ φ_T` and `r` with `r ≫ p = φ_S`, `r ≫ f' = f`, the two identifications
`Lr^* Lf'^* Lφ_T^* M ≅ Lφ_S^* Lf^* M`, through the square isomorphism and through
`Lf^* Lφ_T^* ≅ L(f ≫ φ_T)^* = L(φ_S ≫ f)^* ≅ Lφ_S^* Lf^*`, agree. -/
lemma leftDerivedUpperStarComp_hom_app_comp_map_derivedSquareUpperStarIso_hom_app'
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
    Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [reassoc_of% h₂, Iso.hom_inv_id_app]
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
        (X := (L((f')^*[ModuleCat.{u + 1} Λ])).obj ((L((φT)^*[ModuleCat.{u + 1} Λ])).obj M))
        (Y := (L((p)^*[ModuleCat.{u + 1} Λ])).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj M))
        ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq).hom.app M) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r p φS hrp.symm).inv.app
        (L((f)^*[ModuleCat.{u + 1} Λ]).obj M) =
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) f φT).inv.app M ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) φS f (f ≫ φT)
        (by rw [← hrp, Category.assoc, sq.w, ← Category.assoc, hrf])).hom.app M :=
  leftDerivedUpperStarComp_hom_app_comp_map_derivedSquareUpperStarIso_hom_app' Λ sq r hrp hrf M

/-- **The Frobenius comparison of a proper morphism and the unit**: for a cartesian square
`p ≫ f = f' ≫ φ_T` of proper morphisms and a proper universal homeomorphism `r` with
`r ≫ p = φ_S` and `r ≫ f' = f`, the Frobenius comparison `θ` composed with `Lφ_T^*` of the unit
`M ⟶ Rf_* Lf^* M ≅ Rf_! Lf^* M` is the unit at `Lφ_T^* M` followed by
`Lf^* Lφ_T^* M ≅ L(f ≫ φ_T)^* M = L(φ_S ≫ f)^* M ≅ Lφ_S^* Lf^* M`. -/
theorem map_unit_comp_lowerShriekFrobeniusComparison_hom_app_of_isProper {φS : S ⟶ S} {φT : T ⟶ T}
    {f : S ⟶ T} {p : S' ⟶ S} {f' : S' ⟶ T} [IsProper f] [IsProper f'] (sq : IsPullback p f' f φT)
    (r : S ⟶ S') [IsProper r] [IsUniversalHomeomorphism r] (hrp : r ≫ p = φS)
    (hrf : r ≫ f' = f)
    (M : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    L((φT)^*[ModuleCat.{u + 1} Λ]).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app M ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f).inv.app
            (L((f)^*[ModuleCat.{u + 1} Λ]).obj M)) ≫
      (lowerShriekFrobeniusComparison Λ sq r hrp hrf).hom.app
        (L((f)^*[ModuleCat.{u + 1} Λ]).obj M) =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app
        (L((φT)^*[ModuleCat.{u + 1} Λ]).obj M) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f).inv.app
        (L((f)^*[ModuleCat.{u + 1} Λ]).obj (L((φT)^*[ModuleCat.{u + 1} Λ]).obj M)) ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r f' f hrf.symm).hom.app
            (L((φT)^*[ModuleCat.{u + 1} Λ]).obj M) ≫
          L((r)^*[ModuleCat.{u + 1} Λ]).map
            (X := (L((f')^*[ModuleCat.{u + 1} Λ])).obj ((L((φT)^*[ModuleCat.{u + 1} Λ])).obj M))
            (Y := (L((p)^*[ModuleCat.{u + 1} Λ])).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj M))
            ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).hom.app M) ≫
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r p φS hrp.symm).inv.app
            (L((f)^*[ModuleCat.{u + 1} Λ]).obj M)) := by
  have : HasCompactification (r ≫ f') := .of_eq hrf.symm
  have : QuasiCompact (r ≫ f') := by
    rw [hrf]
    infer_instance
  rw [lowerShriekFrobeniusComparison_hom_app]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [← Category.assoc, map_unit_comp_rightDerivedLowerShriekBaseChangeMap_app, Category.assoc]
  have hN := (lowerShriekPullbackOfComp Λ r hrf).naturality
    (X := (L((f')^*[ModuleCat.{u + 1} Λ])).obj ((L((φT)^*[ModuleCat.{u + 1} Λ])).obj M))
    (Y := (L((p)^*[ModuleCat.{u + 1} Λ])).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj M))
    ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).hom.app M)
  rw [Functor.comp_map] at hN
  rw [reassoc_of% hN, lowerShriekPullbackOfComp_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp]
  rw [← (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f').inv.naturality_assoc]
  rw [← (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f').inv.naturality_assoc]
  -- S5
  rw [map_isoRightDerivedLowerStar_inv_app_comp_rightDerivedLowerShriekCompIso_inv_app_assoc]
  -- S6
  rw [← (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f).inv.naturality,
    ← (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f).inv.naturality]
  -- S8
  simp only [derivedUpperStarLowerStarAdjunction_unit_app_eq_of_comp Λ r f' f hrf, Category.assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]

/-- **The Frobenius comparison of a proper morphism and the unit**, for arbitrary instances of
`HasCompactification` and `QuasiCompact` on `f` and `f'`: see
`AlgebraicGeometry.Etale.map_unit_comp_lowerShriekFrobeniusComparison_hom_app_of_isProper`. -/
@[reassoc]
theorem map_unit_comp_lowerShriekFrobeniusComparison_hom_app {φS : S ⟶ S} {φT : T ⟶ T}
    {f : S ⟶ T} {p : S' ⟶ S} {f' : S' ⟶ T} [IsProper f] [IsProper f']
    {hf : HasCompactification f} {qf : QuasiCompact f} {hf' : HasCompactification f'}
    {qf' : QuasiCompact f'} (sq : IsPullback p f' f φT) (r : S ⟶ S') {hr : IsProper r}
    {hr' : IsUniversalHomeomorphism r} (hrp : r ≫ p = φS) (hrf : r ≫ f' = f)
    (M : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    L((φT)^*[ModuleCat.{u + 1} Λ]).map
        ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app M ≫
          (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f).inv.app
            (L((f)^*[ModuleCat.{u + 1} Λ]).obj M)) ≫
      (lowerShriekFrobeniusComparison Λ sq r hrp hrf).hom.app
        (L((f)^*[ModuleCat.{u + 1} Λ]).obj M) =
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app
        (L((φT)^*[ModuleCat.{u + 1} Λ]).obj M) ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ f).inv.app
        (L((f)^*[ModuleCat.{u + 1} Λ]).obj (L((φT)^*[ModuleCat.{u + 1} Λ]).obj M)) ≫
      (R(f)_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r f' f hrf.symm).hom.app
            (L((φT)^*[ModuleCat.{u + 1} Λ]).obj M) ≫
          L((r)^*[ModuleCat.{u + 1} Λ]).map
            (X := (L((f')^*[ModuleCat.{u + 1} Λ])).obj ((L((φT)^*[ModuleCat.{u + 1} Λ])).obj M))
            (Y := (L((p)^*[ModuleCat.{u + 1} Λ])).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj M))
            ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.toCommSq).hom.app M) ≫
          (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r p φS hrp.symm).inv.app
            (L((f)^*[ModuleCat.{u + 1} Λ]).obj M)) := by
  obtain rfl : hf = HasCompactification.of_isProper f := Subsingleton.elim _ _
  obtain rfl : hf' = HasCompactification.of_isProper f' := Subsingleton.elim _ _
  obtain rfl : qf = @instQuasiCompactOfUniversallyClosed _ _ f IsProper.toUniversallyClosed :=
    Subsingleton.elim _ _
  obtain rfl : qf' = @instQuasiCompactOfUniversallyClosed _ _ f' IsProper.toUniversallyClosed :=
    Subsingleton.elim _ _
  exact map_unit_comp_lowerShriekFrobeniusComparison_hom_app_of_isProper Λ sq r hrp hrf M

omit [Finite Λ] in
/-- The derived pullbacks along equal endomorphisms are intertwined by `eqToHom`. -/
lemma leftDerivedUpperStar_map_comp_eqToHom {g g' : S ⟶ S} (e : g = g')
    {A B : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (v : A ⟶ B) :
    L((g)^*[ModuleCat.{u + 1} Λ]).map v ≫
        eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj B) e) =
      eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj A) e) ≫
        L((g')^*[ModuleCat.{u + 1} Λ]).map v := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

omit [Finite Λ] in
/-- The comparison underlying `AlgebraicGeometry.Etale.lowerShriekClosedUnit_comp_eq`, for an
arbitrary commutative square `p ≫ ι = f' ≫ g`, a morphism `r` with `r ≫ p = g'` and `r ≫ f' = ι`,
and endomorphisms `g = Φ`, `g' = φ` with `ι ≫ Φ = φ ≫ ι`: the unit
`K ⟶ Rι_* Lι^* K ≅ Rι_! Lι^* K` composed with `ψ` is the unit at `LΦ^* K`, followed by the
composition isomorphisms around `r` and the restriction of `ψ`. -/
lemma comp_unit_app_comp_inv_app_eq {Φ g : T ⟶ T} {φ g' : S ⟶ S} (ι : S ⟶ T) [IsProper ι]
    {hι : HasCompactification ι} {p : S' ⟶ S} {f' : S' ⟶ T} (sq : CommSq p f' ι g) (r : S ⟶ S')
    (hrp : r ≫ p = g') (hrf : r ≫ f' = ι) (e : Φ = g) (e' : g' = φ) (hφ : ι ≫ Φ = φ ≫ ι)
    {K : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((Φ)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    ψ ≫ (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι).unit.app K ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar _ ι).inv.app
          ((L((ι)^*[ModuleCat.{u + 1} Λ])).obj K) =
      eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj K) e) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) ι).unit.app
          ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar _ ι).inv.app
          ((L((ι)^*[ModuleCat.{u + 1} Λ])).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K)) ≫
        (R(ι)_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r f' ι hrf.symm).hom.app
              (L((g)^*[ModuleCat.{u + 1} Λ]).obj K) ≫
            L((r)^*[ModuleCat.{u + 1} Λ]).map
              (X := (L((f')^*[ModuleCat.{u + 1} Λ])).obj ((L((g)^*[ModuleCat.{u + 1} Λ])).obj K))
              (Y := (L((p)^*[ModuleCat.{u + 1} Λ])).obj ((L((ι)^*[ModuleCat.{u + 1} Λ])).obj K))
              ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq).hom.app K) ≫
            (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) r p g' hrp.symm).inv.app
              (L((ι)^*[ModuleCat.{u + 1} Λ]).obj K)) ≫
        (R(ι)_![ModuleCat.{u + 1} Λ]).map
          (eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj
            ((L((ι)^*[ModuleCat.{u + 1} Λ])).obj K)) e') ≫ upperStarRestrict ι hφ ψ) := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp]
  rw [leftDerivedUpperStarComp_hom_app_comp_map_derivedSquareUpperStarIso_hom_app Λ sq r hrp hrf K]
  rw [← Adjunction.unit_naturality_assoc]
  have hn := (rightDerivedLowerShriekIsoRightDerivedLowerStar _ ι).inv.naturality
    (X := (L((ι)^*[ModuleCat.{u + 1} Λ])).obj ((L((Φ)^*[ModuleCat.{u + 1} Λ])).obj K))
    (Y := (L((ι)^*[ModuleCat.{u + 1} Λ])).obj K) ((L((ι)^*[ModuleCat.{u + 1} Λ])).map ψ)
  rw [hn, upperStarRestrict]
  simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app_assoc]

end General

variable {Ω : Type u} [Field Ω] {X Z : Over (Spec (.of Ω))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  (ΦX : X ⟶ X) (ΦZ : Z ⟶ Z) [IsFinite ΦX.left] [IsUniversalHomeomorphism ΦX.left]
  [IsFinite ΦZ.left] [IsUniversalHomeomorphism ΦZ.left]

attribute [local instance] HasCompactification.of_over

omit [LocallyOfFiniteType X.hom] in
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
  have hU : lowerShriekClosedUnit Λ i.left K =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i.left).unit.app K ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar _ i.left).inv.app
          ((L((i.left)^*[ModuleCat.{u + 1} Λ])).obj K) := by
    rewrite [lowerShriekClosedUnit]
    heq_congr
  rw [hU, lowerShriekFrobeniusCorrespondence, lowerShriekFrobeniusComparisonIterate,
    ← Category.assoc (L((ΦX.left)^*[ModuleCat.{u + 1} Λ]).map _),
    leftDerivedUpperStar_map_comp_eqToHom Λ (ProEtale.iterateHom_one ΦX.left).symm,
    Category.assoc, map_unit_comp_lowerShriekFrobeniusComparison_hom_app_assoc]
  transport_exact comp_unit_app_comp_inv_app_eq Λ i.left (hι := inferInstance)
    (IsPullback.of_hasPullback (ProEtale.iterateHom ΦX.left 1) i.left).flip.toCommSq
    (relativeFrobenius i.left (ProEtale.iterateHom ΦZ.left 1) (ProEtale.iterateHom ΦX.left 1)
      (iterateHom_left_comp_left ΦZ ΦX hi 1)) (relativeFrobenius_snd ..)
    (relativeFrobenius_fst ..) (ProEtale.iterateHom_one ΦX.left).symm
    (ProEtale.iterateHom_one ΦZ.left) (congrArg CommaMorphism.left hi).symm ψ

end AlgebraicGeometry.Etale
