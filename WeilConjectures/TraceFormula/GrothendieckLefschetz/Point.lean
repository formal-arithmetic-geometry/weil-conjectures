/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DegreeOne
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.FrobeniusPullback
public import WeilConjectures.SixFunctors.Etale.Derived.Supports
public import WeilConjectures.SixFunctors.Etale.Derived.VerdierBidualityField

/-!
# The trace formula with finite coefficients on a point

If `X ⟶ Spec Ω` is a closed immersion, so that `X` is empty or (`Ω` being a field) isomorphic to
the rational point `Spec Ω`, the trace formula in degree one holds for every proper endomorphism
`h` of `X` over `Ω` (`AlgebraicGeometry.Etale.traceFormulaHolds_of_isClosedImmersion`): both sides
vanish if `X` is empty, and otherwise `h` fixes the unique rational point `x`, an isomorphism; the
pullback along `x` identifies `RΓ_c(X, K)` with the stalk `K_x`
(`AlgebraicGeometry.Etale.trace_correspondenceOperator_eq_of_isIso`), and it carries the operator
`T(ψ)` to the stalk map `ψ_x` (`AlgebraicGeometry.Etale.correspondenceOperator_comp_pullback_eq`).

-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X : Over (Spec (.of Ω))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The pullback along a fixed section intertwines an operator with a stalk map, for abstract
functors: if the pullback `Px : A ⟶ Lx ⋙ B` along `x` is the pullback `Ph : A ⟶ Lh ⋙ A`
along `h` followed by the pullback along `x` and the composition isomorphism
`c : Lx ≅ Lh ⋙ Lx`, then `Px ≫ I` carries `G(Ph ≫ A ψ)` to `G(c ≫ Lx ψ)`. -/
lemma map_pullback_comp_map_eq_aux {C D E : Type*} [Category C] [Category D] [Category E]
    {A : C ⥤ D} {Lh : C ⥤ C} {Lx : C ⥤ D} {B : D ⥤ D} (G : D ⥤ E) (Ph : A ⟶ Lh ⋙ A)
    (Px : A ⟶ Lx ⋙ B) (c : Lx ≅ Lh ⋙ Lx) (I : B ⟶ 𝟭 D) {K : C} (ψ : Lh.obj K ⟶ K)
    (ht : Px.app K = Ph.app K ≫ Px.app (Lh.obj K) ≫ B.map (c.inv.app K)) :
    G.map (Ph.app K ≫ A.map ψ) ≫ G.map (Px.app K ≫ I.app _) =
      G.map (Px.app K ≫ I.app _) ≫ G.map (c.hom.app K ≫ Lx.map ψ) := by
  rw [← G.map_comp, ← G.map_comp]
  congr 1
  have hn := Px.naturality ψ
  have hI := I.naturality (c.hom.app K ≫ Lx.map ψ)
  simp only [Functor.comp_map, Functor.id_map] at hn hI
  simp only [Category.assoc]
  rw [reassoc_of% hn, ← hI, ht]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]

variable {Λ} in
/-- **The pullback along a fixed section carries the operator to the stalk map**: let
`a : X ⟶ s` admit a compactification, `h` be a proper endomorphism of `X` over `s` and `x` a
proper section of `a` fixed by `h`. The pullback along `x` on compactly supported
cohomology, followed by `R(𝟙_s)_! ≅ 𝟭`, intertwines the operator `T(ψ)` of a cohomological
correspondence `ψ : Lh^* K ⟶ K` with the stalk map `ψ_x`. -/
lemma correspondenceOperator_comp_pullback_eq {s X : Scheme.{u}} {a : X ⟶ s} [QuasiCompact a]
    [HasCompactification a] (h : X ⟶ X) [IsProper h] (ha : h ≫ a = a) (x : s ⟶ X) [IsProper x]
    (hxa : x ≫ a = 𝟙 s) (hx : x ≫ h = x)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    correspondenceOperator Λ h ha ψ ≫ (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) s).map
        ((lowerShriekPullbackOfComp Λ x hxa).app K ≫
          (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) s).hom.app _) =
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) s).map
        ((lowerShriekPullbackOfComp Λ x hxa).app K ≫
          (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) s).hom.app _) ≫
        frobeniusStalkMap hx ψ := by
  rw [correspondenceOperator, frobeniusStalkMap,
    ← lowerShriekPullbackOfComp_eq_lowerShriekPullback]
  exact map_pullback_comp_map_eq_aux (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) s)
    (lowerShriekPullbackOfComp Λ h ha) (lowerShriekPullbackOfComp Λ x hxa)
    (leftDerivedUpperStarComp _ x h x hx.symm) (rightDerivedLowerShriekIdIso _ s).hom ψ
    (lowerShriekPullbackOfComp_comp_app Λ x h x hx.symm hxa ha hxa K)

attribute [local instance] DerivedCategory.braidedCategory'

open MonoidalCategory

variable {Λ} in
/-- **The trace formula for a fixed invertible section**: let `a : X ⟶ s` admit a
compactification, `h` be a proper endomorphism of `X` over `s` and `x : s' ⟶ X` an isomorphism
with `x ≫ a` the identification `s' = s`, fixed by `h`. Then the pullback along `x` identifies
`RΓ_c(X, K)` with the stalk `K_x` and carries `T(ψ)` to `ψ_x`, so that
`tr(T(ψ)) = tr(ψ_x)`. -/
lemma trace_correspondenceOperator_eq_of_isIso {s s' X : Scheme.{u}} (e : s' = s) {a : X ⟶ s}
    [QuasiCompact a] [HasCompactification a] (h : X ⟶ X) [IsProper h] (ha : h ≫ a = a)
    (x : s' ⟶ X) [IsIso x] (hxa : x ≫ a = eqToHom e) (hx : x ≫ h = x)
    {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K)]
    [HasRightDual ((geometricStalk Λ x).obj K)] :
    trace (correspondenceOperator Λ h ha ψ) =
      trace (X := (geometricStalk Λ x).obj K) (frobeniusStalkMap hx ψ) := by
  subst e
  rw [eqToHom_refl] at hxa
  have : HasCompactification (x ≫ a) := HasCompactification.of_eq hxa.symm
  have : QuasiCompact (x ≫ a) := by
    rw [hxa]
    infer_instance
  have := isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isUniversalHomeomorphism Λ x K
  have : IsIso ((lowerShriekPullbackOfComp Λ x hxa).app K) := by
    rw [pullbackOfComp_app (lowerShriekPullbackOfComp Λ x hxa)
      (derivedUpperStarLowerStarAdjunction _ x)
      (rightDerivedLowerShriekIsoRightDerivedLowerStar _ x)
      (rightDerivedLowerShriekCompIso Λ x a) (rightDerivedLowerShriekCongrIso Λ hxa) rfl K]
    infer_instance
  refine trace_eq_of_iso (X := (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K)
    (X' := (geometricStalk Λ x).obj K) ((rightDerivedGlobalSections _ s').mapIso
    (asIso ((lowerShriekPullbackOfComp Λ x hxa).app K) ≪≫
      (rightDerivedLowerShriekIdIso _ s').app _)) _ _ ?_
  rw [Functor.mapIso_hom, Iso.trans_hom, asIso_hom, Iso.app_hom]
  exact correspondenceOperator_comp_pullback_eq h ha x hxa hx ψ

/-- **The trace formula on a point**: if `X ⟶ Spec Ω` is a closed immersion, so that `X` is empty
or a point, the trace formula in degree one with finite coefficients holds for every proper
endomorphism `h` of `X` over `Ω`. -/
theorem traceFormulaHolds_of_isClosedImmersion [IsClosedImmersion X.hom] (h : X ⟶ X)
    [IsProper h.left] : TraceFormulaHolds Λ h := by
  intro K _ ψ _ hK
  rcases isEmpty_or_nonempty X.left with hX | ⟨⟨x₀⟩⟩
  · have hz : IsZero ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) X.hom).obj K) :=
      Functor.map_isZero (rightDerivedGlobalSections _ _) (Functor.map_isZero R(X.hom)_![_]
        (isZero_derivedCategory_of_isEmpty _ X.left K))
    have : IsEmpty {x : RationalPoint X // x ≫ h = x} :=
      ⟨fun x ↦ hX.elim (x.val.left (IsLocalRing.closedPoint Ω))⟩
    rw [finsum_of_isEmpty, hz.eq_of_src (correspondenceOperator Λ h.left (Over.w h) ψ) 0]
    simp [MonoidalCategory.trace]
  · have : Surjective X.hom := ⟨fun _ ↦ ⟨x₀, Subsingleton.elim _ _⟩⟩
    have := isIso_of_isClosedImmersion_of_surjective X.hom
    have hext (x y : RationalPoint X) : x = y := by
      ext
      rw [← cancel_mono X.hom, Over.w x, Over.w y]
    let pt : RationalPoint X := Over.homMk (inv X.hom)
    have : IsIso pt.left := inferInstanceAs (IsIso (inv X.hom))
    rw [finsum_eq_single _ (⟨pt, hext _ _⟩ : {x : RationalPoint X // x ≫ h = x})
      fun x hx ↦ (hx (Subtype.ext (hext _ _))).elim]
    let : HasRightDual ((geometricStalk Λ pt.left).obj K) := hK ⟨pt, hext _ _⟩
    exact trace_correspondenceOperator_eq_of_isIso (s' := (point Ω).left) rfl h.left (Over.w h)
      pt.left (Over.w pt)
      (left_comp_left_eq_of_comp_eq (hext _ _)) ψ

end AlgebraicGeometry.Etale
