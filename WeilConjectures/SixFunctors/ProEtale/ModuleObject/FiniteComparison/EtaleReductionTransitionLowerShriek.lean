/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionLowerShriekSquares
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionUpperShriek

/-!
# The change of level of the reduction comparisons for `Rf_!`

Write `red_m` for the reduction modulo `ℓᵐ` of bounded constructible `𝒪_E`-complexes read on the
étale site (`ProEtale.CondensedRing.etaleReduction`), `β : Ψ(red_{n+1} K) ≅ red_n K`
(`ProEtale.CondensedRing.etaleReductionExtendScalarsIso`) for the change of level
`Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ`, and `γ_f : Rf_! ⋙ red ≅ red ⋙ Rf_!` for the reduction
comparisons of `Rf_!`. Given a comparison `θ : Rf_! ⋙ Ψ ⟶ Ψ ⋙ Rf_!`, say that `γ_f` is
*compatible with the change of level* if, for every `M`,
`Ψ(γ_f⁻¹) ≫ β = θ ≫ Rf_!(β) ≫ γ_f⁻¹` (at levels `n + 1` and `n`).

This file shows:

* for an open immersion `j`, `γ_j` (`etaleReductionLowerShriekIsoOfIsOpenImmersion`) is
  compatible with the change of level for the commutation `Rj_! ⋙ Ψ ≅ Ψ ⋙ Rj_!`
  (`Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion`), as soon as the reduction
  comparisons of the pullback `j^*` (`etaleReductionUpperStarIso`) are compatible with `β` and
  with the commutation of `Ψ` with `Lj^*`
  (`map_etaleReductionLowerShriekIsoOfIsOpenImmersion_inv_app_comp_of_upperStar`);
* compatibility is preserved by composition
  (`ProEtale.CondensedRing.map_etaleReductionLowerShriekIsoOfComp_inv_app_comp`), hence holds for
  the comparison `etaleReductionLowerShriekIsoOfCompactification` of a compactification
  `f = p ∘ i` as soon as it holds for `i` and for the proper `p`
  (`map_etaleReductionLowerShriekIsoOfCompactification_inv_app_comp_of_upperStar`).

The arguments are computations in plain categories:
`CategoryTheory.app_comp_map_app_comp_eq_of_mateEquiv` (the converse of
`CategoryTheory.mateEquiv_app_comp_mateEquiv_app_comp_eq`) and
`CategoryTheory.TwoSquare.map_app_comp_app_eq_hComp`.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace CategoryTheory

section Mates

variable {I₁ I₂ A₁ A₂ B₁ B₂ : Type*} [Category I₁] [Category I₂] [Category A₁] [Category A₂]
  [Category B₁] [Category B₂] {L : I₁ ⥤ I₂} {R : I₂ ⥤ I₁} {L' : A₁ ⥤ A₂} {R' : A₂ ⥤ A₁}
  {L'' : B₁ ⥤ B₂} {R'' : B₂ ⥤ B₁} (adj : L ⊣ R) (adj' : L' ⊣ R') (adj'' : L'' ⊣ R'')
  {r₁ : I₁ ⥤ A₁} {r₂ : I₂ ⥤ A₂} {s₁ : I₁ ⥤ B₁} {s₂ : I₂ ⥤ B₂} {Ψ₁ : A₁ ⥤ B₁} {Ψ₂ : A₂ ⥤ B₂}

/-- **Squares compatible with a change of coefficients, from their transposes.** Let
`w : r₁ ⋙ L' ⟶ L ⋙ r₂`, `w' : s₁ ⋙ L'' ⟶ L ⋙ s₂` and `d : Ψ₁ ⋙ L'' ⟶ L' ⋙ Ψ₂` be squares whose
transposes under the adjunctions `L ⊣ R`, `L' ⊣ R'`, `L'' ⊣ R''` are compatible with
`β_i : r_i ⋙ Ψ_i ≅ s_i`. Then `d ≫ Ψ₂(w) ≫ β₂ = L''(β₁) ≫ w'`. This is the converse of
`CategoryTheory.mateEquiv_app_comp_mateEquiv_app_comp_eq`. -/
lemma app_comp_map_app_comp_eq_of_mateEquiv (γ : L ⋙ r₂ ≅ r₁ ⋙ L')
    (γ' : L ⋙ s₂ ≅ s₁ ⋙ L'') (d : TwoSquare Ψ₁ L' L'' Ψ₂) (β₁ : r₁ ⋙ Ψ₁ ≅ s₁)
    (β₂ : r₂ ⋙ Ψ₂ ≅ s₂)
    (h : ∀ K, Ψ₁.map ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ γ.inv)).app K) ≫
        (mateEquiv adj' adj'' d).app (r₂.obj K) ≫ R''.map (β₂.hom.app K) =
      β₁.hom.app (R.obj K) ≫ (mateEquiv adj adj'' (TwoSquare.mk _ _ _ _ γ'.inv)).app K)
    (M : I₁) :
    d.app (r₁.obj M) ≫ Ψ₂.map (γ.inv.app M) ≫ β₂.hom.app (L.obj M) =
      L''.map (β₁.hom.app M) ≫ γ'.inv.app M := by
  apply (adj''.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Functor.comp_obj]
  have hd := unit_mateEquiv adj' adj'' d (r₁.obj M)
  have hw := unit_mateEquiv adj adj' (TwoSquare.mk _ _ _ _ γ.inv) M
  have hw' := unit_mateEquiv adj adj'' (TwoSquare.mk _ _ _ _ γ'.inv) M
  have hn := (mateEquiv adj' adj'' d).naturality (γ.inv.app M)
  have hβ := β₁.hom.naturality (adj.unit.app M)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hd hw hw' hn hβ
  rw [← reassoc_of% hd, ← reassoc_of% hn, ← Ψ₁.map_comp_assoc, ← hw, Ψ₁.map_comp_assoc, h,
    reassoc_of% hβ, hw', ← adj''.unit_naturality_assoc]


/-- **Compatibility with a change of coefficients, for a comparison and its inverse.** If
`d : Ψ₁ ⋙ L'' ⟶ L' ⋙ Ψ₂` satisfies `d ≫ Ψ₂(w) ≫ β₂ = L''(β₁) ≫ w'` and `θ` is a section of `d`,
then `Ψ₂(w) ≫ β₂ = θ ≫ L''(β₁) ≫ w'`. -/
lemma map_app_comp_app_eq_of_app_comp_map_app (w : TwoSquare r₁ L L' r₂)
    (w' : TwoSquare s₁ L L'' s₂) (d : TwoSquare Ψ₁ L' L'' Ψ₂) (θ : TwoSquare L' Ψ₁ Ψ₂ L'')
    (β₁ : r₁ ⋙ Ψ₁ ≅ s₁) (β₂ : r₂ ⋙ Ψ₂ ≅ s₂) (hθ : ∀ K, θ.app K ≫ d.app K = 𝟙 _) (M : I₁)
    (h : d.app (r₁.obj M) ≫ Ψ₂.map (w.app M) ≫ β₂.hom.app (L.obj M) =
      L''.map (β₁.hom.app M) ≫ w'.app M) :
    Ψ₂.map (w.app M) ≫ β₂.hom.app (L.obj M) =
      θ.app (r₁.obj M) ≫ L''.map (β₁.hom.app M) ≫ w'.app M := by
  rw [← h, reassoc_of% (hθ (r₁.obj M))]
end Mates

section Transport

variable {I₁ I₂ A₁ A₂ B₁ B₂ : Type*} [Category I₁] [Category I₂] [Category A₁] [Category A₂]
  [Category B₁] [Category B₂] {F G : I₁ ⥤ I₂} {F' G' : A₁ ⥤ A₂} {F'' G'' : B₁ ⥤ B₂}
  {r₁ : I₁ ⥤ A₁} {r₂ : I₂ ⥤ A₂} {s₁ : I₁ ⥤ B₁} {s₂ : I₂ ⥤ B₂} {Ψ₁ : A₁ ⥤ B₁} {Ψ₂ : A₂ ⥤ B₂}

/-- **Compatibility with a change of coefficients is transported along isomorphisms.** If
`υ : G ⋙ r₂ ≅ r₁ ⋙ G'` and `υ' : G ⋙ s₂ ≅ s₁ ⋙ G''` are compatible with `π : G' ⋙ Ψ₂ ≅ Ψ₁ ⋙ G''`
and `β_i : r_i ⋙ Ψ_i ≅ s_i`, then so are their transports along `p : F ≅ G`, `c' : G' ≅ F'`
and `c'' : G'' ≅ F''`. -/
lemma map_app_comp_app_comp_map_eq_of_iso (p : F ≅ G) (υ : G ⋙ r₂ ≅ r₁ ⋙ G')
    (υ' : G ⋙ s₂ ≅ s₁ ⋙ G'') (c' : G' ≅ F') (c'' : G'' ≅ F'') (π : G' ⋙ Ψ₂ ≅ Ψ₁ ⋙ G'')
    (β₁ : r₁ ⋙ Ψ₁ ≅ s₁) (β₂ : r₂ ⋙ Ψ₂ ≅ s₂)
    (h : ∀ K, Ψ₂.map (υ.hom.app K) ≫ π.hom.app (r₁.obj K) ≫ G''.map (β₁.hom.app K) =
      β₂.hom.app (G.obj K) ≫ υ'.hom.app K) (K : I₁) :
    Ψ₂.map ((Functor.isoWhiskerRight p r₂ ≪≫ υ ≪≫ Functor.isoWhiskerLeft r₁ c').hom.app K) ≫
        (Functor.isoWhiskerRight c'.symm Ψ₂ ≪≫ π ≪≫ Functor.isoWhiskerLeft Ψ₁ c'').hom.app
          (r₁.obj K) ≫ F''.map (β₁.hom.app K) =
      β₂.hom.app (F.obj K) ≫
        (Functor.isoWhiskerRight p s₂ ≪≫ υ' ≪≫ Functor.isoWhiskerLeft s₁ c'').hom.app K := by
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.symm_hom,
    Functor.comp_obj, Functor.map_comp, assoc]
  have hc := c''.hom.naturality (β₁.hom.app K)
  have hβ := β₂.hom.naturality (p.hom.app K)
  simp only [Functor.comp_obj, Functor.comp_map] at hc hβ
  rw [← Ψ₂.map_comp_assoc (c'.hom.app _), Iso.hom_inv_id_app]
  simp only [CategoryTheory.Functor.map_id, id_comp]
  rw [← hc, reassoc_of% (h K), reassoc_of% hβ]

end Transport

section Paste

variable {I₁ I₂ I₃ A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Category I₁] [Category I₂] [Category I₃]
  [Category A₁] [Category A₂] [Category A₃] [Category B₁] [Category B₂] [Category B₃]
  {L : I₁ ⥤ I₂} {G : I₂ ⥤ I₃} {H : I₁ ⥤ I₃} {L' : A₁ ⥤ A₂} {G' : A₂ ⥤ A₃} {H' : A₁ ⥤ A₃}
  {L'' : B₁ ⥤ B₂} {G'' : B₂ ⥤ B₃} {H'' : B₁ ⥤ B₃}
  {r₁ : I₁ ⥤ A₁} {r₂ : I₂ ⥤ A₂} {r₃ : I₃ ⥤ A₃} {s₁ : I₁ ⥤ B₁} {s₂ : I₂ ⥤ B₂} {s₃ : I₃ ⥤ B₃}
  {Ψ₁ : A₁ ⥤ B₁} {Ψ₂ : A₂ ⥤ B₂} {Ψ₃ : A₃ ⥤ B₃}

/-- **Compatibility with a change of coefficients is preserved by pasting.** If the squares
`w, w', θ` (for `L, L', L''`) and `v, v', ε` (for `G, G', G''`) are compatible with
`β_i : r_i ⋙ Ψ_i ≅ s_i`, in the sense that `Ψ₂(w) ≫ β₂ = θ ≫ L''(β₁) ≫ w'`, then so are their
pastes, transported along isomorphisms `H ≅ L ⋙ G`, `H' ≅ L' ⋙ G'` and `H'' ≅ L'' ⋙ G''`. -/
lemma TwoSquare.map_app_comp_app_eq_hComp (w : TwoSquare r₁ L L' r₂)
    (v : TwoSquare r₂ G G' r₃) (w' : TwoSquare s₁ L L'' s₂) (v' : TwoSquare s₂ G G'' s₃)
    (θ : TwoSquare L' Ψ₁ Ψ₂ L'') (ε : TwoSquare G' Ψ₂ Ψ₃ G'') (β₁ : r₁ ⋙ Ψ₁ ≅ s₁)
    (β₂ : r₂ ⋙ Ψ₂ ≅ s₂) (β₃ : r₃ ⋙ Ψ₃ ≅ s₃) (α : H ≅ L ⋙ G) (α' : H' ≅ L' ⋙ G')
    (α'' : H'' ≅ L'' ⋙ G'')
    (h₁ : ∀ M, Ψ₂.map (w.app M) ≫ β₂.hom.app (L.obj M) =
      θ.app (r₁.obj M) ≫ L''.map (β₁.hom.app M) ≫ w'.app M)
    (h₂ : ∀ M, Ψ₃.map (v.app M) ≫ β₃.hom.app (G.obj M) =
      ε.app (r₂.obj M) ≫ G''.map (β₂.hom.app M) ≫ v'.app M) (M : I₁) :
    Ψ₃.map ((((w.vComp v).whiskerLeft α.inv).whiskerRight α'.hom).app M) ≫
        β₃.hom.app (H.obj M) =
      (((θ.hComp ε).whiskerTop α'.hom).whiskerBottom α''.inv).app (r₁.obj M) ≫
        H''.map (β₁.hom.app M) ≫
        (((w'.vComp v').whiskerLeft α.inv).whiskerRight α''.hom).app M := by
  simp only [TwoSquare.whiskerRight_app, TwoSquare.whiskerLeft_app, TwoSquare.vComp_app,
    TwoSquare.whiskerBottom_app, TwoSquare.whiskerTop_app, TwoSquare.hComp_app,
    Functor.comp_obj, Functor.map_comp, assoc]
  have hα'' := α''.inv.naturality (β₁.hom.app M)
  have hβ := β₃.hom.naturality (α.inv.app M)
  have hε := ε.naturality (w.app M)
  simp only [Functor.comp_obj, Functor.comp_map] at hα'' hβ hε
  rw [hβ, reassoc_of% (h₂ (L.obj M)), reassoc_of% hε, ← G''.map_comp_assoc, h₁,
    ← reassoc_of% hα'', Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp, assoc]

end Paste

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.CondensedRing

open PadicAlgCl (integersModPowULiftTransition integersModPowULiftTransition_surjective
  ker_integersModPowULiftTransition)
open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

attribute [local instance] HasCompactification.of_over

section OpenImmersion

variable {U X : Over (Spec (.of k))} [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
  [IsSeparated U.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (j : U ⟶ X) [IsOpenImmersion j.left]

/-- **The reduction comparison for `Rj_!` is compatible with the change of level**, for an
open immersion `j`, as soon as the reduction comparisons of the pullback `j^*` are. Suppose that,
for every `K`, `Ψ` of `red_{n+1}(j^* K) ≅ Lj^*(red_{n+1} K)` (`etaleReductionUpperStarIso`),
followed by `Ψ Lj^* ≅ Lj^* Ψ` (`Etale.derivedExtendScalarsPullbackIso`) and `Lj^*(β)`, is `β`
followed by `red_n(j^* K) ≅ Lj^*(red_n K)`. Then, for every `M`, the comparison
`Ψ Rj_! ⟶ Rj_! Ψ` (`Etale.derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion`), followed by
`Ψ` of `γ_j⁻¹` at level `n + 1` (`etaleReductionLowerShriekIsoOfIsOpenImmersion`) and by `β`, is
`Rj_!(β)` followed by `γ_j⁻¹` at level `n`. -/
theorem map_etaleReductionLowerShriekIsoOfIsOpenImmersion_inv_app_of_upperStar
    (h : ∀ K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n U.left).map
          ((etaleReductionUpperStarIso ℓ E (n + 1) j).hom.app K) ≫
        (Etale.derivedExtendScalarsPullbackIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) j.left).hom.app
          ((etaleReduction ℓ E (n + 1) X).obj K) ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left)).map
          ((etaleReductionExtendScalarsIso ℓ E n X).hom.app K) =
      (etaleReductionExtendScalarsIso ℓ E n U).hom.app _ ≫
        (etaleReductionUpperStarIso ℓ E n j).hom.app K)
    (M : Dᵇc(U.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (Etale.derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) j.left).app
        ((etaleReduction ℓ E (n + 1) U).obj M) ≫
      (integersModPowDerivedExtendScalars ℓ E n X.left).map
        ((etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E (n + 1) j).inv.app M) ≫
      (etaleReductionExtendScalarsIso ℓ E n X).hom.app
        ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E j).obj M) =
    (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        j.left).map ((etaleReductionExtendScalarsIso ℓ E n U).hom.app M) ≫
      (etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E n j).inv.app M := by
  have key := app_comp_map_app_comp_eq_of_mateEquiv
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E j)
    (Etale.rightDerivedUpperShriekAdjunction _ j.left)
    (Etale.rightDerivedUpperShriekAdjunction _ j.left)
    (etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E (n + 1) j)
    (etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E n j)
    (Etale.derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) j.left)
    (etaleReductionExtendScalarsIso ℓ E n U) (etaleReductionExtendScalarsIso ℓ E n X)
    (fun K ↦ by
      rw [mateEquiv_etaleReductionLowerShriekIsoOfIsOpenImmersion,
        mateEquiv_etaleReductionLowerShriekIsoOfIsOpenImmersion,
        Etale.mateEquiv_derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion,
        etaleReductionUpperShriekIsoOfIsOpenImmersion_def,
        etaleReductionUpperShriekIsoOfIsOpenImmersion_def]
      exact map_app_comp_app_comp_map_eq_of_iso _ _ _
        (Etale.leftDerivedUpperStarIsoRightDerivedUpperShriek _ j.left)
        (Etale.leftDerivedUpperStarIsoRightDerivedUpperShriek _ j.left) _ _ _ h K) M
  convert key using 3


/-- **The reduction comparison for `Rj_!` is compatible with the change of level**, for an
open immersion `j`, in the form used for composites: under the hypothesis of
`map_etaleReductionLowerShriekIsoOfIsOpenImmersion_inv_app_of_upperStar`, `Ψ` of `γ_j⁻¹` at level
`n + 1` followed by `β` is the commutation `Ψ Rj_! ≅ Rj_! Ψ`
(`Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion`), followed by `Rj_!(β)` and `γ_j⁻¹`
at level `n`. -/
theorem map_etaleReductionLowerShriekIsoOfIsOpenImmersion_inv_app_comp_of_upperStar
    (h : ∀ K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n U.left).map
          ((etaleReductionUpperStarIso ℓ E (n + 1) j).hom.app K) ≫
        (Etale.derivedExtendScalarsPullbackIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) j.left).hom.app
          ((etaleReduction ℓ E (n + 1) X).obj K) ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) j.left)).map
          ((etaleReductionExtendScalarsIso ℓ E n X).hom.app K) =
      (etaleReductionExtendScalarsIso ℓ E n U).hom.app _ ≫
        (etaleReductionUpperStarIso ℓ E n j).hom.app K)
    (M : Dᵇc(U.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (integersModPowDerivedExtendScalars ℓ E n X.left).map
        ((etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E (n + 1) j).inv.app M) ≫
      (etaleReductionExtendScalarsIso ℓ E n X).hom.app
        ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E j).obj M) =
    (Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) j.left).hom.app
        ((etaleReduction ℓ E (n + 1) U).obj M) ≫
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        j.left).map ((etaleReductionExtendScalarsIso ℓ E n U).hom.app M) ≫
      (etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E n j).inv.app M := by
  have key := map_app_comp_app_eq_of_app_comp_map_app
    (TwoSquare.mk _ _ _ _ (etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E (n + 1) j).inv)
    (TwoSquare.mk _ _ _ _ (etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E n j).inv)
    (Etale.derivedExtendScalarsLowerShriekSquareOfIsOpenImmersion
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) j.left)
    (Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion
      (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
      (ker_integersModPowULiftTransition.{u + 1} ℓ E n) j.left).hom
    (etaleReductionExtendScalarsIso ℓ E n U) (etaleReductionExtendScalarsIso ℓ E n X)
    (fun K ↦ by
      with_reducible
        exact Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion_hom_app_comp _ _ _ K)
    M
    (map_etaleReductionLowerShriekIsoOfIsOpenImmersion_inv_app_of_upperStar ℓ E n j h M)
  convert key using 3

end OpenImmersion

section Comp

variable {X Y S : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  {f : X ⟶ Y} {g : Y ⟶ S} {h : X ⟶ S} [QuasiCompact h.left]

/-- **Compatibility of reduction comparisons for `R_!` with the change of level is preserved by
composition.** Let `f ≫ g = h`, let `γ_f, γ_g` be reduction comparisons at levels `n + 1` and
`n`, and let `θ : Rf_! ⋙ Ψ ⟶ Ψ ⋙ Rf_!`, `ε : Rg_! ⋙ Ψ ⟶ Ψ ⋙ Rg_!` be comparisons with which they
are compatible: `Ψ(γ_f⁻¹) ≫ β = θ ≫ Rf_!(β) ≫ γ_f⁻¹`. Then the stacked comparisons `γ_h`
(`etaleReductionLowerShriekIsoOfComp`) are compatible with the pasted comparison
(`Etale.derivedExtendScalarsLowerShriekMapOfComp`). -/
theorem map_etaleReductionLowerShriekIsoOfComp_inv_app_comp (w : f ≫ g = h)
    (γf : PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E f ⋙
        etaleReduction ℓ E (n + 1) Y ≅ etaleReduction ℓ E (n + 1) X ⋙
          Etale.rightDerivedLowerShriek
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1))) f.left)
    (γf' : PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E f ⋙
        etaleReduction ℓ E n Y ≅ etaleReduction ℓ E n X ⋙
          Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left)
    (γg : PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E g ⋙
        etaleReduction ℓ E (n + 1) S ≅ etaleReduction ℓ E (n + 1) Y ⋙
          Etale.rightDerivedLowerShriek
            (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1))) g.left)
    (γg' : PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E g ⋙
        etaleReduction ℓ E n S ≅ etaleReduction ℓ E n Y ⋙
          Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left)
    (θ : TwoSquare
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1)))
        f.left)
      (integersModPowDerivedExtendScalars ℓ E n X.left)
      (integersModPowDerivedExtendScalars ℓ E n Y.left)
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) f.left))
    (ε : TwoSquare
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1)))
        g.left)
      (integersModPowDerivedExtendScalars ℓ E n Y.left)
      (integersModPowDerivedExtendScalars ℓ E n S.left)
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left))
    (hf : ∀ M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n Y.left).map (γf.inv.app M) ≫
          (etaleReductionExtendScalarsIso ℓ E n Y).hom.app
            ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E f).obj M) =
        θ.app ((etaleReduction ℓ E (n + 1) X).obj M) ≫
          (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
            f.left).map ((etaleReductionExtendScalarsIso ℓ E n X).hom.app M) ≫ γf'.inv.app M)
    (hg : ∀ M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n S.left).map (γg.inv.app M) ≫
          (etaleReductionExtendScalarsIso ℓ E n S).hom.app
            ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E g).obj M) =
        ε.app ((etaleReduction ℓ E (n + 1) Y).obj M) ≫
          (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
            g.left).map ((etaleReductionExtendScalarsIso ℓ E n Y).hom.app M) ≫ γg'.inv.app M)
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (integersModPowDerivedExtendScalars ℓ E n S.left).map
        ((etaleReductionLowerShriekIsoOfComp ℓ E (n + 1) w γf γg).inv.app M) ≫
      (etaleReductionExtendScalarsIso ℓ E n S).hom.app
        ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E h).obj M) =
    (Etale.derivedExtendScalarsLowerShriekMapOfComp
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) f.left g.left h.left
        (by rw [← w]; rfl) θ ε).app ((etaleReduction ℓ E (n + 1) X).obj M) ≫
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        h.left).map ((etaleReductionExtendScalarsIso ℓ E n X).hom.app M) ≫
      (etaleReductionLowerShriekIsoOfComp ℓ E n w γf' γg').inv.app M := by
  have key := TwoSquare.map_app_comp_app_eq_hComp (TwoSquare.mk _ _ _ _ γf.inv)
    (TwoSquare.mk _ _ _ _ γg.inv) (TwoSquare.mk _ _ _ _ γf'.inv) (TwoSquare.mk _ _ _ _ γg'.inv)
    θ ε _ _ _ (boundedConstructibleLowerShriekCompIsoOfEq_padicIntegers ℓ E w)
    (Etale.rightDerivedLowerShriekCompIsoOfEq (integersModPowCoeff.{u} ℓ E (n + 1)) f.left g.left
      h.left (by rw [← w]; rfl))
    (Etale.rightDerivedLowerShriekCompIsoOfEq (integersModPowCoeff.{u} ℓ E n) f.left g.left
      h.left (by rw [← w]; rfl)) hf hg M
  convert key using 3 <;> rfl

end Comp

section Compactification

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {f : X ⟶ Y} (c : Compactification f.left)

/-- The reduction comparison of a compactification `f = p ∘ i` is the stacked comparison of the
ones of `i` and `p`. -/
lemma etaleReductionLowerShriekIsoOfCompactification_eq :
    etaleReductionLowerShriekIsoOfCompactification ℓ E n c =
      etaleReductionLowerShriekIsoOfComp ℓ E n c.overI_overG
        (etaleReductionLowerShriekIsoOfIsOpenImmersion ℓ E n c.overI)
        (etaleReductionLowerShriekIso ℓ E n c.overG) :=
  rfl

variable [QuasiCompact f.left]

/-- **The reduction comparison of a compactification is compatible with the change of level**,
as soon as the reduction comparisons of the pullback along its open immersion `i` are, and its
proper part `p` (`etaleReductionLowerShriekIso`) is compatible with a comparison
`θ : Rp_! ⋙ Ψ ⟶ Ψ ⋙ Rp_!`. The comparison for `Rf_!` is the paste
(`Etale.derivedExtendScalarsLowerShriekMapOfComp`) of the one of `i`
(`Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion`) and `θ`. -/
theorem map_etaleReductionLowerShriekIsoOfCompactification_inv_app_comp_of_upperStar
    (hi : ∀ K : Dᵇc(c.overObj.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n X.left).map
          ((etaleReductionUpperStarIso ℓ E (n + 1) c.overI).hom.app K) ≫
        (Etale.derivedExtendScalarsPullbackIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) c.overI.left).hom.app
          ((etaleReduction ℓ E (n + 1) c.overObj).obj K) ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          c.overI.left)).map ((etaleReductionExtendScalarsIso ℓ E n c.overObj).hom.app K) =
      (etaleReductionExtendScalarsIso ℓ E n X).hom.app _ ≫
        (etaleReductionUpperStarIso ℓ E n c.overI).hom.app K)
    (θ : TwoSquare
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E (n + 1)))
        c.overG.left)
      (integersModPowDerivedExtendScalars ℓ E n c.overObj.left)
      (integersModPowDerivedExtendScalars ℓ E n Y.left)
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        c.overG.left))
    (hp : ∀ M : Dᵇc(c.overObj.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n Y.left).map
          ((etaleReductionLowerShriekIso ℓ E (n + 1) c.overG).inv.app M) ≫
        (etaleReductionExtendScalarsIso ℓ E n Y).hom.app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E c.overG).obj M) =
      θ.app ((etaleReduction ℓ E (n + 1) c.overObj).obj M) ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          c.overG.left).map ((etaleReductionExtendScalarsIso ℓ E n c.overObj).hom.app M) ≫
        (etaleReductionLowerShriekIso ℓ E n c.overG).inv.app M)
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (integersModPowDerivedExtendScalars ℓ E n Y.left).map
        ((etaleReductionLowerShriekIsoOfCompactification ℓ E (n + 1) c).inv.app M) ≫
      (etaleReductionExtendScalarsIso ℓ E n Y).hom.app
        ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E f).obj M) =
    (Etale.derivedExtendScalarsLowerShriekMapOfComp
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) c.overI.left c.overG.left f.left
        c.comm.symm
        (Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) c.overI.left).hom θ).app
        ((etaleReduction ℓ E (n + 1) X).obj M) ≫
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        f.left).map ((etaleReductionExtendScalarsIso ℓ E n X).hom.app M) ≫
      (etaleReductionLowerShriekIsoOfCompactification ℓ E n c).inv.app M := by
  have key := map_etaleReductionLowerShriekIsoOfComp_inv_app_comp ℓ E n c.overI_overG _ _ _ _ _ θ
    (map_etaleReductionLowerShriekIsoOfIsOpenImmersion_inv_app_comp_of_upperStar ℓ E n c.overI hi)
    hp M
  rw [etaleReductionLowerShriekIsoOfCompactification_eq,
    etaleReductionLowerShriekIsoOfCompactification_eq]
  with_reducible exact key


/-- **The reduction comparison of a compactification of a proper morphism is compatible with the
change of level**, for the commutation `Rf_! ⋙ Ψ ⟶ Ψ ⋙ Rf_!` of the proper `f`
(`Etale.derivedExtendScalarsLowerShriekMapOfIsProper`), as soon as the reduction comparisons of
the pullback along the open immersion `i` of the compactification are compatible with `β`, and
the proper part `p` (`etaleReductionLowerShriekIso`) is compatible with the commutation of the
proper `p`. The open immersion `i` is then also closed, so that its two commutations with `Ψ`
agree (`Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion_hom_eq`), and the commutations
of proper morphisms compose (`Etale.derivedExtendScalarsLowerShriekMapOfComp_eq`). -/
theorem map_etaleReductionLowerShriekIsoOfCompactification_inv_app_comp_of_isProper
    [IsProper f.left]
    (hi : ∀ K : Dᵇc(c.overObj.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n X.left).map
          ((etaleReductionUpperStarIso ℓ E (n + 1) c.overI).hom.app K) ≫
        (Etale.derivedExtendScalarsPullbackIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) c.overI.left).hom.app
          ((etaleReduction ℓ E (n + 1) c.overObj).obj K) ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          c.overI.left)).map ((etaleReductionExtendScalarsIso ℓ E n c.overObj).hom.app K) =
      (etaleReductionExtendScalarsIso ℓ E n X).hom.app _ ≫
        (etaleReductionUpperStarIso ℓ E n c.overI).hom.app K)
    (hp : ∀ M : Dᵇc(c.overObj.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n Y.left).map
          ((etaleReductionLowerShriekIso ℓ E (n + 1) c.overG).inv.app M) ≫
        (etaleReductionExtendScalarsIso ℓ E n Y).hom.app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E c.overG).obj M) =
      (Etale.derivedExtendScalarsLowerShriekMapOfIsProper
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n) c.overG.left).app
          ((etaleReduction ℓ E (n + 1) c.overObj).obj M) ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          c.overG.left).map ((etaleReductionExtendScalarsIso ℓ E n c.overObj).hom.app M) ≫
        (etaleReductionLowerShriekIso ℓ E n c.overG).inv.app M)
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (integersModPowDerivedExtendScalars ℓ E n Y.left).map
        ((etaleReductionLowerShriekIsoOfCompactification ℓ E (n + 1) c).inv.app M) ≫
      (etaleReductionExtendScalarsIso ℓ E n Y).hom.app
        ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E f).obj M) =
    (Etale.derivedExtendScalarsLowerShriekMapOfIsProper
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) f.left).app
        ((etaleReduction ℓ E (n + 1) X).obj M) ≫
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        f.left).map ((etaleReductionExtendScalarsIso ℓ E n X).hom.app M) ≫
      (etaleReductionLowerShriekIsoOfCompactification ℓ E n c).inv.app M := by
  have : IsClosedImmersion c.overI.left := c.isClosedImmersion_openImmersion ‹_›
  have key :=
    map_etaleReductionLowerShriekIsoOfCompactification_inv_app_comp_of_upperStar ℓ E n c hi _ hp M
  rw [Etale.derivedExtendScalarsLowerShriekIsoOfIsOpenImmersion_hom_eq,
    Etale.derivedExtendScalarsLowerShriekMapOfComp_eq] at key
  exact key

end Compactification

section ClosedImmersion

variable {Z W : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
  (i : Z ⟶ W) [IsClosedImmersion i.left]

/-- **The reduction comparison for `Ri_!` is compatible with the change of level**, for a closed
immersion `i` and the commutation `Ψ Ri_! ≅ Ri_! Ψ` (`Etale.derivedExtendScalarsLowerShriekIso`):
this is the hypothesis `h` of `map_etaleReductionUpperShriekIso_hom_app_comp_of_lowerShriek`. It
holds as soon as, for the chosen compactification `i = p ∘ j` (`compactificationOverField`), the
reduction comparisons of the pullback `j^*` are compatible with `β` (`hi`) and the reduction
comparison `γ_p` of the proper `p` is compatible with `β` and the commutation of `Ψ` with
`Rp_! ≅ Rp_*` (`hp`). -/
theorem derivedExtendScalarsLowerShriekIso_inv_app_comp_of_compactification
    (hi : ∀ K : Dᵇc((compactificationOverField i).overObj.left)⟦
        Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n Z.left).map
          ((etaleReductionUpperStarIso ℓ E (n + 1) (compactificationOverField i).overI).hom.app
            K) ≫
        (Etale.derivedExtendScalarsPullbackIso
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n)
          (compactificationOverField i).overI.left).hom.app
          ((etaleReduction ℓ E (n + 1) (compactificationOverField i).overObj).obj K) ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          (compactificationOverField i).overI.left)).map
          ((etaleReductionExtendScalarsIso ℓ E n (compactificationOverField i).overObj).hom.app
            K) =
      (etaleReductionExtendScalarsIso ℓ E n Z).hom.app _ ≫
        (etaleReductionUpperStarIso ℓ E n (compactificationOverField i).overI).hom.app K)
    (hp : ∀ M : Dᵇc((compactificationOverField i).overObj.left)⟦
        Profinite.padicIntegersRingObj ℓ E⟧,
      (integersModPowDerivedExtendScalars ℓ E n W.left).map
          ((etaleReductionLowerShriekIso ℓ E (n + 1) (compactificationOverField i).overG).inv.app
            M) ≫
        (etaleReductionExtendScalarsIso ℓ E n W).hom.app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E
            (compactificationOverField i).overG).obj M) =
      (Etale.derivedExtendScalarsLowerShriekMapOfIsProper
          (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
          (ker_integersModPowULiftTransition.{u + 1} ℓ E n)
          (compactificationOverField i).overG.left).app
          ((etaleReduction ℓ E (n + 1) (compactificationOverField i).overObj).obj M) ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          (compactificationOverField i).overG.left).map
          ((etaleReductionExtendScalarsIso ℓ E n (compactificationOverField i).overObj).hom.app
            M) ≫
        (etaleReductionLowerShriekIso ℓ E n (compactificationOverField i).overG).inv.app M)
    (M : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (Etale.derivedExtendScalarsLowerShriekIso
        (integersModPowULiftTransition_surjective.{u + 1} ℓ E n)
        (ker_integersModPowULiftTransition.{u + 1} ℓ E n) i.left).inv.app
        ((etaleReduction ℓ E (n + 1) Z).obj M) ≫
      (integersModPowDerivedExtendScalars ℓ E n W.left).map
        ((etaleReductionLowerShriekIsoOfCompactification ℓ E (n + 1)
          (compactificationOverField i)).inv.app M) ≫
      (etaleReductionExtendScalarsIso ℓ E n W).hom.app
        ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E i).obj M) =
    (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        i.left).map ((etaleReductionExtendScalarsIso ℓ E n Z).hom.app M) ≫
      (etaleReductionLowerShriekIsoOfCompactification ℓ E n
        (compactificationOverField i)).inv.app M := by
  have := quasiCompact_left_of_over i
  have key := map_etaleReductionLowerShriekIsoOfCompactification_inv_app_comp_of_isProper ℓ E n
    (compactificationOverField i) hi hp M
  rw [Etale.derivedExtendScalarsLowerShriekMapOfIsProper_eq] at key
  rw [key, Iso.inv_hom_id_app_assoc]

end ClosedImmersion

end AlgebraicGeometry.ProEtale.CondensedRing
