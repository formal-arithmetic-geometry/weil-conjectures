/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperShriekCanonical
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionProperMate
public import WeilConjectures.TraceFormula.IntegralCompactPullbackReduction
public import WeilConjectures.SixFunctors.Etale.Derived.OpenImmersionLowerShriekFormalism

/-!
# The canonical reduction comparisons of `Rf_!` are the chosen ones

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, 𝒪_E ⧸ ℓⁿ)` for the reduction modulo `ℓⁿ` read on the small
étale site. There are two constructions of a comparison `Rf_! ⋙ red_Y ≅ red_X ⋙ Rf_!`:

* `ProEtale.CondensedRing.etaleReductionLowerShriekIsoOfCompactification`, stacked from the
  comparisons along the open immersion and the proper morphism of a compactification;
* `ProEtale.CondensedRing.etaleReductionChosenShriekIso`, from the reduction as a morphism of
  exchange formalisms, along the chosen compactifications.

This file compares them along proper morphisms
(`ProEtale.CondensedRing.etaleReductionLowerShriekIso_eq_chosenShriekIso`) and shows that the
stacked comparison of a composite of chosen comparisons is the chosen comparison
(`ProEtale.CondensedRing.etaleReductionLowerShriekIsoOfComp_chosenShriekIso`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace CategoryTheory

section Comp

variable {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]
  [Category* B₁] [Category* B₂] [Category* B₃] {F : A₁ ⥤ A₂} {G : A₂ ⥤ A₃} {H : A₁ ⥤ A₃}
  {F' : B₁ ⥤ B₂} {G' : B₂ ⥤ B₃} {H' : B₁ ⥤ B₃} {T₁ : A₁ ⥤ B₁} {T₂ : A₂ ⥤ B₂} {T₃ : A₃ ⥤ B₃}

/-- The stacked square of commutation isomorphisms `γ_f`, `γ_g`, transported along composition
isomorphisms `H ≅ F ⋙ G` and `H' ≅ F' ⋙ G'`, is the inverse of a commutation isomorphism `γ_h`
compatible with them. -/
lemma TwoSquare.whiskerRight_whiskerLeft_vComp_eq_of_squareCompatible
    (γf : F ⋙ T₂ ≅ T₁ ⋙ F') (γg : G ⋙ T₃ ≅ T₂ ⋙ G') (γh : H ⋙ T₃ ≅ T₁ ⋙ H')
    (cI : H ≅ F ⋙ G) (cE : H' ≅ F' ⋙ G')
    (h : NatTrans.SquareCompatible γh (Functor.pasteSquareIso γf γg) cI.hom cE.hom) :
    (((TwoSquare.mk _ _ _ _ γf.inv).vComp (TwoSquare.mk _ _ _ _ γg.inv)).whiskerLeft
      cI.inv).whiskerRight cE.hom = γh.inv := by
  ext K
  have hK := h K
  simp only [Functor.comp_obj, Functor.pasteSquareIso_hom_app] at hK
  rw [← cancel_epi (γh.hom.app K), Iso.hom_inv_id_app]
  simp only [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vComp, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Category.id_comp, Category.assoc, Functor.comp_obj]
  rw [← reassoc_of% hK]
  erw [← G'.map_comp_assoc, Iso.hom_inv_id_app, G'.map_id, Category.id_comp,
    Iso.hom_inv_id_app_assoc, ← T₃.map_comp, Iso.hom_inv_id_app, T₃.map_id]

end Comp

/-- `NatTrans.SquareCompatible.app` with the second transformation whiskered by `T`. -/
lemma NatTrans.SquareCompatible.app_whiskerLeft {A B A' B' : Type*} [Category* A] [Category* B]
    [Category* A'] [Category* B'] {T : A ⥤ A'} {T' : B ⥤ B'} {F G : A ⥤ B} {F' G' : A' ⥤ B'}
    {ιF : F ⋙ T' ≅ T ⋙ F'} {ιG : G ⋙ T' ≅ T ⋙ G'} {α : F ⟶ G} {α' : F' ⟶ G'}
    (h : NatTrans.SquareCompatible ιF ιG α α') (K : A) :
    T'.map (α.app K) ≫ ιG.hom.app K = ιF.hom.app K ≫ (Functor.whiskerLeft T α').app K :=
  h K

/-- A natural isomorphism `γ : F ≅ G` and a natural transformation `χ : F ⟶ G` have the same
component at `M` if `γ⁻¹ ≫ χ ≫ i = i` at `M` for an isomorphism `i`. -/
lemma NatIso.hom_app_eq_of_inv_app_comp_comp {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (γ : F ≅ G) (χ : F ⟶ G) (M : A) {Z : B} (i : G.obj M ⟶ Z) [IsIso i]
    (h : γ.inv.app M ≫ χ.app M ≫ i = i) : γ.hom.app M = χ.app M := by
  rw [← cancel_mono i, ← cancel_epi (γ.inv.app M), Iso.inv_hom_id_app_assoc, h]

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)

section Comp

variable {X Y S : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]

/-- **The stacked comparison of chosen comparisons is the chosen comparison**: for `f ≫ g = h`,
the comparison `etaleReductionLowerShriekIsoOfComp` of the chosen comparisons of `f` and `g` is the
chosen comparison of `h` (`squareCompatible_etaleReductionChosenShriekIso_comp`). -/
theorem etaleReductionLowerShriekIsoOfComp_chosenShriekIso {f : X ⟶ Y} {g : Y ⟶ S} {h : X ⟶ S}
    (w : f ≫ g = h) [HasCompactification f.left] [HasCompactification g.left]
    [HasCompactification h.left] :
    etaleReductionLowerShriekIsoOfComp ℓ E.val n w (etaleReductionChosenShriekIso ℓ E n f)
      (etaleReductionChosenShriekIso ℓ E n g) = etaleReductionChosenShriekIso ℓ E n h := by
  subst w
  have hc := squareCompatible_etaleReductionChosenShriekIso_comp ℓ E n f g
  refine Iso.ext ((Iso.inv_eq_inv _ _).1 ?_)
  exact TwoSquare.whiskerRight_whiskerLeft_vComp_eq_of_squareCompatible _ _ _ _ _
    (NatTrans.SquareCompatible.of_eq_natTrans hc
      (by simp [boundedConstructibleLowerShriekCompIsoOfEq_padicIntegers]) rfl)

end Comp

section Proper

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

attribute [local instance high] HasCompactification.of_over

/-- **The canonical reduction comparison of a proper morphism is the chosen one**: for a proper
`p`, `etaleReductionLowerShriekIso` is `etaleReductionChosenShriekIso`. Both are carried to
`etaleReductionLowerStarMateIso` by the identifications `Rp_! ≅ Rp_*`
(`etaleReductionLowerShriekIso_inv_app_comp_lowerStarMateIso`,
`PadicIntegersRingObj.squareCompatible_etaleReductionChosenShriekIso_lowerShriekIsoLowerStar`). -/
theorem etaleReductionLowerShriekIso_eq_chosenShriekIso (p : X ⟶ Y) [IsProper p.left] :
    etaleReductionLowerShriekIso ℓ E.val n p = etaleReductionChosenShriekIso ℓ E n p := by
  have h₂ :=
    PadicIntegersRingObj.squareCompatible_etaleReductionChosenShriekIso_lowerShriekIsoLowerStar
      ℓ E n p
  ext M
  have e := etaleReductionLowerShriekIso_inv_app_comp_lowerStarMateIso ℓ E.val n p M
  rw [h₂.app_whiskerLeft M] at e
  exact NatIso.hom_app_eq_of_inv_app_comp_comp _ _ M
    ((Functor.whiskerLeft (etaleReduction ℓ E.val n X)
      (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) p.left).hom).app M) e

end Proper

section OpenImmersion

variable {U X : Over (Spec (.of k))} [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
  [IsSeparated U.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over

/-- **The chosen reduction comparison of an open immersion is the commutation with the extension
by zero**: through `Rj_! ≅ j_!` on both sides, `etaleReductionChosenShriekIso` is
`etaleReductionOpenImmersionLowerShriekIso`. -/
theorem squareCompatible_etaleReductionChosenShriekIso_openImmersion (j : U ⟶ X)
    [IsOpenImmersion j.left] :
    NatTrans.SquareCompatible (etaleReductionChosenShriekIso ℓ E n j)
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n j)
      (boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicIntegers ℓ E.val j).hom
      (Etale.rightDerivedLowerShriekIsoOfIsOpenImmersion (integersModPowCoeff.{u} ℓ E.val n)
        j.left).hom := by
  have hA := squareCompatible_etaleReductionShriekIso_shriekIso ℓ E n
    (compactificationOverField j) (Compactification.ofIsOpenImmersion j.left)
  have hB := NatTrans.SquareCompatible.whiskerLeft
    (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n j)
    ((etaleReductionExchangeFormalismMorphism ℓ k E n).squareCompatible_pfId (SepFinType.mk X))
  have hC := NatTrans.SquareCompatible.rightUnitor_hom
    (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n j)
  have h := (hA.comp (hB.comp hC)).trans_isoWhiskerLeft_left
    ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).shriekIso
      (compactificationOverField j) (HasCompactification.compactification j.left))
  refine NatTrans.SquareCompatible.of_eq_natTrans h ?_ ?_
  · rw [boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicIntegers,
      boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_eq_pushforwardData]
    rfl
  · rw [Etale.rightDerivedLowerShriekIsoOfIsOpenImmersion_eq_shriekIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    rw [← Iso.symm_hom, CompactSupportFormalism.shriekIso_symm, ← Category.assoc,
      ← Iso.trans_hom, CompactSupportFormalism.shriekIso_trans,
      ← CompactSupportFormalism.shriekIso_symm, Iso.symm_hom]
    rfl

end OpenImmersion

end AlgebraicGeometry.ProEtale.CondensedRing
