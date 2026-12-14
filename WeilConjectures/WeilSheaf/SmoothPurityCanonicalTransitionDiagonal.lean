/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OverFibreSquare
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionMonoidalSupported
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionUpperShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionUpperStar
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionLowerShriek
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionProper
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransition
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionPullbackFst

/-!
# The composition isomorphism of the diagonal under the change of level

Let `f : X ⟶ Y` be smooth of relative dimension `d`, `p₁ : X ×_Y X ⟶ X` the first projection and
`Δ : X ⟶ X ×_Y X` the diagonal, so that `Δ ≫ p₁ = 𝟙`. Write `Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ`
for the étale change of level, `red_m` for the reductions modulo `ℓᵐ` read on the étale site
(`ProEtale.CondensedRing.etaleReduction`), `β : Ψ ∘ red_{n+1} ≅ red_n`
(`ProEtale.CondensedRing.etaleReductionExtendScalarsIso`) and
`ζ_g : red_m ∘ Rg^! ≅ Rg^! ∘ red_m` (`ProEtale.CondensedRing.etaleReductionUpperShriekIso`).

The hypothesis `hε` of
`ProEtale.CondensedRing.etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries`
asks that the composition isomorphisms `ε_m : RΔ^! ω_{p₁} ≅ Λ_X`
(`Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`) correspond under `Ψ`, the
comparison `Ψ RΔ^! ⟶ RΔ^! Ψ` of the closed immersion `Δ`
(`Etale.derivedExtendScalarsUpperShriekMap`) and the identification `Ψ ω_{p₁} ≅ ω'_{p₁}` obtained
from `Ψ ω_f ≅ ω'_f` by smooth base change
(`Etale.derivedExtendScalarsDualizingComplexPullbackFstIso`).

This file derives `hε` from four statements about the reduction of `𝒪_E`-complexes
(`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction`):

* (unit) `β` at `𝒪_E` is the identification `Ψ Λ_X ≅ Λ'_X`, through `red_m 𝒪_E ≅ Λ_X`;
* (composition) `ε_m` is the reduction of an `𝒪_E`-morphism `RΔ^! Rp₁^! 𝒪_E ⟶ 𝒪_E`, through `ζ_Δ`
  and `ζ_{p₁}`, for `m = n + 1` and `m = n`;
* (closed immersion) under `β`, `ζ_Δ` at levels `n + 1` and `n` and the comparison
  `Ψ RΔ^! ⟶ RΔ^! Ψ` agree;
* (smooth base change) the identification `Ψ ω_{p₁} ≅ ω'_{p₁}` obtained by smooth base change is the
  one induced by `β` and `ζ_{p₁}`.

The unit statement holds
(`map_etaleReductionUnitIso_hom_comp_derivedExtendScalarsConstantComplexIso_hom`), so
`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_proEtale` derives `hε` from
the three others, the closed immersion one in its form for `RΔ_!`.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

/-- The bookkeeping behind `hε`. Let `ξ : G₁ ⋙ Ψ ⟶ Ψ' ⋙ G₀` be a natural transformation,
`β` morphisms `Ψ a₁ ⟶ a₀`, `Ψ o₁ ⟶ o₀`, `Ψ' k₁ ⟶ k₀` compatible with `e_i : a_i ⟶ o_i`, and
`c : Ψ i₁ ⟶ i₀` compatible with `u_i : o_i ⟶ i_i`. If `e_i ≫ u_i = ζ_i ≫ G_i δ_i ≫ ε_i` with `ζ₁`
and `δ₁` invertible, `Ψ ζ₁ ≫ ξ ≫ G₀ β_k = β_a ≫ ζ₀` and `v = Ψ' δ₁⁻¹ ≫ β_k ≫ δ₀`, then
`Ψ ε₁ ≫ c = (ξ ≫ G₀ v) ≫ ε₀`. -/
private lemma CategoryTheory.NatTrans.map_comp_eq_app_comp_map_comp {D₁ D₀ D₁' D₀' : Type*}
    [Category D₁] [Category D₀] [Category D₁'] [Category D₀'] {Ψ : D₁ ⥤ D₀} {Ψ' : D₁' ⥤ D₀'}
    {G₁ : D₁' ⥤ D₁} {G₀ : D₀' ⥤ D₀} (ξ : G₁ ⋙ Ψ ⟶ Ψ' ⋙ G₀) {a₁ o₁ i₁ : D₁} {a₀ o₀ i₀ : D₀}
    {k₁ w₁ : D₁'} {k₀ w₀ : D₀'} (βa : Ψ.obj a₁ ⟶ a₀) (βo : Ψ.obj o₁ ⟶ o₀) (βk : Ψ'.obj k₁ ⟶ k₀)
    (e₁ : a₁ ⟶ o₁) (e₀ : a₀ ⟶ o₀) (he : Ψ.map e₁ ≫ βo = βa ≫ e₀) (u₁ : o₁ ⟶ i₁) (u₀ : o₀ ⟶ i₀)
    (c : Ψ.obj i₁ ⟶ i₀) (hu : Ψ.map u₁ ≫ c = βo ≫ u₀) (ζ₁ : a₁ ≅ G₁.obj k₁)
    (ζ₀ : a₀ ⟶ G₀.obj k₀) (δ₁ : k₁ ≅ w₁) (δ₀ : k₀ ⟶ w₀) (ε₁ : G₁.obj w₁ ⟶ i₁)
    (ε₀ : G₀.obj w₀ ⟶ i₀) (hC₁ : e₁ ≫ u₁ = ζ₁.hom ≫ G₁.map δ₁.hom ≫ ε₁)
    (hC₀ : e₀ ≫ u₀ = ζ₀ ≫ G₀.map δ₀ ≫ ε₀)
    (hB : Ψ.map ζ₁.hom ≫ ξ.app k₁ ≫ G₀.map βk = βa ≫ ζ₀) (v : Ψ'.obj w₁ ⟶ w₀)
    (hA : v = Ψ'.map δ₁.inv ≫ βk ≫ δ₀) :
    Ψ.map ε₁ ≫ c = (ξ.app w₁ ≫ G₀.map v) ≫ ε₀ := by
  have hε₁ : ε₁ = G₁.map δ₁.inv ≫ ζ₁.inv ≫ e₁ ≫ u₁ := by
    rw [hC₁, Iso.inv_hom_id_assoc, ← G₁.map_comp_assoc, Iso.inv_hom_id, G₁.map_id, id_comp]
  have hξ := ξ.naturality δ₁.inv
  simp only [Functor.comp_obj, Functor.comp_map] at hξ
  have hB' : βa ≫ ζ₀ = Ψ.map ζ₁.hom ≫ ξ.app k₁ ≫ G₀.map βk := hB.symm
  rw [hε₁, hA]
  simp only [Functor.map_comp, assoc]
  rw [hu, reassoc_of% he, hC₀, reassoc_of% hB', Iso.inv_hom_id_map_assoc, reassoc_of% hξ]

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (f : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d f.left]

attribute [local instance] HasCompactification.of_over

/-- **The composition isomorphisms `RΔ^! ω_{p₁} ≅ Λ_X` of the diagonal are compatible with the
change of level** (the hypothesis `hε` of
`etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries`), given four statements
on the reductions of `𝒪_E`-complexes:
* `hU`: through `red_m 𝒪_E ≅ Λ_X` (`etaleReductionUnitIso`), `β` at `𝒪_E` is the identification
  `Ψ Λ_X ≅ Λ'_X` (`Etale.derivedExtendScalarsConstantComplexIso`);
* `hC`: for every `m`, through `ζ_Δ`, `ζ_{p₁}` (`etaleReductionUpperShriekIso`) and
  `red_m 𝒪_E ≅ Λ_X`, the composition isomorphism `ε_m : RΔ^! ω_{p₁} ≅ Λ_X` is the reduction of
  the `𝒪_E`-morphism `e : RΔ^! Rp₁^! 𝒪_E ⟶ 𝒪_E`;
* `hB`: under `β`, `ζ_Δ` at levels `n + 1` and `n` and the comparison `Ψ RΔ^! ⟶ RΔ^! Ψ` of the
  closed immersion `Δ` (`Etale.derivedExtendScalarsUpperShriekMap`) agree;
* `hA`: the identification `Ψ ω_{p₁} ≅ ω'_{p₁}` obtained from `Ψ ω_f ≅ ω'_f` by smooth base change
  (`Etale.derivedExtendScalarsDualizingComplexPullbackFstIso`) is the one induced by `β` and
  `ζ_{p₁}` (`etaleReductionRelativeDualizingComplexExtendScalarsIso`). -/
theorem map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction
    (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)]
    (hU : (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (etaleReductionUnitIso ℓ E.val (n + 1) X).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      (etaleReductionExtendScalarsIso ℓ E.val n X).hom.app (𝟙_ _) ≫
        (etaleReductionUnitIso ℓ E.val n X).hom)
    (e : (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareDiagonal f)).obj
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareFst f)).obj
          (𝟙_ _)) ⟶ 𝟙_ _)
    (hC : ∀ m : ℕ, (etaleReduction ℓ E.val m X).map e ≫ (etaleReductionUnitIso ℓ E.val m X).hom =
      (etaleReductionUpperShriekIso ℓ E.val m (fibreSquareDiagonal f)).hom.app _ ≫
        (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val m)
          (pullback.diagonal f.left)).map
          (etaleReductionRelativeDualizingComplexIso ℓ E (fibreSquareFst f) m).hom ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val m) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom)
    (hB : ∀ K : Dᵇc((fibreSquare f).left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧,
      (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          ((etaleReductionUpperShriekIso ℓ E.val (n + 1) (fibreSquareDiagonal f)).hom.app K) ≫
        (Etale.derivedExtendScalarsUpperShriekMap
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).app ((etaleReduction ℓ E.val (n + 1) (fibreSquare f)).obj K) ≫
        (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
          (pullback.diagonal f.left)).map
          ((etaleReductionExtendScalarsIsoApp ℓ E.val n (fibreSquare f) K).hom) =
      (etaleReductionExtendScalarsIso ℓ E.val n X).hom.app _ ≫
        (etaleReductionUpperShriekIso ℓ E.val n (fibreSquareDiagonal f)).hom.app K)
    (hA : Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
        (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
        (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
        (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n) =
      etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E (fibreSquareFst f) n) :
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
            (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback.fst f.left f.left)
            (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      ((Etale.derivedExtendScalarsUpperShriekMap
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).app
          (Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val (n + 1))
            (pullback.fst f.left f.left)) ≫
          (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
            (pullback.diagonal f.left)).map
            (Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
              (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
              (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
              (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n)).hom) ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val n) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom := by
  have he : (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
        ((etaleReduction ℓ E.val (n + 1) X).map e) ≫
        (etaleReductionExtendScalarsIso ℓ E.val n X).hom.app (𝟙_ _) =
      (etaleReductionExtendScalarsIso ℓ E.val n X).hom.app _ ≫ (etaleReduction ℓ E.val n X).map e :=
    (etaleReductionExtendScalarsIso ℓ E.val n X).hom.naturality e
  have hv : (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E (fibreSquareFst f) n).hom =
      (integersModPowDerivedExtendScalars ℓ E.val n (fibreSquare f).left).map
          (etaleReductionRelativeDualizingComplexIso ℓ E (fibreSquareFst f) (n + 1)).inv ≫
        (etaleReductionExtendScalarsIsoApp ℓ E.val n (fibreSquare f) _).hom ≫
        (etaleReductionRelativeDualizingComplexIso ℓ E (fibreSquareFst f) n).hom :=
    rfl
  exact CategoryTheory.NatTrans.map_comp_eq_app_comp_map_comp
    (Ψ := integersModPowDerivedExtendScalars ℓ E.val n X.left)
    (Ψ' := integersModPowDerivedExtendScalars ℓ E.val n (fibreSquare f).left)
    (G₁ := Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val (n + 1))
      (pullback.diagonal f.left))
    (G₀ := Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
      (pullback.diagonal f.left))
    (Etale.derivedExtendScalarsUpperShriekMap
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) (pullback.diagonal f.left))
    _ _ _ _ _ he _ _ _ hU ((etaleReductionUpperShriekIso ℓ E.val (n + 1)
      (fibreSquareDiagonal f)).app _) _
    (etaleReductionRelativeDualizingComplexIso ℓ E (fibreSquareFst f) (n + 1)) _ _ _
    (hC (n + 1)) (hC n) (hB _) _ ((congrArg Iso.hom hA).trans hv)

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- **The reductions of the unit are compatible with the change of level** (the hypothesis `hU`
of `map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction`), from
`map_etaleReductionUnitIso_hom_comp_eq`. The identification `Ψ Λ_X ≅ Λ'_X` is the
unit comparison of `Ψ` (`Etale.derivedExtendScalarsConstantComplexIso_eq`). -/
theorem map_etaleReductionUnitIso_hom_comp_derivedExtendScalarsConstantComplexIso_hom
    (n : ℕ) :
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (etaleReductionUnitIso ℓ E.val (n + 1) X).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      (etaleReductionExtendScalarsIso ℓ E.val n X).hom.app (𝟙_ _) ≫
        (etaleReductionUnitIso ℓ E.val n X).hom := by
  refine (congrArg (_ ≫ ·) (congrArg Iso.hom
    (Etale.derivedExtendScalarsConstantComplexIso_eq _ _ X.left))).trans ?_
  exact map_etaleReductionUnitIso_hom_comp_eq ℓ E.val X n

/-- **The composition isomorphisms `RΔ^! ω_{p₁} ≅ Λ_X` of the diagonal are compatible with the
change of level** (the hypothesis `hε` of
`etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries`), given `hC` and `hA` of
`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction` and, in
place of `hB`, the statement `hB` of `map_etaleReductionUpperShriekIso_hom_app_comp_of_lowerShriek`
for `Rf_!`: under `β`, the reduction comparisons `γ_Δ : RΔ_! ⋙ red ≅ red ⋙ RΔ_!` at levels `n + 1`
and `n` and the commutation `Ψ RΔ_! ≅ RΔ_! Ψ` (`Etale.derivedExtendScalarsLowerShriekIso`) agree.
The hypothesis `hU` holds by `map_etaleReductionUnitIso_hom_comp_eq`. -/
theorem map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_proEtale
    (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)]
    (e : (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareDiagonal f)).obj
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareFst f)).obj
          (𝟙_ _)) ⟶ 𝟙_ _)
    (hC : ∀ m : ℕ, (etaleReduction ℓ E.val m X).map e ≫ (etaleReductionUnitIso ℓ E.val m X).hom =
      (etaleReductionUpperShriekIso ℓ E.val m (fibreSquareDiagonal f)).hom.app _ ≫
        (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val m)
          (pullback.diagonal f.left)).map
          (etaleReductionRelativeDualizingComplexIso ℓ E (fibreSquareFst f) m).hom ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val m) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom)
    (hB : ∀ M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧,
      (Etale.derivedExtendScalarsLowerShriekIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).inv.app ((etaleReduction ℓ E.val (n + 1) X).obj M) ≫
        (integersModPowDerivedExtendScalars ℓ E.val n (fibreSquare f).left).map
          ((etaleReductionLowerShriekIsoOfCompactification ℓ E.val (n + 1)
            (compactificationOverField (fibreSquareDiagonal f))).inv.app M) ≫
        (etaleReductionExtendScalarsIso ℓ E.val n (fibreSquare f)).hom.app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val
            (fibreSquareDiagonal f)).obj M) =
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          (pullback.diagonal f.left)).map ((etaleReductionExtendScalarsIso ℓ E.val n X).hom.app M) ≫
        (etaleReductionLowerShriekIsoOfCompactification ℓ E.val n
          (compactificationOverField (fibreSquareDiagonal f))).inv.app M)
    (hA : Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
        (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
        (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
        (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n) =
      etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E (fibreSquareFst f) n) :
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
            (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback.fst f.left f.left)
            (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      ((Etale.derivedExtendScalarsUpperShriekMap
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).app
          (Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val (n + 1))
            (pullback.fst f.left f.left)) ≫
          (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
            (pullback.diagonal f.left)).map
            (Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
              (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
              (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
              (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n)).hom) ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val n) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom := by
  have : IsSeparated f.left :=
    have : IsSeparated (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
    IsSeparated.of_comp f.left Y.hom
  have : IsClosedImmersion (fibreSquareDiagonal f).left :=
    inferInstanceAs (IsClosedImmersion (pullback.diagonal f.left))
  exact map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction ℓ E f
    d n (map_etaleReductionUnitIso_hom_comp_derivedExtendScalarsConstantComplexIso_hom ℓ E n)
    e hC
    (map_etaleReductionUpperShriekIso_hom_app_comp_of_lowerShriek ℓ E.val n
      (fibreSquareDiagonal f) hB) hA

/-- **The composition isomorphisms `RΔ^! ω_{p₁} ≅ Λ_X` of the diagonal are compatible with the
change of level** (the hypothesis `hε` of
`etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries`), given `hC` and `hA` of
`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction`. For the
chosen compactification `Δ = p ∘ i` of the diagonal (`compactificationOverField`), the reduction
comparisons of the pullback `i^*` are compatible with `β` and with `Ψ Li^* ≅ Li^* Ψ`
(`map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso`), and the reduction
comparison `γ_p` of the proper `p` (`etaleReductionLowerShriekIso`) is compatible with `β` and
with the commutation of `Ψ` with `Rp_! ≅ Rp_*`
(`map_etaleReductionLowerShriekIso_inv_app_comp`). Together they give the statement `hB` of
`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_proEtale`
by `derivedExtendScalarsLowerShriekIso_inv_app_comp_of_compactification`. -/
theorem map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_compactification
    (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)]
    (e : (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareDiagonal f)).obj
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareFst f)).obj
          (𝟙_ _)) ⟶ 𝟙_ _)
    (hC : ∀ m : ℕ, (etaleReduction ℓ E.val m X).map e ≫ (etaleReductionUnitIso ℓ E.val m X).hom =
      (etaleReductionUpperShriekIso ℓ E.val m (fibreSquareDiagonal f)).hom.app _ ≫
        (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val m)
          (pullback.diagonal f.left)).map
          (etaleReductionRelativeDualizingComplexIso ℓ E (fibreSquareFst f) m).hom ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val m) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom)
    (hA : Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
        (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
        (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
        (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n) =
      etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E (fibreSquareFst f) n) :
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
            (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback.fst f.left f.left)
            (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      ((Etale.derivedExtendScalarsUpperShriekMap
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).app
          (Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val (n + 1))
            (pullback.fst f.left f.left)) ≫
          (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
            (pullback.diagonal f.left)).map
            (Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
              (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
              (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
              (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n)).hom) ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val n) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom := by
  have : IsSeparated f.left :=
    have : IsSeparated (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
    IsSeparated.of_comp f.left Y.hom
  have : IsClosedImmersion (fibreSquareDiagonal f).left :=
    inferInstanceAs (IsClosedImmersion (pullback.diagonal f.left))
  exact map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_proEtale ℓ E f d n e
    hC (derivedExtendScalarsLowerShriekIso_inv_app_comp_of_compactification ℓ E.val n
      (fibreSquareDiagonal f)
      (map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso ℓ E.val n _)
      (map_etaleReductionLowerShriekIso_inv_app_comp ℓ E.val n _)) hA


/-- **The composition isomorphisms `RΔ^! ω_{p₁} ≅ Λ_X` of the diagonal are compatible with the
change of level** (the hypothesis `hε` of
`etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries`), given `hC` of
`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction` and, in place
of `hA`, at every level `m`:
* `hσ`: the reduction comparisons `γ` of `Rf_!` and `Rp₁_!` of the chosen compactifications are
  compatible with compact-support base change (`EtaleReductionLowerShriekBaseChangeCompatible`);
* `hU`: the reduction comparison `υ_f` of the pullback is compatible with the unit comparisons
  `Lf^* 𝒪_E ≅ 𝒪_E`, `red_m 𝒪_E ≅ Λ` and `Lf^* Λ_Y ≅ Λ_X`.
They give `hA` by `derivedExtendScalarsDualizingComplexPullbackFstIso_eq_of_compatible`. -/
theorem map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_compatible
    (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)]
    (e : (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareDiagonal f)).obj
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareFst f)).obj
          (𝟙_ _)) ⟶ 𝟙_ _)
    (hC : ∀ m : ℕ, (etaleReduction ℓ E.val m X).map e ≫ (etaleReductionUnitIso ℓ E.val m X).hom =
      (etaleReductionUpperShriekIso ℓ E.val m (fibreSquareDiagonal f)).hom.app _ ≫
        (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val m)
          (pullback.diagonal f.left)).map
          (etaleReductionRelativeDualizingComplexIso ℓ E (fibreSquareFst f) m).hom ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val m) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom)
    (hσ : ∀ m : ℕ, EtaleReductionLowerShriekBaseChangeCompatible ℓ E.val m
      (isPullback_fibreSquare f)
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.val m (compactificationOverField f))
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.val m
        (compactificationOverField (fibreSquareFst f))))
    (hU : ∀ m : ℕ, (etaleReduction ℓ E.val m X).map
          (Functor.Monoidal.εIso (boundedConstructibleUpperStar
            (Profinite.padicIntegersRingObj ℓ E.val) ℓ f)).inv ≫
        (etaleReductionUnitIso ℓ E.val m X).hom =
      (etaleReductionUpperStarIso ℓ E.val m f).hom.app (𝟙_ _) ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val m)) f.left)).map
          (etaleReductionUnitIso ℓ E.val m Y).hom ≫
        (Etale.leftDerivedUpperStarUnitIso _ f.left).hom) :
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
            (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback.fst f.left f.left)
            (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      ((Etale.derivedExtendScalarsUpperShriekMap
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).app
          (Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val (n + 1))
            (pullback.fst f.left f.left)) ≫
          (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
            (pullback.diagonal f.left)).map
            (Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
              (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
              (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
              (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n)).hom) ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val n) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom :=
  map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_compactification ℓ E f d n e
    hC (derivedExtendScalarsDualizingComplexPullbackFstIso_eq_of_compatible ℓ E f d n hσ hU)

end AlgebraicGeometry.ProEtale.CondensedRing
