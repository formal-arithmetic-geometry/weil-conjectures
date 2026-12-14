/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OverFibreSquare
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationReductionOrientation
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTransitionUpperStar
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransition

/-!
# The dualizing complex of the first projection under the change of level

Let `f : X ⟶ Y` be smooth of relative dimension `d` and `p₁, p₂ : X ×_Y X ⟶ X` the projections.
Write `Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ` for the étale change of level, `red_m` for the reductions
modulo `ℓᵐ` read on the étale site, `β : Ψ ∘ red_{n+1} ≅ red_n`
(`ProEtale.CondensedRing.etaleReductionExtendScalarsIso`), `υ` the reduction comparisons of the
pullbacks (`ProEtale.CondensedRing.etaleReductionUpperStarIso`) and
`R_{g,m} : red_m(Rg^! 𝒪_E) ≅ ω_{g,m}`
(`ProEtale.CondensedRing.etaleReductionRelativeDualizingComplexIso`).

The hypothesis `hA` of
`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction`
compares two identifications `Ψ ω_{p₁} ≅ ω'_{p₁}`: the one obtained from `Ψ ω_f ≅ ω'_f` by smooth
base change (`Etale.derivedExtendScalarsDualizingComplexPullbackFstIso`), and the one induced by
`β` and `R_{p₁}`. This file derives `hA` from an `𝒪_E`-morphism
`φ : Lp₂^* Rf^! 𝒪_E ⟶ Rp₁^! 𝒪_E` whose reductions at the levels `n + 1` and `n` are, through `υ`,
`R_f` and `R_{p₁}`, the base change maps `Lp₂^* ω_f ⟶ ω_{p₁}`
(`Etale.dualizingComplexBaseChangeMap`)
(`derivedExtendScalarsDualizingComplexPullbackFstIso_eq_of_etaleReduction`).
The remaining inputs are the compatibility of `υ_{p₂}` with the change of level
(`map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso`)
and the naturality of `β`.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

/-- The bookkeeping behind `hA`. Let `θ : P₁ ⋙ Ψ ⟶ Ψ' ⋙ P₀` be a natural transformation, and, at
the levels `1` and `0`, morphisms `φ_i : a_i ⟶ r_i` and isomorphisms `R'_i : r_i ≅ w_i`,
`υ_i : a_i ≅ P_i s_i`, `R_i : s_i ≅ o_i`, `F_i : w_i ≅ P_i o_i` with
`φ_i ≫ R'_i = υ_i ≫ P_i R_i ≫ F_i⁻¹`. If `β` is compatible with `φ` and, through `θ`, with `υ`,
then the identification `Ψ w₁ ≅ w₀` obtained from `v = Ψ' R₁⁻¹ ≫ β_s ≫ R₀` through `F` and `θ`
is `Ψ R'₁⁻¹ ≫ β_r ≫ R'₀`. -/
private lemma CategoryTheory.NatTrans.map_hom_comp_app_comp_map_comp_inv_eq
    {A₁ A₀ B₁ B₀ : Type*} [Category A₁] [Category A₀] [Category B₁] [Category B₀]
    {Ψ : A₁ ⥤ A₀} {Ψ' : B₁ ⥤ B₀} {P₁ : B₁ ⥤ A₁} {P₀ : B₀ ⥤ A₀} (θ : P₁ ⋙ Ψ ⟶ Ψ' ⋙ P₀)
    {a₁ r₁ w₁ : A₁} {a₀ r₀ w₀ : A₀} {s₁ o₁ : B₁} {s₀ o₀ : B₀}
    (φ₁ : a₁ ⟶ r₁) (φ₀ : a₀ ⟶ r₀) (R'₁ : r₁ ≅ w₁) (R'₀ : r₀ ≅ w₀)
    (υ₁ : a₁ ≅ P₁.obj s₁) (υ₀ : a₀ ≅ P₀.obj s₀) (R₁ : s₁ ≅ o₁) (R₀ : s₀ ≅ o₀)
    (F₁ : w₁ ≅ P₁.obj o₁) (F₀ : w₀ ≅ P₀.obj o₀)
    (βa : Ψ.obj a₁ ⟶ a₀) (βr : Ψ.obj r₁ ⟶ r₀) (βs : Ψ'.obj s₁ ⟶ s₀)
    (hφ : Ψ.map φ₁ ≫ βr = βa ≫ φ₀) (hυ : Ψ.map υ₁.hom ≫ θ.app s₁ ≫ P₀.map βs = βa ≫ υ₀.hom)
    (h₁ : φ₁ ≫ R'₁.hom = υ₁.hom ≫ P₁.map R₁.hom ≫ F₁.inv)
    (h₀ : φ₀ ≫ R'₀.hom = υ₀.hom ≫ P₀.map R₀.hom ≫ F₀.inv) :
    Ψ.map F₁.hom ≫ θ.app o₁ ≫ P₀.map (Ψ'.map R₁.inv ≫ βs ≫ R₀.hom) ≫ F₀.inv =
      Ψ.map R'₁.inv ≫ βr ≫ R'₀.hom := by
  have hq : IsIso (Ψ.map (υ₁.hom ≫ P₁.map R₁.hom ≫ F₁.inv)) := inferInstance
  rw [← cancel_epi (Ψ.map (υ₁.hom ≫ P₁.map R₁.hom ≫ F₁.inv))]
  have hθ := θ.naturality R₁.hom
  simp only [Functor.comp_obj, Functor.comp_map] at hθ
  calc Ψ.map (υ₁.hom ≫ P₁.map R₁.hom ≫ F₁.inv) ≫ Ψ.map F₁.hom ≫ θ.app o₁ ≫
        P₀.map (Ψ'.map R₁.inv ≫ βs ≫ R₀.hom) ≫ F₀.inv
      = Ψ.map υ₁.hom ≫ (Ψ.map (P₁.map R₁.hom) ≫ θ.app o₁) ≫
          P₀.map (Ψ'.map R₁.inv) ≫ P₀.map βs ≫ P₀.map R₀.hom ≫ F₀.inv := by
        simp only [Functor.map_comp, assoc, ← Functor.map_comp_assoc Ψ F₁.inv, Iso.inv_hom_id,
          Functor.map_id, id_comp]
    _ = Ψ.map υ₁.hom ≫ θ.app s₁ ≫ P₀.map βs ≫ P₀.map R₀.hom ≫ F₀.inv := by
        rw [hθ, assoc, ← P₀.map_comp_assoc, ← Ψ'.map_comp, Iso.hom_inv_id, Ψ'.map_id, P₀.map_id,
          id_comp]
    _ = Ψ.map (φ₁ ≫ R'₁.hom) ≫ Ψ.map R'₁.inv ≫ βr ≫ R'₀.hom := by
        rw [reassoc_of% hυ, ← h₀, ← reassoc_of% hφ, Functor.map_comp, assoc,
          ← Ψ.map_comp_assoc R'₁.hom, Iso.hom_inv_id, Ψ.map_id, id_comp]
    _ = _ := by rw [h₁]

/-- The naturality of `β : F ⋙ G ⟶ H`, with `(F ⋙ G).map φ` spelled `G.map (F.map φ)`. Proved for
variable functors, where the two spellings are compared cheaply. -/
private lemma CategoryTheory.NatTrans.map_map_comp_app {C D E : Type*} [Category C] [Category D]
    [Category E] {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (β : F ⋙ G ⟶ H) {c c' : C} (φ : c ⟶ c') :
    G.map (F.map φ) ≫ β.app c' = β.app c ≫ H.map φ :=
  β.naturality φ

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

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [SmoothOfRelativeDimension d f.left] in
/-- The components of `β` are the isomorphisms `etaleReductionExtendScalarsIsoApp`. Stated for a
variable complex `K`, where the comparison is cheap. -/
private lemma etaleReductionExtendScalarsIso_hom_app_eq {Z : Over (Spec (.of k))}
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] (n : ℕ)
    (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReductionExtendScalarsIso ℓ E.val n Z).hom.app K =
      (etaleReductionExtendScalarsIsoApp ℓ E.val n Z K).hom :=
  rfl

/-- `derivedExtendScalarsDualizingComplexPullbackFstIso_eq_of_etaleReduction` for variable
complexes `K` on `X` and `L` on `X ×_Y X` in place of `Rf^! 𝒪_E` and `Rp₁^! 𝒪_E`: at a variable
complex, the spellings `(F ⋙ G).obj K` and `G.obj (F.obj K)` are compared cheaply. -/
private lemma derivedExtendScalarsDualizingComplexPullbackFstIso_eq_of_etaleReduction_aux (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)]
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (L : Dᵇc((fibreSquare f).left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (φ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ
      (fibreSquareSnd f)).obj K ⟶ L)
    (R : ∀ m : ℕ, (etaleReduction ℓ E.val m X).obj K ≅
      Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val m) f.left)
    (R' : ∀ m : ℕ, (etaleReduction ℓ E.val m (fibreSquare f)).obj L ≅
      Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val m) (pullback.fst f.left f.left))
    (h : ∀ m : ℕ, (etaleReduction ℓ E.val m (fibreSquare f)).map φ ≫ (R' m).hom =
      (etaleReductionUpperStarIso ℓ E.val m (fibreSquareSnd f)).hom.app K ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val m))
          (pullback.snd f.left f.left))).map (R m).hom ≫
        Etale.dualizingComplexBaseChangeMap (integersModPowCoeff.{u} ℓ E.val m)
          (IsPullback.of_hasPullback f.left f.left).flip) :
    Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
        (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
        (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
        (((integersModPowDerivedExtendScalars ℓ E.val n X.left).mapIso (R (n + 1))).symm ≪≫
          etaleReductionExtendScalarsIsoApp ℓ E.val n X K ≪≫ R n) =
      ((integersModPowDerivedExtendScalars ℓ E.val n (fibreSquare f).left).mapIso
          (R' (n + 1))).symm ≪≫
        etaleReductionExtendScalarsIsoApp ℓ E.val n (fibreSquare f) L ≪≫ R' n := by
  have hφ := CategoryTheory.NatTrans.map_map_comp_app
    (etaleReductionExtendScalarsIso ℓ E.val n (fibreSquare f)).hom φ
  have hυ := map_etaleReductionUpperStarIso_hom_app_comp_derivedExtendScalarsPullbackIso ℓ E.val
    n (fibreSquareSnd f) K
  rw [etaleReductionExtendScalarsIso_hom_app_eq, etaleReductionExtendScalarsIso_hom_app_eq] at hφ hυ
  ext
  exact CategoryTheory.NatTrans.map_hom_comp_app_comp_map_comp_inv_eq
    (Etale.derivedExtendScalarsPullbackIso
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
      (pullback.snd f.left f.left)).hom
    ((etaleReduction ℓ E.val (n + 1) (fibreSquare f)).map φ)
    ((etaleReduction ℓ E.val n (fibreSquare f)).map φ) (R' (n + 1)) (R' n)
    ((etaleReductionUpperStarIso ℓ E.val (n + 1) (fibreSquareSnd f)).app K)
    ((etaleReductionUpperStarIso ℓ E.val n (fibreSquareSnd f)).app K) (R (n + 1)) (R n)
    (Etale.dualizingComplexPullbackFstIso _ f.left d)
    (Etale.dualizingComplexPullbackFstIso _ f.left d) _ _ _ hφ hυ (h (n + 1)) (h n)

/-- **The identification `Ψ ω_{p₁} ≅ ω'_{p₁}` obtained by smooth base change is the one induced by
the change of level** (the hypothesis `hA` of
`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_etaleReduction`), given an
`𝒪_E`-morphism `φ : Lp₂^* Rf^! 𝒪_E ⟶ Rp₁^! 𝒪_E` whose reductions at the levels `n + 1` and `n`
are the base change maps `Lp₂^* ω_f ⟶ ω_{p₁}` (`Etale.dualizingComplexBaseChangeMap`), through
the reduction comparison `υ_{p₂}` (`etaleReductionUpperStarIso`) and the identifications
`red_m(Rg^! 𝒪_E) ≅ ω_g` (`etaleReductionRelativeDualizingComplexIso`) for `g = f, p₁`. -/
theorem derivedExtendScalarsDualizingComplexPullbackFstIso_eq_of_etaleReduction (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)]
    (φ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ
          (fibreSquareSnd f)).obj
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _)) ⟶
      (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val (fibreSquareFst f)).obj (𝟙_ _))
    (hφ : ∀ m : ℕ,
      (etaleReduction ℓ E.val m (fibreSquare f)).map φ ≫
          (etaleReductionRelativeDualizingComplexIso ℓ E (fibreSquareFst f) m).hom =
        (etaleReductionUpperStarIso ℓ E.val m (fibreSquareSnd f)).hom.app
            ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val f).obj (𝟙_ _)) ≫
          (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val m))
            (pullback.snd f.left f.left))).map
            (etaleReductionRelativeDualizingComplexIso ℓ E f m).hom ≫
          Etale.dualizingComplexBaseChangeMap (integersModPowCoeff.{u} ℓ E.val m)
            (IsPullback.of_hasPullback f.left f.left).flip) :
    Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
        (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
        (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
        (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n) =
      etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E (fibreSquareFst f) n :=
  derivedExtendScalarsDualizingComplexPullbackFstIso_eq_of_etaleReduction_aux ℓ E f d n _ _ φ _ _ hφ

end AlgebraicGeometry.ProEtale.CondensedRing
