/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.IntegralReductionIterate
public import WeilConjectures.TraceFormula.IntegralCompactPullbackReduction

/-!

# The reduction modulo `ℓⁿ` of the integral global operator

For a proper endomorphism `Φ` of `X` and an integral Frobenius correspondence
`θ : LΦ^* K ⟶ K`, the reduction modulo `ℓⁿ` of the operator `T_{c_m}(θ_m)` on `RΓ_c(X, K)` is the
operator `T_{c_m}((θ̄_n)_m)` on `RΓ_c(X, K_n)`, through an isomorphism
`RΓ(s, RΓ_c(X, K)_{𝒪_E ⧸ ℓⁿ}) ≅ RΓ_c(X, K_n)`
(`ProEtale.CondensedRing.PadicIntegersRingObj.exists_pointReduction_map_frobeniusCompactOperator`).

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'

section Transport

/-- Components of natural transformations `p₁ : F₁ ⟶ G₁ ⋙ F₁` and `p₂ : F₂ ⟶ G₂ ⋙ F₂` related by
an equality `G₁ = G₂` and an isomorphism `F₁ ≅ F₂`, followed by a morphism `w : G₂ K ⟶ N`. -/
lemma _root_.CategoryTheory.NatTrans.app_comp_map_eqToHom_comp_of_eq {C D : Type*} [Category C]
    [Category D] {F₁ F₂ : C ⥤ D} {G₁ G₂ : C ⥤ C} (p₁ : F₁ ⟶ G₁ ⋙ F₁) (p₂ : F₂ ⟶ G₂ ⋙ F₂)
    (eG : G₁ = G₂) (c : F₁ ≅ F₂)
    (h : p₁ ≫ Functor.whiskerRight (eqToHom eG) F₁ ≫ Functor.whiskerLeft G₂ c.hom = c.hom ≫ p₂)
    (K : C) {N : C} (w : G₂.obj K ⟶ N) :
    p₁.app K ≫ F₁.map (eqToHom (by rw [eG]) ≫ w) ≫ c.hom.app N =
      c.hom.app K ≫ p₂.app K ≫ F₂.map w := by
  subst eG
  have e := NatTrans.congr_app h K
  simp only [eqToHom_refl, Functor.whiskerRight_id', Category.id_comp, NatTrans.comp_app,
    Functor.whiskerLeft_app] at e
  simp only [eqToHom_refl, Category.id_comp]
  rw [c.hom.naturality w, reassoc_of% e]

/-- The pullbacks `h^♯` on compactly supported cohomology of equal endomorphisms over equal
structure morphisms agree, up to the transports. The comparison is made on natural
transformations, where the definitions need not be unfolded. -/
private lemma lowerShriekPullback_congr {X' s' : Scheme.{u}} {a₁ a₂ : X' ⟶ s'} (ea : a₁ = a₂)
    {h₁ h₂ : X' ⟶ X'} (eh : h₁ = h₂) [IsProper h₁] [IsProper h₂] [QuasiCompact a₁]
    [QuasiCompact a₂] [HasCompactification a₁] [HasCompactification a₂]
    (ha₁ : h₁ ≫ a₁ = a₁) (ha₂ : h₂ ≫ a₂ = a₂) :
    Etale.lowerShriekPullback (integersModPowCoeff.{u} ℓ E.1 n) h₁ ha₁ ≫
        Functor.whiskerRight (eqToHom (by rw [eh]) :
          L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) h₁) ⟶
            L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) h₂)) _ ≫
        Functor.whiskerLeft _ (Etale.rightDerivedLowerShriekCongrIso
          (integersModPowCoeff.{u} ℓ E.1 n) ea).hom =
      (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.1 n) ea).hom ≫
        Etale.lowerShriekPullback (integersModPowCoeff.{u} ℓ E.1 n) h₂ ha₂ := by
  subst eh ea
  simp only [Etale.rightDerivedLowerShriekCongrIso_refl, eqToHom_refl, Functor.whiskerRight_id',
    Iso.refl_hom, Functor.whiskerLeft_id', Category.comp_id, Category.id_comp]

/-- The components of the pullbacks `h^♯` of equal endomorphisms over equal structure morphisms
agree, up to the transports. -/
private lemma lowerShriekPullback_app_congr {X' s' : Scheme.{u}} {a₁ a₂ : X' ⟶ s'}
    (ea : a₁ = a₂) {h₁ h₂ : X' ⟶ X'} (eh : h₁ = h₂) [IsProper h₁] [IsProper h₂]
    [QuasiCompact a₁] [QuasiCompact a₂] [HasCompactification a₁] [HasCompactification a₂]
    (ha₁ : h₁ ≫ a₁ = a₁) (ha₂ : h₂ ≫ a₂ = a₂)
    (K' : DerivedCategory (Sheaf X'.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))))
    {N : DerivedCategory (Sheaf X'.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))}
    (w : (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) h₂)).obj K' ⟶
      N) :
    (Etale.lowerShriekPullback (integersModPowCoeff.{u} ℓ E.1 n) h₁ ha₁).app K' ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
          a₁).map (eqToHom (by rw [eh]) ≫ w) ≫
        (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.1 n) ea).hom.app N =
      (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.1 n) ea).hom.app K' ≫
        (Etale.lowerShriekPullback (integersModPowCoeff.{u} ℓ E.1 n) h₂ ha₂).app K' ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
          a₂).map w :=
  NatTrans.app_comp_map_eqToHom_comp_of_eq _ _ (by rw [eh]) _
    (lowerShriekPullback_congr ℓ E n ea eh ha₁ ha₂) K' w

end Transport

/-- **The reduction of the global operator**: the reduction modulo `ℓⁿ` of the operator
`T_{c_m}(θ_m)` on `RΓ_c(X, K)` is the operator `T_{c_m}((θ̄_n)_m)` on `RΓ_c(X, K_n)`, through an
isomorphism `RΓ(s, RΓ_c(X, K)_{𝒪_E ⧸ ℓⁿ}) ≅ RΓ_c(X, K_n)`. -/
theorem exists_pointReduction_map_frobeniusCompactOperator {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) :
    ∃ e : (pointReduction ℓ k E n).obj ((boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).obj K) ≅
        (Etale.compactlySupportedGlobalSections
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) X.hom).obj
            ((etaleReduction ℓ E.1 n X).obj K),
      (pointReduction ℓ k E n).map (frobeniusCompactOperator ℓ E.1 θ m) ≫ e.hom =
        e.hom ≫ Etale.frobeniusCompactOperator (integersModPowCoeff.{u} ℓ E.1 n) Φ.left (Over.w Φ)
          (etaleReductionFrobenius ℓ E n θ) m := by
  have := HasCompactification.of_over (toPoint X)
  have : QuasiCompact (toPoint X).left := quasiCompact_left_of_over (toPoint X)
  have hh : (frobeniusIterate Φ m).left ≫ (toPoint X).left = (toPoint X).left :=
    (Over.comp_left _ _ _ _ _).symm.trans (congrArg Over.Hom.left (comp_toPoint _))
  refine ⟨(Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
    (point k).left).mapIso ((etaleReductionChosenShriekIso ℓ E n (toPoint X)).app K ≪≫
      (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.1 n)
        (toPoint_left X)).app ((etaleReduction ℓ E.1 n X).obj K)), ?_⟩
  have hKL := etaleReduction_map_compactPullback_app ℓ E n (frobeniusIterate Φ m) hh K
  have hθ := etaleReduction_map_frobeniusCoefficientIterate ℓ E n θ m
  have hnat := (etaleReductionChosenShriekIso ℓ E n (toPoint X)).hom.naturality
    (frobeniusCoefficientIterate θ m)
  have htr := lowerShriekPullback_app_congr ℓ E n (toPoint_left X) (frobeniusIterate_left Φ m)
    (h₂ := ProEtale.iterateHom Φ.left m) hh
    (ProEtale.iterateHom_comp_of_comp_eq (Over.w Φ) m) ((etaleReduction ℓ E.1 n X).obj K)
    (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m)
  simp only [Functor.comp_map] at hnat
  simp only [Functor.map_comp, Category.assoc] at htr
  have core : (etaleReduction ℓ E.1 n (point k)).map
        ((compactPullback ℓ E.1 (frobeniusIterate Φ m)).app K) ≫
      (etaleReduction ℓ E.1 n (point k)).map
        ((boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).map
          (frobeniusCoefficientIterate θ m)) ≫
      (etaleReductionChosenShriekIso ℓ E n (toPoint X)).hom.app K ≫
      (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.1 n)
        (toPoint_left X)).hom.app ((etaleReduction ℓ E.1 n X).obj K) =
      (etaleReductionChosenShriekIso ℓ E n (toPoint X)).hom.app K ≫
      (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.1 n)
        (toPoint_left X)).hom.app ((etaleReduction ℓ E.1 n X).obj K) ≫
      (Etale.lowerShriekPullback (integersModPowCoeff.{u} ℓ E.1 n)
        (ProEtale.iterateHom Φ.left m) (ProEtale.iterateHom_comp_of_comp_eq (Over.w Φ) m)).app
          ((etaleReduction ℓ E.1 n X).obj K) ≫
      (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
        X.hom).map (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m) := by
    simp only [reassoc_of% hnat, hθ, Functor.map_comp, Category.assoc, reassoc_of% hKL, htr]
  have hcore := congrArg (Etale.rightDerivedGlobalSections
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) (point k).left).map core
  simp only [pointReduction, Functor.comp_map, Functor.mapIso_hom, Iso.trans_hom, Iso.app_hom,
    frobeniusCompactOperator, Etale.frobeniusCompactOperator, Etale.correspondenceOperator]
  simp only [Functor.map_comp, Category.assoc] at hcore ⊢
  exact hcore

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
