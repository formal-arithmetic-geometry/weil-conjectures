/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.VerdierDualEvaluation
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.RelativeMap
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
public import WeilConjectures.CategoryTheory.Adjunction.RightAdjointUniqCompId

/-!
# The evaluation of a proper direct image through the projection formula

For proper `a : X ⟶ s = Spec Ω` and `K ∈ D(X, Λ)`, the evaluation of `L = Ra_! K` followed by
`ω_s ≅ Λ` is `Ra_! K ⊗ 𝔻L ≅ Ra_!(K ⊗ La^* 𝔻L) ⟶ Ra_!(K ⊗ 𝔻_X K) ⟶ Ra_! ω_X ⟶ Λ`: the projection
formula, the Verdier-duality exchange followed by the counit of `La^* ⊣ Ra_*`, the evaluation of
`K` and the counit of `Ra_! ⊣ Ra^!`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.projectionIsoApp_comp_evaluation`).

## Implementation details

The evaluation of `Ra_! K` is the inverse of the tensor–Hom exchange followed by the
mixed-support cup product, the evaluation of `K` and the counit of `Ra_! ⊣ Ra^!` at `ω_s`. The
identification `Ra^! ω_s ≅ ω_X` is `Ra^!` of `ω_s ≅ Λ`, so the counit at `ω_s` is the counit at
`Λ` read through `ω_s ≅ Λ`. The assembly is an abstract statement about functors, all of whose
arguments are unified from the goal.
-/

@[expose] public section

universe u' u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

omit [Finite Λ] in
/-- An abstract form of the evaluation of a direct image through the projection formula: a
composite through the projection map `p₁`, the exchange `E ≫ R ρ`, a counit `ε₁`, an evaluation
`ev` and a map `c₁` is the composite through `E`, the projection map `p₂`, the counit `ε₂`, an
evaluation `ev'`, a map `c₂` and `ι`, as soon as the pieces are compatible. -/
private lemma projection_comp_map_comp_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (F : 𝒟 ⥤ 𝒞) (Tx : 𝒟 ⥤ 𝒟) (Ts : 𝒞 ⥤ 𝒞) (G : 𝒞 ⥤ 𝒟) (R : 𝒟 ⥤ 𝒞)
    {M U W : 𝒞} {Z Dx Ux Wx : 𝒟} (E : M ⟶ R.obj Z) (ρ : Z ⟶ Dx)
    (p₁ : Ts.obj M ⟶ F.obj (Tx.obj (G.obj M)))
    (p₂ : Ts.obj (R.obj Z) ⟶ F.obj (Tx.obj (G.obj (R.obj Z))))
    (ε₁ : G.obj (R.obj Dx) ⟶ Dx) (ε₂ : G.obj (R.obj Z) ⟶ Z)
    (ev : Tx.obj Dx ⟶ Wx) (ev' : Tx.obj Z ⟶ Ux) (φ : Ux ⟶ Wx) (c₁ : F.obj Wx ⟶ W)
    (c₂ : F.obj Ux ⟶ U) (ι : U ⟶ W) (mc : Ts.obj (R.obj Z) ⟶ F.obj (Tx.obj Z))
    (hp : Ts.map E ≫ p₂ = p₁ ≫ F.map (Tx.map (G.map E)))
    (hε : G.map (R.map ρ) ≫ ε₁ = ε₂ ≫ ρ) (hev : Tx.map ρ ≫ ev = ev' ≫ φ)
    (hc : F.map φ ≫ c₁ = c₂ ≫ ι) (hmc : mc = p₂ ≫ F.map (Tx.map ε₂))
    (ev₀ : Ts.obj M ⟶ U) (hev₀ : ev₀ = Ts.map E ≫ mc ≫ F.map ev' ≫ c₂) :
    p₁ ≫ F.map (Tx.map (G.map (E ≫ R.map ρ) ≫ ε₁) ≫ ev) ≫ c₁ = ev₀ ≫ ι := by
  subst hev₀
  have hev' : F.map (Tx.map ρ) ≫ F.map ev ≫ c₁ = F.map ev' ≫ c₂ ≫ ι := by
    rw [← F.map_comp_assoc, hev, F.map_comp_assoc, hc]
  subst hmc
  rw [G.map_comp, Category.assoc, hε]
  simp only [Functor.map_comp, Category.assoc]
  rw [hev', reassoc_of% hp]

section Generic

attribute [local instance high] SymmetricCategory.toBraidedCategory

variable (𝒜 : Type u') [Category.{u + 1} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{u + 1} 𝒜]
  [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜] [SymmetricCategory 𝒜] [MonoidalClosed 𝒜]
  [Abelian.HasFunctorialFlatResolution 𝒜]
  {F𝒜 : 𝒜 → 𝒜 → Type (u + 1)} {C𝒜 : 𝒜 → Type (u + 1)}
  [∀ X Y, FunLike (F𝒜 X Y) (C𝒜 X) (C𝒜 Y)] [ConcreteCategory.{u + 1} 𝒜 F𝒜]
  [Etale.UpperStarPreservesFlat 𝒜] [(CategoryTheory.forget 𝒜).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u + 1, u + 1} (CategoryTheory.forget 𝒜)]
  [∀ Z : Scheme.{u}, Z.smallEtaleTopology.HasSheafCompose (CategoryTheory.forget 𝒜)]

/-- The evaluation of `Ra_! M` is the inverse of the tensor–Hom exchange
`Ra_* RHom(M, G N) ≅ RHom(Ra_! M, N)` followed by the exchange pairing. -/
private lemma ihom_ev_app_rightDerivedLowerShriek_eq' {X Y : Scheme.{u}} (a : X ⟶ Y)
    [HasCompactification a] [IsIso (projectionMap 𝒜 a)]
    {G : DerivedCategory (Sheaf Y.smallEtaleTopology 𝒜) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology 𝒜)} (adj : R(a)_![𝒜] ⊣ G)
    (M : DerivedCategory (Sheaf X.smallEtaleTopology 𝒜))
    (N : DerivedCategory (Sheaf Y.smallEtaleTopology 𝒜)) :
    (ihom.ev ((R(a)_![𝒜]).obj M)).app N =
      (R(a)_![𝒜]).obj M ◁
          ((derivedHomLowerShriekIsoOfAdjunction 𝒜 a adj).app (op M)).inv.app N ≫
        mixedSupportCupProduct 𝒜 a M _ ≫ (R(a)_![𝒜]).map (derivedHomEvaluation 𝒜 M (G.obj N)) ≫
          adj.counit.app N := by
  change _ = _ ≫ exchangePairing 𝒜 a adj M N
  rw [← uncurry_derivedHomLowerShriekIsoOfAdjunction_hom_app_app]
  erw [← MonoidalClosed.uncurry_natural_left, Iso.inv_hom_id_app]
  exact (MonoidalClosed.uncurry_id_eq_ev _ _).symm

end Generic

/-- The isomorphism `Rf^! ≅ Rf'^!` along an equation `f = f'`, at the unit, is the identification
of the dualizing complexes. -/
private lemma rightDerivedUpperShriekIsoOfEq_hom_app_unit {X S : Scheme.{u}} {f f' : X ⟶ S}
    [HasCompactification f] [HasCompactification f'] (e : f = f') :
    (rightDerivedUpperShriekIsoOfEq (Λ := Λ) e).hom.app (𝟙_ _) =
      eqToHom (dualizingComplex_eq_of_eq Λ e) := by
  subst e
  rfl

/-- The isomorphism `Rf^! ≅ Rf'^!` along an equation `f = f'` is the conjugate of the
isomorphism `Rf'_! ≅ Rf_!`. -/
private lemma rightDerivedUpperShriekIsoOfEq_hom_eq_conjugateEquiv' {X Y : Scheme.{u}}
    {f f' : X ⟶ Y} [HasCompactification f] [HasCompactification f'] (h : f = f') :
    (rightDerivedUpperShriekIsoOfEq (Λ := Λ) h).hom =
      conjugateEquiv (rightDerivedUpperShriekAdjunction Λ f)
        (rightDerivedUpperShriekAdjunction Λ f') (rightDerivedLowerShriekCongrIso Λ h).inv := by
  subst h
  exact (conjugateEquiv_id _).symm

/-- The identification `Ra^! ω_S ≅ ω_X` is `Ra^!` applied to `ω_S ≅ Λ`. -/
private lemma rightDerivedUpperShriekDualizingComplexIso_hom_comp_eqToHom {S X : Scheme.{u}}
    (a : X ⟶ S) [IsProper a] :
    (rightDerivedUpperShriekDualizingComplexIso Λ a (𝟙 _)
        (rightDerivedLowerShriekCompIso Λ a (𝟙 _))).hom ≫
      eqToHom (dualizingComplex_eq_of_eq Λ (Category.comp_id a)) =
    (R(a)^![Λ]).map (dualizingComplexIdIso Λ S).hom := by
  have hDdef : rightDerivedUpperShriekDualizingComplexIso Λ a (𝟙 S)
      (rightDerivedLowerShriekCompIso Λ a (𝟙 S)) =
      (((rightDerivedUpperShriekAdjunction Λ (a ≫ 𝟙 S)).ofNatIsoLeft
        (rightDerivedLowerShriekCompIso Λ a (𝟙 S))).rightAdjointUniq
        ((rightDerivedUpperShriekAdjunction Λ a).comp
          (rightDerivedUpperShriekAdjunction Λ (𝟙 S)))).symm.app (𝟙_ _) := rfl
  have hιdef : dualizingComplexIdIso Λ S =
      ((rightDerivedUpperShriekAdjunction Λ (𝟙 S)).rightAdjointUniq
        (Adjunction.id.ofNatIsoLeft
          (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S).symm)).app (𝟙_ _) := rfl
  rw [← rightDerivedUpperShriekIsoOfEq_hom_app_unit, hDdef, hιdef]
  exact Adjunction.rightAdjointUniq_ofNatIsoLeft_comp_inv_app_comp
    (rightDerivedUpperShriekAdjunction Λ (a ≫ 𝟙 S)) (rightDerivedUpperShriekAdjunction Λ a)
    (rightDerivedUpperShriekAdjunction Λ (𝟙 S)) (rightDerivedLowerShriekCompIso Λ a (𝟙 S))
    (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) S)
    (rightDerivedLowerShriekCongrIso Λ (Category.comp_id a))
    (rightDerivedLowerShriekCompIso_id_right_hom_app Λ a)
    (rightDerivedUpperShriekIsoOfEq (Category.comp_id a))
    (rightDerivedUpperShriekIsoOfEq_hom_eq_conjugateEquiv' _) (𝟙_ _)

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

section ProperInstance

attribute [local instance 2000] AlgebraicGeometry.HasCompactification.of_isProper

set_option hygiene false in
/-- The dualizing complex `ω_s` of the point. -/
local notation "ωₛ" => dualizingComplex Λ (𝟙 (Spec (.of Ω)))

set_option hygiene false in
/-- The object `RHom(K, Ra^! ω_s)`. -/
local notation "Zₐ" => ((RHom(X)[ModuleCat.{u + 1} Λ]).obj (op K)).obj ((R(a)^![Λ]).obj ωₛ)

set_option hygiene false in
/-- The identification `Ra^! ω_s ≅ ω_X`. -/
local notation "φₐ" => (rightDerivedUpperShriekDualizingComplexIso Λ a (𝟙 _)
  (rightDerivedLowerShriekCompIso Λ a (𝟙 _))).hom ≫
    eqToHom (dualizingComplex_eq_of_eq Λ (Category.comp_id a))

/-- The evaluation of `K` read through `RHom(K, φ)`. -/
private lemma whiskerLeft_map_comp_verdierDualEvaluation'
    {ω : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (φ : ω ⟶ dualizingComplex Λ a) :
    K ◁ ((RHom(X)[ModuleCat.{u + 1} Λ]).flip.map φ).app (op K) ≫ verdierDualEvaluation Λ a K =
      derivedHomEvaluation _ K ω ≫ φ :=
  (ihom.ev K).naturality φ

/-- The evaluation of `K` read through `RHom(K, φₐ)`, with the derived tensor product spelled as
a bifunctor. -/
private lemma map_derivedTensor_map_comp_verdierDualEvaluation :
    ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K).map
        (((RHom(X)[ModuleCat.{u + 1} Λ]).obj (op K)).map (φₐ)) ≫ verdierDualEvaluation Λ a K =
      derivedHomEvaluation _ K ((R(a)^![Λ]).obj ωₛ) ≫ φₐ :=
  whiskerLeft_map_comp_verdierDualEvaluation' _

/-- The evaluation of `Ra_! K` is the inverse of the tensor–Hom exchange followed by the
mixed-support cup product, the evaluation of `K` and the counit of `Ra_! ⊣ Ra^!`. -/
private lemma verdierDualEvaluation_rightDerivedLowerShriek_eq_exchange' :
    verdierDualEvaluation Λ (𝟙 _) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
      ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).map
          (((derivedHomRightDerivedLowerShriekIsoOfFinite Λ a).inv.app (op K)).app ωₛ) ≫
        mixedSupportCupProduct (ModuleCat.{u + 1} Λ) a K Zₐ ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map (derivedHomEvaluation _ K ((R(a)^![Λ]).obj ωₛ)) ≫
        (rightDerivedUpperShriekAdjunction Λ a).counit.app ωₛ := by
  have := isIso_projectionMap_of_finite Λ a
  exact ihom_ev_app_rightDerivedLowerShriek_eq' (ModuleCat.{u + 1} Λ) a
    (rightDerivedUpperShriekAdjunction Λ a) K ωₛ

/-- The counit of `Ra_! ⊣ Ra^!` at `ω_s`, read through `ω_s ≅ Λ`, is `Ra_!` of
`Ra^! ω_s ≅ ω_X` followed by the counit at `Λ`. -/
private lemma map_comp_counit_app_unit :
    (R(a)_![ModuleCat.{u + 1} Λ]).map (φₐ) ≫
        (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _) =
      (rightDerivedUpperShriekAdjunction Λ a).counit.app ωₛ ≫
        (dualizingComplexIdIso Λ (Spec (.of Ω))).hom := by
  rw [rightDerivedUpperShriekDualizingComplexIso_hom_comp_eqToHom]
  exact (rightDerivedUpperShriekAdjunction Λ a).counit.naturality _

/-- The whiskered composite of the Verdier-duality exchange, the counit and the evaluation, with
the derived tensor product spelled as a bifunctor and the exchange unfolded. -/
private lemma map_derivedTensor_map_eq_map_whiskerLeft :
    (R(a)_![ModuleCat.{u + 1} Λ]).map (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K).map
        ((L((a)^*[ModuleCat.{u + 1} Λ])).map
            (((derivedHomRightDerivedLowerShriekIsoOfFinite Λ a).inv.app (op K)).app ωₛ ≫
              (R((a)_*[ModuleCat.{u + 1} Λ])).map
                (((RHom(X)[ModuleCat.{u + 1} Λ]).obj (op K)).map (φₐ))) ≫
          (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app
            ((verdierDual Λ a).obj (op K))) ≫ verdierDualEvaluation Λ a K) =
    (R(a)_![ModuleCat.{u + 1} Λ]).map
        (K ◁ ((L((a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualExchangeMap a K) ≫
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app
              ((verdierDual Λ a).obj (op K))) ≫
          verdierDualEvaluation Λ a K) := rfl

/-- The mixed-support cup product is the projection formula followed by the counit of
`La^* ⊣ Ra_*`. -/
private lemma mixedSupportCupProduct_eq_projectionIsoApp :
    mixedSupportCupProduct (ModuleCat.{u + 1} Λ) a K Zₐ =
      (projectionIsoApp Λ a K _).hom ≫ (R(a)_![ModuleCat.{u + 1} Λ]).map
        (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K).map
          ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app Zₐ)) :=
  rfl

/-- `projectionIsoApp_comp_evaluation`, with the compactification of `a` given by `a`. -/
private theorem projectionIsoApp_comp_evaluation_aux :
    (projectionIsoApp Λ a K ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
        (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))).hom ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        (K ◁ ((L((a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualExchangeMap a K) ≫
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app
              ((verdierDual Λ a).obj (op K))) ≫
          verdierDualEvaluation Λ a K) ≫
      (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _) =
    verdierDualEvaluation Λ (𝟙 (Spec (.of Ω))) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (dualizingComplexIdIso Λ (Spec (.of Ω))).hom := by
  rw [← map_derivedTensor_map_eq_map_whiskerLeft]
  exact projection_comp_map_comp_eq (R(a)_![ModuleCat.{u + 1} Λ])
    ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj K)
    ((derivedTensor (ModuleCat.{u + 1} Λ) _).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (L((a)^*[ModuleCat.{u + 1} Λ])) (R((a)_*[ModuleCat.{u + 1} Λ]))
    (((derivedHomRightDerivedLowerShriekIsoOfFinite Λ a).inv.app (op K)).app ωₛ)
    (((RHom(X)[ModuleCat.{u + 1} Λ]).obj (op K)).map (φₐ))
    _ (projectionIsoApp Λ a K _).hom _ _ _ _ (φₐ) _ _ _
    (mixedSupportCupProduct (ModuleCat.{u + 1} Λ) a K Zₐ)
    (projectionIsoApp_hom_naturality_right Λ a K _)
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.naturality _)
    map_derivedTensor_map_comp_verdierDualEvaluation map_comp_counit_app_unit
    mixedSupportCupProduct_eq_projectionIsoApp _
    verdierDualEvaluation_rightDerivedLowerShriek_eq_exchange'

end ProperInstance

/-- **The evaluation of a proper direct image through the projection formula**: the evaluation of
`L = Ra_! K` followed by `ω_s ≅ Λ` is the projection formula `Ra_! K ⊗ 𝔻L ≅ Ra_!(K ⊗ La^* 𝔻L)`,
`Ra_!` of `K ⊗ La^* 𝔻L ⟶ K ⊗ La^* Ra_* 𝔻_X K ⟶ K ⊗ 𝔻_X K ⟶ ω_X` and the counit of
`Ra_! ⊣ Ra^!` at `Λ`. -/
theorem projectionIsoApp_comp_evaluation :
    (projectionIsoApp Λ a K ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
        (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))).hom ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        (K ◁ ((L((a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualExchangeMap a K) ≫
            (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) a).counit.app
              ((verdierDual Λ a).obj (op K))) ≫
          verdierDualEvaluation Λ a K) ≫
      (rightDerivedUpperShriekAdjunction Λ a).counit.app (𝟙_ _) =
    verdierDualEvaluation Λ (𝟙 (Spec (.of Ω))) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (dualizingComplexIdIso Λ (Spec (.of Ω))).hom := by
  cast_proofs projectionIsoApp_comp_evaluation_aux (a := a) (K := K)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
