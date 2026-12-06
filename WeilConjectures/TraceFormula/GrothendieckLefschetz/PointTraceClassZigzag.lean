/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Rigid.TraceTwistedZigzag
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIso
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.IdComonoidal
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTerm

/-!
# The trace class on the point as a twisted zigzag

Let `s = Spec Ω`, `Λ` a finite ring of exponent invertible in `Ω` and `K ∈ Dctf(s, Λ)`. For the
graph correspondence `(𝟙, 𝟙)` on `s` with coefficient `ψ : L(𝟙)^* K ⟶ K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph`), this file reduces the
integrand of the trace class to a trace in `D(s_ét, Λ)`:

- the trace class is the Borel–Moore section induced by the mate of the coefficient, the
  external duality isomorphism and the evaluation kernel
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_traceClassOf`);
- on the point, the integrand of such a section is read through `Rδ^! ≅ Lδ^*` and the counit of
  `Lδ^* ⊣ Rδ_*` along the diagonal `δ : s ⟶ s ×_s s`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClassOf_pointGraph`);
- the evaluation of a coevaluation satisfying the zigzag identity twisted by `v` is the trace
  of `v` (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.comp_evaluation_eq_trace_of_zigzag`);
- the identifications along `δ` needed to transport the zigzag identity along the monoidal functor
  `Lδ^*` (`AlgebraicGeometry.Etale.diagonalUpperStarExternalProductIso_hom_point`,
  `AlgebraicGeometry.Etale.pointDiagonal_μ_braiding`,
  `AlgebraicGeometry.Etale.pointDiagonal_μ_evaluation`,
  `AlgebraicGeometry.Etale.pointDiagonal_μ_rightDerivedUpperShriekPullbackFstIso_inv`); the
  zigzag identity itself is in
  `WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassCoefficient`.

## Implementation details

The derived pullback `Lδ^*` is written with source `D((s ×_s s)_ét)`, the type of the inverse
images `Lp_i^*` along the projections, rather than `D((pullback.diagonalObj (𝟙 s))_ét)`, the one
inferred from `pullback.diagonal`. The kernel unfolds the abbreviation `pullback.diagonalObj` only
after the large definitions around it, so that comparing terms which differ in this way only is
very slow.

Two steps are not yet proved:

- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClassOf_pointGraph`. The
  fixed scheme of `(𝟙, 𝟙)` maps isomorphically to `s` by `ι` and by the projection. Unfold
  `CategoryTheory.Adjunction.sectionIntegral`: the identifications `Ra_! ≅ Ra_*` and
  `Ra^! ≅ La^*` along an isomorphism `a` are both comparisons of adjoints of the same functor
  (`CategoryTheory.Adjunction.rightAdjointUniq`), so that the `Ra_! ⊣ Ra^!` adjoint of a section
  is its `La^* ⊣ Ra_*` adjoint; dual base change in the fixed square, all of whose maps are
  isomorphisms, is the composition isomorphism of the inverse images `L(-)^*`, and the
  composition isomorphism of the dualizing complexes is the one of `R(-)^!`.
- `AlgebraicGeometry.Etale.pointDiagonal_μ_rightDerivedUpperShriekPullbackFstIso_inv`. The
  exceptional Künneth isomorphism is built from the inverses of the tensor map of `Rp₁^!` (the
  mate of the projection formula) and of the base change map. For the isomorphism `p₁`, through
  `Rp₁^! ≅ Lp₁^*`, the former is the monoidal structure of `Lp₁^*` and the latter the
  composition isomorphism of the inverse images; `Lδ^*` of the result is computed by
  `AlgebraicGeometry.Etale.leftDerivedUpperStarCompSectionIso_μ_map`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

-- Some imported files declare private instances (for instance on the additivity of `g_*`) which
-- shadow the standard ones; the statements of this file use the standard instances, as do the
-- definitions of the trace class.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

set_option hygiene false in
/-- The point `s = Spec Ω`. -/
local notation "𝔰" => Spec (CommRingCat.of Ω)

set_option hygiene false in
/-- The diagonal `δ : s ⟶ s ×_s s` of the point. -/
local notation "δ𝔰" => pullback.diagonal (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The derived pullback `Lδ^*` along the diagonal of the point, with source `D(s ×_s s)`. -/
local notation "𝔏δ" => L(upperStar (Y := pullback (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω)))) (ModuleCat.{u + 1} Λ)
    (pullback.diagonal (𝟙 (Spec (CommRingCat.of Ω)))))

section Point

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] (Ω : Type u) [Field Ω]

/-- The identification `Rδ^! ≅ Lδ^*` along the diagonal `δ : s ⟶ s ×_s s` of the point
`s = Spec Ω`, an isomorphism of schemes. -/
noncomputable def pointDiagonalUpperShriekIso :
    R(δ𝔰)^![Λ] ≅ L((δ𝔰)^*[ModuleCat.{u + 1} Λ]) :=
  rightDerivedUpperShriekIsoOfIso Λ (asIso δ𝔰)

variable {Λ Ω}

/-- The identification `Lδ^* Lp^* M ≅ M` along `δ ≫ p = 𝟙` for a projection `p` of
`s ×_s s`. -/
noncomputable def pointDiagonalUpperStarProjIso (p : pullback (𝟙 𝔰) (𝟙 𝔰) ⟶ 𝔰)
    (hp : δ𝔰 ≫ p = 𝟙 _)
    (M : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔏δ).obj ((L((p)^*[ModuleCat.{u + 1} Λ])).obj M) ≅ M :=
  (leftDerivedUpperStarCompSectionIso _ (X := pullback (𝟙 𝔰) (𝟙 𝔰)) δ𝔰 p hp).app M

omit [Finite Λ] in
/-- The identification `Lδ^* Rp₁^! K ≅ K` on the point: `Rδ^! ≅ Lδ^*`, the composition
isomorphism `Rδ^! Rp₁^! ≅ R(δ ≫ p₁)^! = R(𝟙)^!` and `R(𝟙)^! ≅ 𝟭`. -/
noncomputable def pointDiagonalUpperShriekFstIso
    (K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔏δ).obj ((R(pullback.fst (𝟙 𝔰) (𝟙 𝔰))^![Λ]).obj K) ≅ K :=
  ((pointDiagonalUpperShriekIso Λ Ω).app _).symm ≪≫
    ((rightDerivedUpperShriekCompIso Λ δ𝔰 (pullback.fst (𝟙 𝔰) (𝟙 𝔰))).app K).symm ≪≫
    ((rightDerivedUpperShriekIsoOfEq (Λ := Λ) (pullback.diagonal_fst (𝟙 𝔰))).app K) ≪≫
    (rightDerivedUpperShriekIdIso Λ 𝔰).app K

end Point

set_option hygiene false in
/-- The first projection `p₁ : s ×_s s ⟶ s`. -/
local notation "p₁𝔰" => pullback.fst (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The second projection `p₂ : s ×_s s ⟶ s`. -/
local notation "p₂𝔰" => pullback.snd (𝟙 (Spec (CommRingCat.of Ω))) (𝟙 (Spec (CommRingCat.of Ω)))

set_option hygiene false in
/-- The Verdier dual `𝔻K` of `K` on the point. -/
local notation "𝔇" K => (verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K)

set_option hygiene false in
/-- The external product `K ⊠ 𝔻K` on `s ×_s s`. -/
local notation "𝔈" K => externalProduct (ModuleCat.{u + 1} Λ) (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))) K ((verdierDual Λ (𝟙 (Spec (CommRingCat.of Ω)))).obj (op K))

section Transport

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  (K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The restriction of the external product to the diagonal of the point, as the comparison of
`Lδ^*` with the derived tensor product followed by `Lδ^* Lp_i^* ≅ 𝟭`. -/
lemma diagonalUpperStarExternalProductIso_point :
    diagonalUpperStarExternalProductIso (𝟙 𝔰) K (𝔇 K) =
      leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (Y := pullback (𝟙 𝔰) (𝟙 𝔰)) δ𝔰
          ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)) ≪≫
        whiskerRightIso (pointDiagonalUpperStarProjIso p₁𝔰 (pullback.diagonal_fst _) K) _ ≪≫
        whiskerLeftIso K (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) (𝔇 K)) :=
  rfl

/-- The comonoidal structure of `Lδ^*` at `(Lp₁^* K, Lp₂^* 𝔻K)` is the tensor comparison. -/
lemma pointDiagonal_δ_eq :
    δ (𝔏δ) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)) =
      ((leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (Y := pullback (𝟙 𝔰) (𝟙 𝔰)) δ𝔰
        ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))).hom :
          (𝔏δ).obj (((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ⊗
            ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))) ⟶
          (𝔏δ).obj ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ⊗
            (𝔏δ).obj ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))) :=
  rfl

/-- The restriction of the external product to the diagonal is the comonoidal structure of
`Lδ^*` followed by `Lδ^* Lp_i^* ≅ 𝟭`. -/
lemma diagonalUpperStarExternalProductIso_hom_point :
    (diagonalUpperStarExternalProductIso (𝟙 𝔰) K (𝔇 K)).hom =
      δ (𝔏δ) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)) ≫
        ((pointDiagonalUpperStarProjIso p₁𝔰 (pullback.diagonal_fst _) K).hom ⊗ₘ
          (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) (𝔇 K)).hom) := by
  rewrite [diagonalUpperStarExternalProductIso_point, Iso.trans_hom, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, MonoidalCategory.tensorHom_def]
  exact (congrArg (· ≫ _) (pointDiagonal_δ_eq K)).symm

omit [Finite Λ] in
/-- `Lδ^*` is braided. -/
lemma pointDiagonal_μ_braiding :
    μ (𝔏δ) ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (𝔏δ).map
        (β_ ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)).hom =
      (β_ ((𝔏δ).obj ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K))
          ((𝔏δ).obj ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K))).hom ≫
        μ (𝔏δ) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K) := by
  exact leftDerivedUpperStar_μ_map_braiding_hom _ _ _ _

/-- The transport along `Lδ^*` of the external evaluation `Lp₂^* K ⊗ Lp₂^* 𝔻K ⟶ Lp₂^* ω` is the
evaluation, through `Lδ^* Lp₂^* ≅ 𝟭`. -/
lemma pointDiagonal_μ_evaluation :
    μ (𝔏δ) ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)) ≫
      (𝔏δ).map (μ (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])) K (𝔇 K)) ≫
      (𝔏δ).map
        ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ (𝟙 𝔰) K)) ≫
      (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _)
        (dualizingComplex Λ (𝟙 𝔰))).hom =
      ((pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) K).hom ⊗ₘ
        (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) (𝔇 K)).hom) ≫
        verdierDualEvaluation Λ (𝟙 𝔰) K := by
  exact leftDerivedUpperStarCompSectionIso_μ_map _ (X := pullback (𝟙 𝔰) (𝟙 𝔰)) δ𝔰 p₂𝔰
    (pullback.diagonal_snd _) (verdierDualEvaluation Λ (𝟙 𝔰) K)

variable [HasInvertibleExponent Λ 𝔰]

/-- **The exceptional Künneth isomorphism on the point**: the inverse of the exceptional Künneth
isomorphism `Rp₁^! K ≅ K ⊠ ω_s` (`AlgebraicGeometry.Etale.rightDerivedUpperShriekPullbackFstIso`),
transported along `Lδ^*` and read through `Lδ^* Rp₁^! ≅ 𝟭` and `Lδ^* Lp_i^* ≅ 𝟭`, is
`K ⊗ ω_s ≅ K ⊗ Λ_s ≅ K`. -/
lemma pointDiagonal_μ_rightDerivedUpperShriekPullbackFstIso_inv :
    μ (𝔏δ) ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K)
        ((L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) ≫
      (𝔏δ).map
        (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 𝔰) (𝟙 𝔰) K).inv ≫
      (pointDiagonalUpperShriekFstIso K).hom =
      ((pointDiagonalUpperStarProjIso p₁𝔰 (pullback.diagonal_fst _) K).hom ⊗ₘ
        (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _)
          (dualizingComplex Λ (𝟙 𝔰))).hom) ≫
        K ◁ (dualizingComplexIdIso Λ 𝔰).hom ≫ (ρ_ K).hom := by
  sorry

end Transport


namespace CohomologicalCorrespondence

section General

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The Borel–Moore section of the fixed scheme of `c` induced by a morphism
`z : Λ_C ⟶ Rc^! RΔ_* ω_X`: the `Lι^* ⊣ Rι_*` adjoint of `z` followed by dual base change in the
fixed square and the composition isomorphism of the dualizing complexes. For `z` the mate of the
coefficient followed by the external duality isomorphism and the evaluation kernel, it is the
trace class (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_eq_traceClassOf`). -/
noncomputable def traceClassOf
    (z : 𝟙_ _ ⟶ (R(c.support)^![Λ]).obj
      ((R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a))) :
    BorelMooreSection Λ c.fixedSchemeHom :=
  (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (fixedSchemeι a c.c₁ c.c₂ c.w)).inv ≫
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (fixedSchemeι a c.c₁ c.c₂ c.w)).homEquiv _ _).symm
      (z ≫ ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ
        (isPullback_fixedScheme a c.c₁ c.c₂ c.w)).app (dualizingComplex Λ a)).hom ≫
      (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).map
        (rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a
          (rightDerivedLowerShriekCompIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a)).hom)

/-- The trace class is the Borel–Moore section induced by the mate of the coefficient, the
external duality isomorphism and the evaluation kernel. -/
lemma traceClass_eq_traceClassOf [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.traceClass hK = c.traceClassOf (c.mate ≫ (c.verdierDualityIso hK).hom ≫
      (R(c.support)^![Λ]).map (evaluationKernel a K)) := by
  rw [traceClass, traceClassOf, traceMap]
  simp only [Category.assoc]

end General

section Point

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The graph correspondence `(𝟙, 𝟙)` on the point with coefficient `ψ : L(𝟙)^* K ⟶ K`. -/
noncomputable abbrev pointGraph (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    CohomologicalCorrespondence Λ (𝟙 𝔰) K :=
  graphOfLeftDerived (a := 𝟙 𝔰) (𝟙 _) (Category.comp_id _) ψ

/-- **The integrand on the point**: the integrand of the Borel–Moore section of the fixed scheme
of the graph correspondence `(𝟙, 𝟙)` on the point induced by `z : Λ_s ⟶ Rδ^! RΔ_* ω_s` is `z`
followed by `Rδ^! ≅ Lδ^*`, the counit of `LΔ^* ⊣ RΔ_*` and `ω_s ≅ Λ_s`. -/
theorem integrand_traceClassOf_pointGraph (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    [IsProper (pointGraph ψ).fixedSchemeHom]
    (z : 𝟙_ _ ⟶ (R((pointGraph ψ).support)^![Λ]).obj
      ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰)))) :
    ((pointGraph ψ).traceClassOf z).integrand =
      z ≫ (pointDiagonalUpperShriekIso Λ Ω).hom.app
          ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) δ𝔰).counit.app
          (dualizingComplex Λ (𝟙 𝔰)) ≫
        (dualizingComplexIdIso Λ 𝔰).hom := by
  sorry

/-- The evaluation kernel `K ⊠ 𝔻K ⟶ RΔ_* ω` read through `LΔ^* ⊣ RΔ_*` is the evaluation. -/
@[reassoc]
lemma map_evaluationKernel_comp_counit :
    (L((δ𝔰)^*[ModuleCat.{u + 1} Λ])).map (evaluationKernel (𝟙 𝔰) K) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) δ𝔰).counit.app
        (dualizingComplex Λ (𝟙 𝔰)) =
      (diagonalUpperStarExternalProductIso (𝟙 𝔰) K
        ((verdierDual Λ (𝟙 𝔰)).obj (op K))).hom ≫ verdierDualEvaluation Λ (𝟙 𝔰) K := by
  rw [evaluationKernel]
  exact (Adjunction.homEquiv_counit _ _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

/-- The evaluation kernel followed by `Rδ^! ≅ Lδ^*`, the counit of `LΔ^* ⊣ RΔ_*` and
`ω_s ≅ Λ_s` is the evaluation read through `Rδ^! ≅ Lδ^*` and `Lδ^* (K ⊠ 𝔻K) ≅ K ⊗ 𝔻K`. -/
lemma map_evaluationKernel_comp_pointGraph
    (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (R((pointGraph ψ).support)^![Λ]).map (evaluationKernel (𝟙 𝔰) K) ≫
      (pointDiagonalUpperShriekIso Λ Ω).hom.app
          ((R((δ𝔰)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ (𝟙 𝔰))) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) δ𝔰).counit.app
          (dualizingComplex Λ (𝟙 𝔰)) ≫
        (dualizingComplexIdIso Λ 𝔰).hom =
      (pointDiagonalUpperShriekIso Λ Ω).hom.app
          (externalProduct (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) K ((verdierDual Λ (𝟙 𝔰)).obj (op K))) ≫
        (diagonalUpperStarExternalProductIso (𝟙 𝔰) K ((verdierDual Λ (𝟙 𝔰)).obj (op K))).hom ≫
        verdierDualEvaluation Λ (𝟙 𝔰) K ≫ (dualizingComplexIdIso Λ 𝔰).hom := by
  rw [NatTrans.naturality_assoc, map_evaluationKernel_comp_counit_assoc]

omit [Finite Λ] in
/-- The braiding of `D(s_ét, Λ)` is symmetric. -/
lemma pointBraiding_hom_braiding_hom
    (X Y : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ :=
  (_root_.DerivedCategory.symmetricCategory _).symmetry X Y

/-- **The trace through a twisted zigzag on the point**: if `y : Λ_s ⟶ Rδ^! (K ⊠ 𝔻K)` read
through `Rδ^! ≅ Lδ^*` and `Lδ^* (K ⊠ 𝔻K) ≅ K ⊗ 𝔻K` satisfies the zigzag identity twisted by `v`
with the evaluation followed by `ω_s ≅ Λ_s`, then its evaluation is the trace of `v`. -/
lemma comp_evaluation_eq_trace_of_zigzag [HasRightDual K]
    (y : 𝟙_ _ ⟶ (R(δ𝔰)^![Λ]).obj
      (externalProduct (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) K ((verdierDual Λ (𝟙 𝔰)).obj (op K))))
    (v : K ⟶ K)
    (hy : (ρ_ K).inv ≫ K ◁ (y ≫ (pointDiagonalUpperShriekIso Λ Ω).hom.app
          (externalProduct (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) K
            ((verdierDual Λ (𝟙 𝔰)).obj (op K))) ≫
          (diagonalUpperStarExternalProductIso (𝟙 𝔰) K ((verdierDual Λ (𝟙 𝔰)).obj (op K))).hom) ≫
        (α_ K K _).inv ≫ (β_ K K).hom ▷ _ ≫ (α_ K K _).hom ≫
        K ◁ (verdierDualEvaluation Λ (𝟙 𝔰) K ≫ (dualizingComplexIdIso Λ 𝔰).hom) ≫
        (ρ_ K).hom = v) :
    y ≫ (pointDiagonalUpperShriekIso Λ Ω).hom.app
          (externalProduct (ModuleCat.{u + 1} Λ) (𝟙 𝔰) (𝟙 𝔰) K ((verdierDual Λ (𝟙 𝔰)).obj (op K))) ≫
        (diagonalUpperStarExternalProductIso (𝟙 𝔰) K ((verdierDual Λ (𝟙 𝔰)).obj (op K))).hom ≫
        verdierDualEvaluation Λ (𝟙 𝔰) K ≫ (dualizingComplexIdIso Λ 𝔰).hom = trace v := by
  rw [← trace_eq_of_twistedZigzag pointBraiding_hom_braiding_hom _ _ v hy, Category.assoc,
    Category.assoc]

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
