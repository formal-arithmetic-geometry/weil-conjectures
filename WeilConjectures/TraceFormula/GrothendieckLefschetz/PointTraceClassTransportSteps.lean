/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassZigzag
public import WeilConjectures.CategoryTheory.IsoAppWrapper
import WeilConjectures.Tactic.ExactByKernel

/-!
# Steps of the transport of the coefficient on the point

Let `s = Spec Ω`, `Λ` a finite ring of exponent invertible in `Ω`, `K ∈ Dctf(s, Λ)` and
`ψ : L(𝟙)^* K ⟶ K`. This file states and proves the identities which enter the transport of the
coefficient of the graph correspondence `(𝟙, 𝟙)` on `s` along `Lδ^*`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraph_transport`):

- the coefficient read through `Lδ^* Lp₂^* ≅ L(𝟙)^*` and `R(𝟙)^! ≅ Rδ^! Rp₁^!`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pointGraphDiagonalCoeff`) gives back `ψ`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.inv_comp_pointGraphDiagonalCoeff_comp`);
- `Rδ^! ≅ Lδ^*` followed by `Lδ^* Rp₁^! ≅ 𝟭` is `Rδ^! Rp₁^! ≅ R(𝟙)^! ≅ 𝟭`;
- `Rδ^! ≅ Lδ^*` is natural with respect to the inverse of the Künneth–Verdier isomorphism.

## Implementation details

The statements are written in the form in which they enter
`CategoryTheory.Functor.LaxMonoidal.tensorHom_comp_μ_comp_map_eq_of_mate`, and the proofs go
through `CategoryTheory.Iso.homApp` and `CategoryTheory.Iso.invApp`, and rewrite with `rw`
rather than `simp` with definitional lemmas, so that the kernel only compares terms which agree
up to the spelling of objects.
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


set_option hygiene false in
/-- The object `Lp₂^* K` of `D(s ×_s s)`. -/
local notation "𝔄" => (L((pullback.snd (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj K

set_option hygiene false in
/-- The object `Rp₁^! K` of `D(s ×_s s)`. -/
local notation "𝔅" => (R(pullback.fst (𝟙 (Spec (CommRingCat.of Ω)))
  (𝟙 (Spec (CommRingCat.of Ω))))^![Λ]).obj K

/-- The exceptional inverse images along equal morphisms, composed along `f = f'` and `f' = f`,
are the identity. -/
@[reassoc]
lemma rightDerivedUpperShriekIsoOfEq_hom_app_comp_hom_app {Λ : Type (u + 1)} [CommRing Λ]
    [Finite Λ] {X Y : Scheme.{u}} {f f' : X ⟶ Y} [HasCompactification f]
    [HasCompactification f'] (h : f = f') (h' : f' = f)
    (M : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekIsoOfEq (Λ := Λ) h).hom.app M ≫
      (rightDerivedUpperShriekIsoOfEq (Λ := Λ) h').hom.app M = 𝟙 _ := by
  subst h
  cases h'
  exact Category.comp_id _

namespace CohomologicalCorrespondence

section Point

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {K : _root_.DerivedCategory (Sheaf (𝔰).smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The coefficient of the graph correspondence `(𝟙, 𝟙)` on the point with coefficient `ψ`, read
through `Lδ^* Lp₂^* ≅ L(δ ≫ p₂)^* = L(𝟙)^*` and `R(𝟙)^! = R(δ ≫ p₁)^! ≅ Rδ^! Rp₁^!`. -/
noncomputable def pointGraphDiagonalCoeff (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (𝔏δ).obj 𝔄 ⟶ (R(δ𝔰)^![Λ]).obj 𝔅 :=
  (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) δ𝔰 p₂𝔰 (𝟙 𝔰)
      (pullback.diagonal_snd _).symm).inv.app K ≫ (pointGraph ψ).coeff ≫
    (rightDerivedUpperShriekIsoOfEq (Λ := Λ) (pullback.diagonal_fst (𝟙 𝔰)).symm).hom.app K ≫
    (rightDerivedUpperShriekCompIso Λ δ𝔰 p₁𝔰).hom.app K

/-- The coefficient of the graph correspondence `(𝟙, 𝟙)` on the point, read through
`Lδ^* Lp₂^* ≅ 𝟭` and `Rδ^! Rp₁^! ≅ R(𝟙)^! ≅ 𝟭`, is `ψ` read through `L(𝟙)^* ≅ 𝟭`. -/
lemma inv_comp_pointGraphDiagonalCoeff_comp
    (ψ : L((𝟙 𝔰)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (pointDiagonalUpperStarProjIso p₂𝔰 (pullback.diagonal_snd _) K).inv ≫
      pointGraphDiagonalCoeff ψ ≫
      (((rightDerivedUpperShriekCompIso Λ δ𝔰 (pullback.fst (𝟙 𝔰) (𝟙 𝔰))).app K).inv ≫
      ((rightDerivedUpperShriekIsoOfEq (Λ := Λ) (pullback.diagonal_fst (𝟙 𝔰))).app K).hom ≫
      (rightDerivedUpperShriekIdIso Λ 𝔰).hom.app K) =
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) 𝔰).inv.app K ≫ ψ := by
  rw [pointDiagonalUpperStarProjIso, leftDerivedUpperStarCompSectionIso, pointGraphDiagonalCoeff,
    Iso.app_inv, Iso.trans_inv, NatTrans.comp_app, Iso.symm_inv, Iso.app_inv, Iso.app_hom]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
    rightDerivedUpperShriekIsoOfEq_hom_app_comp_hom_app_assoc, coeff_graphOfLeftDerived_comp]

/-- `Rδ^! ≅ Lδ^*` followed by `Lδ^* Rp₁^! ≅ 𝟭` is `Rδ^! Rp₁^! ≅ R(δ ≫ p₁)^! = R(𝟙)^! ≅ 𝟭`. -/
lemma pointDiagonalUpperShriekIso_hom_app_comp_pointDiagonalUpperShriekFstIso_hom :
    (pointDiagonalUpperShriekIso Λ Ω).hom.app 𝔅 ≫ (pointDiagonalUpperShriekFstIso K).hom =
      ((rightDerivedUpperShriekCompIso Λ δ𝔰 (pullback.fst (𝟙 𝔰) (𝟙 𝔰))).app K).inv ≫
        ((rightDerivedUpperShriekIsoOfEq (Λ := Λ) (pullback.diagonal_fst (𝟙 𝔰))).app K).hom ≫
        (rightDerivedUpperShriekIdIso Λ 𝔰).hom.app K := by
  rw [pointDiagonalUpperShriekFstIso]
  repeat rw [Iso.trans_hom]
  repeat rw [Iso.symm_hom]
  repeat rw [Iso.app_inv]
  repeat rw [Iso.app_hom]
  repeat rw [Iso.inv_app_eq_invApp]
  repeat rw [Iso.hom_app_eq_homApp]
  rw [Iso.homApp_invApp_assoc]

variable [HasInvertibleExponent Λ 𝔰]

/-- `Rδ^! ≅ Lδ^*` is natural with respect to the inverse of the Künneth–Verdier isomorphism
`K ⊠ 𝔻K ≅ RHom(Lp₂^* K, Rp₁^! K)`. -/
lemma map_kunnethVerdierIso_inv_comp_pointDiagonalUpperShriekIso
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) 𝔰 K) :
    (R(δ𝔰)^![Λ]).map (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).inv ≫
      ((pointDiagonalUpperShriekIso Λ Ω).hom.app (𝔈 K) :
        _ ⟶ (𝔏δ).obj ((L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
          (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K))) =
    (pointDiagonalUpperShriekIso Λ Ω).hom.app
        ((RHom(pullback (𝟙 𝔰) (𝟙 𝔰))[ModuleCat.{u + 1} Λ].obj (op 𝔄)).obj 𝔅) ≫
      (𝔏δ).map ((kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).inv :
        _ ⟶ (L((p₁𝔰)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
          (L((p₂𝔰)^*[ModuleCat.{u + 1} Λ])).obj (𝔇 K)) := by
  rw [Iso.hom_app_eq_homApp, Iso.hom_app_eq_homApp]
  exact_by_kernel Iso.homApp_naturality (pointDiagonalUpperShriekIso Λ Ω)
    (kunnethVerdierIso Λ (𝟙 𝔰) (𝟙 𝔰) hK hK).inv

end Point

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
