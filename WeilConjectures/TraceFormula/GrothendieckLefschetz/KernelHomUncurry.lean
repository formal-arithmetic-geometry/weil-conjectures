/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelHomTranspose
public import WeilConjectures.CategoryTheory.Monoidal.Closed.CurryInternalHom
import WeilConjectures.Tactic.TransportExact

/-!
# The kernel map of a correspondence, uncurried

Let `c = (C, c₁, c₂, u)` be a cohomological correspondence on `K ∈ D(X_ét, Λ)` over a proper
`a : X ⟶ Spec Ω`, with proper pullback leg and support `c : C ⟶ P = X ×_s X`. The kernel map
`θ'_c : Λ_P ⟶ RHom(Lp₂^* K, Rp₁^! K)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelHom`), uncurried along
`Lp₂^* K ⊗ - ⊣ RHom(Lp₂^* K, -)`, is the *trace* of the coefficient read through the composition
isomorphisms,
```
Lp₂^* K ⊗ Λ_P ≅ Lp₂^* K ⟶ Rc_* Lc^* Lp₂^* K ≅ Rc_! Lc^* Lp₂^* K ⟶ Rc_! Rc^! Rp₁^! K ⟶ Rp₁^! K
```
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.derivedTensor_map_kernelHom_comp_counit`).

## Implementation details

This is `CategoryTheory.Adjunction.map_sectionIntegral_comp_counit`. Its hypotheses are stated
with spellings of the objects (composite functors, the two braided structures of `ModuleCat Λ`)
which differ from the ones of the library lemmas providing them; some of them are transported
with `transport_exact`, so that the kernel does not unfold the derived functors.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

-- As in `WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso`.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

section General

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The mate of the coefficient followed by the identification of the trace-class source is the
transpose of the coefficient read through the composition isomorphisms, followed by
`RHom(Lc^* Lp₂^* K, Rc^! Rp₁^! K) ≅ Rc^! RHom(Lp₂^* K, Rp₁^! K)`. -/
lemma mate_comp_traceClassSourceIso_hom :
    c.mate ≫ c.traceClassSourceIso.hom =
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
          ((L((c.support)^*[ModuleCat.{u + 1} Λ])).obj
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K))).homEquiv _ _
        ((ρ_ _).hom ≫
          ((leftDerivedUpperStarComp _ c.support (pullback.snd a a)).app K).inv ≫
          (eqToIso (by rw [pullback.lift_snd]) :
            (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
              (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K).hom ≫ c.coeff ≫
          ((rightDerivedUpperShriekIsoOfEq (Λ := Λ)
            (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K).hom ≫
          ((rightDerivedUpperShriekCompIso Λ c.support (pullback.fst a a)).app K).hom) ≫
        (rightDerivedUpperShriekDerivedHomIso Λ c.support
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((R(pullback.fst a a)^![Λ]).obj K)).inv := by
  transport_exact MonoidalClosed.curry'_comp_internalHom_mapIso
    (C := DerivedCategory (Sheaf c.C.smallEtaleTopology (ModuleCat.{u + 1} Λ))) c.coeff
    (eqToIso (by rw [pullback.lift_snd]) :
        (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
          (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K)
    ((rightDerivedUpperShriekIsoOfEq (Λ := Λ) (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K)
    ((leftDerivedUpperStarComp _ c.support (pullback.snd a a)).app K)
    ((rightDerivedUpperShriekCompIso Λ c.support (pullback.fst a a)).app K)
    (rightDerivedUpperShriekDerivedHomIso Λ c.support
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((R(pullback.fst a a)^![Λ]).obj K)).symm.hom _ rfl

end General

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

set_option hygiene false in
/-- The object `Lp₂^* K` of `D(P)`. -/
local notation "𝔄" => (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K
set_option hygiene false in
/-- The object `Rp₁^! K` of `D(P)`. -/
local notation "𝔅" => (R(pullback.fst a a)^![Λ]).obj K

/-- **The kernel map, uncurried**: `Lp₂^* K ⊗ Λ_P ⟶ Rp₁^! K` is the trace of the coefficient,
`Lp₂^* K ⟶ Rc_* Lc^* Lp₂^* K ≅ Rc_! Lc^* Lp₂^* K ⟶ Rc_! Rc^! Rp₁^! K ⟶ Rp₁^! K`. -/
lemma derivedTensor_map_kernelHom_comp_counit [IsProper c.c₂] :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj 𝔄).map c.kernelHom ≫
        (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄).counit.app 𝔅 =
      (ρ_ 𝔄).hom ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c.support).unit.app 𝔄 ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c.support).inv.app
          ((L((c.support)^*[ModuleCat.{u + 1} Λ])).obj 𝔄) ≫
        (R(c.support)_![ModuleCat.{u + 1} Λ]).map
          (((leftDerivedUpperStarComp _ c.support (pullback.snd a a)).app K).inv ≫
          (eqToIso (by rw [pullback.lift_snd]) :
            (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
              (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K).hom ≫ c.coeff ≫
          ((rightDerivedUpperShriekIsoOfEq (Λ := Λ)
            (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K).hom ≫
          ((rightDerivedUpperShriekCompIso Λ c.support (pullback.fst a a)).app K).hom) ≫
        (rightDerivedUpperShriekAdjunction Λ c.support).counit.app 𝔅 := by
  have h := Adjunction.map_sectionIntegral_comp_counit
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c.support)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c.support)
    (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(c.C)[ModuleCat.{u + 1} Λ])
    (fun X Y ↦ ((leftDerivedUpperStarTensorComparison _ c.support).app X).app Y)
    (rightDerivedUpperShriekAdjunction Λ c.support)
    (fun g Y ↦ by
      transport_exact NatTrans.congr_app
        ((leftDerivedUpperStarTensorComparison _ c.support).naturality g) Y)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) c.support)
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄)
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((L((c.support)^*[ModuleCat.{u + 1} Λ])).obj 𝔄))
    (rightDerivedUpperShriekDerivedHomIso Λ c.support 𝔄 𝔅)
    (((leftDerivedUpperStarComp _ c.support (pullback.snd a a)).app K).inv ≫
          (eqToIso (by rw [pullback.lift_snd]) :
            (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
              (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K).hom ≫ c.coeff ≫
          ((rightDerivedUpperShriekIsoOfEq (Λ := Λ)
            (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K).hom ≫
          ((rightDerivedUpperShriekCompIso Λ c.support (pullback.fst a a)).app K).hom)
    ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a a)).hom.app 𝔄)
    ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) c.C).inv.app
      ((L((c.support)^*[ModuleCat.{u + 1} Λ])).obj 𝔄))
    (fun Z ↦ ((projectionMap (ModuleCat.{u + 1} Λ) c.support).app Z).app 𝔄)
    (fun g ↦ by
      transport_exact NatTrans.congr_app
        ((projectionMap (ModuleCat.{u + 1} Λ) c.support).naturality g) 𝔄)
    (by transport_exact projectionMap_comp_lowerShriekIso_hom_app (Λ := Λ) c.support (𝟙_ _) 𝔄)
    (derivedTensor_map_map_derivedHomIso_inv_comp_counit (Λ := Λ) c.support 𝔄 𝔅)
    (ρ_ 𝔄).hom (ρ_ _).hom
    (leftDerivedUpperStar_map_derivedTensorBraiding_comp_unit (Λ := Λ) c.support 𝔄)
  rw [kernelHom, mate_comp_traceClassSourceIso_hom]
  transport_exact h

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
