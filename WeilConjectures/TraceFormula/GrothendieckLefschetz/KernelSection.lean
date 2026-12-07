/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTerm

/-!
# The trace class pushed forward to the support and to `X ×_s X`

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` a proper `Ω`-scheme with
structure morphism `a`, `P = X ×_s X` with structure morphism `a_P`, and `c = (C, c₁, c₂, u)` a
cohomological correspondence on `K ∈ Dctf(X, Λ)` with proper pullback leg `c₂`, so that its
support `c : C ⟶ P` is proper. This file defines

* the *support section* `σ_c(u) : Λ_C ⟶ ω_C`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.supportSection`), the composite
  ```
  Λ_C --ũ--> RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K) --Rc^! e_K--> Rc^! RΔ_* ω_X
    --Rc^! τ_Δ--> Rc^! ω_P ≅ ω_C
  ```
  of the mate of `u`, the external duality isomorphism, the evaluation kernel and the trace
  `τ_Δ : RΔ_* ω_X ⟶ ω_P` of the diagonal;
* the *kernel section* `c_* σ_c(u) : Λ_P ⟶ ω_P`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelSection`), its pushforward along
  the support.

The pushforward of the trace class along `ι : Fix(c) ⟶ C` is the support section
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pushforward_traceClass`), hence the
integrand of the trace class is the integrand of the kernel section
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClass_eq_kernelSection`).

## Implementation details

Borel–Moore sections are pushed forward along a proper `j : B ⟶ F` by
`AlgebraicGeometry.Etale.BorelMooreSection.pushforward`, the generic
`CategoryTheory.Adjunction.sectionPushforward`, whose integrand is the integrand of the section
(`AlgebraicGeometry.Etale.BorelMooreSection.integrand_sectionPushforward`). Since the type of
Borel–Moore sections depends on the structure morphism, sections are transported along equal
structure morphisms by composing with `eqToHom (dualizingComplex_congr _)`.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

variable (Λ) in
/-- The dualizing complexes along equal structure morphisms are equal. -/
lemma dualizingComplex_congr {X S : Scheme.{u}} {f f' : X ⟶ S} [HasCompactification f]
    [HasCompactification f'] (e : f = f') : dualizingComplex Λ f = dualizingComplex Λ f' := by
  subst e
  rfl

namespace BorelMooreSection

variable {F B S : Scheme.{u}}

/-- The integrand of a Borel–Moore section transported along equal structure morphisms is the
integrand of the section. -/
lemma integrand_comp_eqToHom {aF aF' : F ⟶ S} [IsProper aF] [IsProper aF'] (e : aF = aF')
    (α : BorelMooreSection Λ aF) :
    integrand (aF := aF') (α ≫ eqToHom (dualizingComplex_congr Λ e)) = α.integrand := by
  subst e
  simp

/-- The *pushforward* `j_* β` of a Borel–Moore section `β` of `B` along a proper morphism
`j : B ⟶ F`:
```
Λ_F ⟶ Rj_* Lj^* Λ_F ≅ Rj_* Λ_B --β--> Rj_* ω_B ≅ Rj_! ω_B ≅ Rj_! Rj^! ω_F ⟶ ω_F.
```
-/
noncomputable def pushforward {aF : F ⟶ S} [HasCompactification aF] (j : B ⟶ F) [IsProper j]
    [HasCompactification (j ≫ aF)] [QuasiCompact (j ≫ aF)] (β : BorelMooreSection Λ (j ≫ aF)) :
    BorelMooreSection Λ aF :=
  Adjunction.sectionPushforward (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j)
    (rightDerivedUpperShriekAdjunction Λ j)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j)
    (rightDerivedUpperShriekDualizingComplexIso Λ j aF (rightDerivedLowerShriekCompIso Λ j aF)) β

/-- **Invariance of the integrand under proper pushforward**, for
`AlgebraicGeometry.Etale.BorelMooreSection.pushforward`. -/
lemma integrand_pushforward {aF : F ⟶ S} [IsProper aF] (j : B ⟶ F) [IsProper j]
    (β : BorelMooreSection Λ (j ≫ aF)) : (pushforward j β).integrand = β.integrand :=
  integrand_sectionPushforward j β

end BorelMooreSection

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

variable (a) in
/-- The structure morphism `a_P : X ×_s X ⟶ s`. -/
noncomputable abbrev productHom : pullback a a ⟶ Spec (.of Ω) :=
  pullback.fst a a ≫ a

omit [IsProper a] in
lemma diagonal_comp_productHom : pullback.diagonal a ≫ productHom a = a := by
  rw [productHom, pullback.diagonal_fst_assoc]

variable (a) in
/-- The *trace of the diagonal* `τ_Δ : RΔ_* ω_X ⟶ ω_P`, the counit of `RΔ_! ⊣ RΔ^!` read through
`RΔ_! ≅ RΔ_*` and `RΔ^! ω_P ≅ ω_X`. -/
noncomputable def diagonalTrace :
    (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) ⟶
      dualizingComplex Λ (productHom a) :=
  (R((pullback.diagonal a)_*[ModuleCat.{u + 1} Λ])).map
      (eqToHom (dualizingComplex_congr Λ (diagonal_comp_productHom (a := a)).symm)) ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
      (pullback.diagonal a)).inv.app _ ≫
    (R(pullback.diagonal a)_![ModuleCat.{u + 1} Λ]).map
      (rightDerivedUpperShriekDualizingComplexIso Λ (pullback.diagonal a) (productHom a)
        (rightDerivedLowerShriekCompIso Λ (pullback.diagonal a) (productHom a))).inv ≫
    (rightDerivedUpperShriekAdjunction Λ (pullback.diagonal a)).counit.app _

instance [IsProper c.c₂] : IsProper (c.c₁ ≫ a) := by
  rw [c.w]
  infer_instance

instance [IsProper c.c₂] : IsProper (c.support ≫ productHom a) := by
  rw [pullback.lift_fst_assoc]
  infer_instance

instance [IsProper c.c₂] : IsProper c.support :=
  IsProper.of_comp c.support (productHom a)

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The *support section* `σ_c(u) : Λ_C ⟶ ω_C` of a cohomological correspondence on
`K ∈ Dctf(X, Λ)`:
```
Λ_C --ũ--> RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K) --Rc^! e_K--> Rc^! RΔ_* ω_X
  --Rc^! τ_Δ--> Rc^! ω_P ≅ ω_C.
```
-/
noncomputable def supportSection [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    BorelMooreSection Λ (c.support ≫ productHom a) :=
  c.mate ≫ (c.verdierDualityIso hK).hom ≫
    (R(c.support)^![Λ]).map (evaluationKernel a K ≫ diagonalTrace a) ≫
    (rightDerivedUpperShriekDualizingComplexIso Λ c.support (productHom a)
      (rightDerivedLowerShriekCompIso Λ c.support (productHom a))).hom

/-- The *kernel section* `c_* σ_c(u) : Λ_P ⟶ ω_P` of a cohomological correspondence on
`K ∈ Dctf(X, Λ)`, the pushforward of the support section along the support `c : C ⟶ X ×_s X`. -/
noncomputable def kernelSection [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    BorelMooreSection Λ (productHom a) :=
  BorelMooreSection.pushforward c.support (c.supportSection hK)

omit [IsProper a] [HasInvertibleExponent Λ (Spec (.of Ω))] in
lemma fixedSchemeHom_eq_ι_comp_support :
    c.fixedSchemeHom = fixedSchemeι a c.c₁ c.c₂ c.w ≫ c.support ≫ productHom a := by
  rw [fixedSchemeHom_eq, pullback.lift_fst_assoc]

/-- **The pushforward of the trace class to the support**: the pushforward along
`ι : Fix(c) ⟶ C` of the trace class `Tr_c(u)` is the support section `σ_c(u)`. -/
theorem pushforward_traceClass [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    BorelMooreSection.pushforward (fixedSchemeι a c.c₁ c.c₂ c.w)
        (c.traceClass hK ≫ eqToHom (dualizingComplex_congr Λ c.fixedSchemeHom_eq_ι_comp_support)) =
      c.supportSection hK := by
  sorry

/-- The integrand of the trace class `Tr_c(u)` is the integrand of the kernel section
`c_* σ_c(u)`. -/
theorem integrand_traceClass_eq_kernelSection [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    (c.traceClass hK).integrand = (c.kernelSection hK).integrand := by
  rw [kernelSection, BorelMooreSection.integrand_pushforward, ← c.pushforward_traceClass hK,
    BorelMooreSection.integrand_pushforward,
    BorelMooreSection.integrand_comp_eqToHom c.fixedSchemeHom_eq_ι_comp_support]

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
