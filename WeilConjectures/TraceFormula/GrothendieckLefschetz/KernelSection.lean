/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.DualBaseChangeTrace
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
structure morphisms by composing with `eqToHom (dualizingComplex_eq_of_eq _)`.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace BorelMooreSection

variable {F B S : Scheme.{u}}

/-- The integrand of a Borel–Moore section transported along equal structure morphisms is the
integrand of the section. -/
lemma integrand_comp_eqToHom {aF aF' : F ⟶ S} [IsProper aF] [IsProper aF'] (e : aF = aF')
    (α : BorelMooreSection Λ aF) :
    integrand (aF := aF') (α ≫ eqToHom (dualizingComplex_eq_of_eq Λ e)) = α.integrand := by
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

omit [Finite Λ] in
/-- The unit followed by the image of an adjoint morphism. -/
private lemma unit_app_comp_map_homEquiv_symm_comp {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) {A : 𝒞} {B B' : 𝒟} {Z : 𝒞} (T : A ⟶ G.obj B)
    (g : B ⟶ B') (h : G.obj B' ⟶ Z) :
    adj.unit.app A ≫ G.map ((adj.homEquiv A B).symm T ≫ g) ≫ h = T ≫ G.map g ≫ h := by
  have := adj.homEquiv_naturality_right ((adj.homEquiv A B).symm T) g
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit] at this
  simp only [Functor.comp_obj] at this
  rw [reassoc_of% this]

omit [Finite Λ] in
/-- The pushforward of the adjoint of `T`, read through `ε`, is `T` followed by the trace. -/
private lemma sectionPushforward_inv_comp_homEquiv_symm_comp {C₁ C₂ : Type*} [Category C₁]
    [Category C₂] {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L) {S : C₁ ⥤ C₂} {R : C₂ ⥤ C₁}
    (b : S ⊣ R) (I : S ≅ L) {e₂ : C₂} {e₁ : C₁} (ε : U.obj e₂ ≅ e₁) {ω₂ : C₂} {ω₁ ω₁' : C₁}
    (d : R.obj ω₂ ≅ ω₁) (T : e₂ ⟶ L.obj ω₁') (x : ω₁' ⟶ ω₁) :
    Adjunction.sectionPushforward a b I ε d ((ε.inv ≫ (a.homEquiv _ _).symm T) ≫ x) =
      T ≫ L.map x ≫ I.inv.app ω₁ ≫ S.map d.inv ≫ b.counit.app ω₂ := by
  simp only [Adjunction.sectionPushforward, Category.assoc, Iso.hom_inv_id_assoc]
  rw [unit_app_comp_map_homEquiv_symm_comp]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

variable (a) in
/-- The structure morphism `a_P : X ×_s X ⟶ s`. -/
noncomputable abbrev structureMorphismProduct : pullback a a ⟶ Spec (.of Ω) :=
  pullback.fst a a ≫ a

omit [IsProper a] in
/-- The diagonal followed by `a_P` is `a`. -/
lemma diagonal_comp_structureMorphismProduct :
    (pullback.diagonal a : X ⟶ pullback a a) ≫ structureMorphismProduct a = a := by
  rw [structureMorphismProduct, pullback.diagonal_fst_assoc]

variable (a) in
/-- The *trace of the diagonal* `τ_Δ : RΔ_* ω_X ⟶ ω_P`, the counit of `RΔ_! ⊣ RΔ^!` read through
`RΔ_! ≅ RΔ_*` and `RΔ^! ω_P ≅ ω_X`. -/
noncomputable abbrev diagonalTrace :
    (R(lowerStar (ModuleCat.{u + 1} Λ) (Y := pullback a a) (pullback.diagonal a))).obj
        (dualizingComplex Λ a) ⟶ dualizingComplex Λ (structureMorphismProduct a) :=
  dualizingComplexTrace Λ (Y := pullback a a) (pullback.diagonal a) (structureMorphismProduct a)
    (diagonal_comp_structureMorphismProduct (a := a))

instance [IsProper c.c₂] : IsProper (c.c₁ ≫ a) := by
  rw [c.w]
  infer_instance

instance [IsProper c.c₂] : IsProper (c.support ≫ structureMorphismProduct a) := by
  rw [pullback.lift_fst_assoc]
  infer_instance

instance [IsProper c.c₂] : IsProper c.support :=
  IsProper.of_comp c.support (structureMorphismProduct a)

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
    BorelMooreSection Λ (c.support ≫ structureMorphismProduct a) :=
  c.mate ≫ (c.verdierDualityIso hK).hom ≫
    (R(c.support)^![Λ]).map (evaluationKernel a K ≫ diagonalTrace a) ≫
    (rightDerivedUpperShriekDualizingComplexIso Λ c.support (structureMorphismProduct a)
      (rightDerivedLowerShriekCompIso Λ c.support (structureMorphismProduct a))).hom

/-- The *kernel section* `c_* σ_c(u) : Λ_P ⟶ ω_P` of a cohomological correspondence on
`K ∈ Dctf(X, Λ)`, the pushforward of the support section along the support `c : C ⟶ X ×_s X`. -/
noncomputable def kernelSection [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    BorelMooreSection Λ (structureMorphismProduct a) :=
  BorelMooreSection.pushforward c.support (c.supportSection hK)

omit [IsProper a] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The structure morphism of the fixed scheme through the support. -/
lemma fixedSchemeHom_eq_ι_comp_support :
    c.fixedSchemeHom = fixedSchemeι a c.c₁ c.c₂ c.w ≫ c.support ≫ structureMorphismProduct a := by
  rw [fixedSchemeHom_eq, pullback.lift_fst_assoc]

omit [IsProper a] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The projection of the fixed scheme to `X` is proper. -/
private lemma isProper_fixedSchemeProj [IsProper a] [IsProper c.c₂] :
    IsProper (fixedSchemeProj a c.c₁ c.c₂ c.w) :=
  IsProper.of_comp _ a

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The tail of the trace morphism followed by the trace along `ι : Fix(c) ⟶ C` is the trace of the
diagonal followed by `Rc^! ω_P ≅ ω_C`. -/
lemma traceMap_tail_comp_trace [IsProper c.c₂] :
    ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ
      (isPullback_fixedScheme a c.c₁ c.c₂ c.w)).app (dualizingComplex Λ a)).hom ≫
    (R((fixedSchemeι a c.c₁ c.c₂ c.w)_*[ModuleCat.{u + 1} Λ])).map
      ((rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a
        (rightDerivedLowerShriekCompIso Λ (fixedSchemeProj a c.c₁ c.c₂ c.w) a)).hom ≫
        eqToHom (dualizingComplex_eq_of_eq Λ c.fixedSchemeHom_eq_ι_comp_support)) ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
      (fixedSchemeι a c.c₁ c.c₂ c.w)).inv.app _ ≫
    (R(fixedSchemeι a c.c₁ c.c₂ c.w)_![ModuleCat.{u + 1} Λ]).map
      (rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeι a c.c₁ c.c₂ c.w)
        (c.support ≫ structureMorphismProduct a) (rightDerivedLowerShriekCompIso Λ
          (fixedSchemeι a c.c₁ c.c₂ c.w) (c.support ≫ structureMorphismProduct a))).inv ≫
    (rightDerivedUpperShriekAdjunction Λ (fixedSchemeι a c.c₁ c.c₂ c.w)).counit.app
      (dualizingComplex Λ (c.support ≫ structureMorphismProduct a)) =
    (R(c.support)^![Λ]).map (diagonalTrace a) ≫
      (rightDerivedUpperShriekDualizingComplexIso Λ c.support (structureMorphismProduct a)
        (rightDerivedLowerShriekCompIso Λ c.support (structureMorphismProduct a))).hom := by
  have := isProper_fixedSchemeProj c
  exact rightDerivedUpperShriekLowerStarBaseChangeIso_hom_app_comp_trace Λ (c := c.support)
    (isPullback_fixedScheme a c.c₁ c.c₂ c.w) (diagonal_comp_structureMorphismProduct (a := a))
    c.fixedSchemeHom_eq_ι_comp_support

/-- **The pushforward of the trace class to the support**: the pushforward along
`ι : Fix(c) ⟶ C` of the trace class `Tr_c(u)` is the support section `σ_c(u)`. -/
theorem pushforward_traceClass [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    BorelMooreSection.pushforward (fixedSchemeι a c.c₁ c.c₂ c.w)
        (c.traceClass hK ≫
          eqToHom (dualizingComplex_eq_of_eq Λ c.fixedSchemeHom_eq_ι_comp_support)) =
      c.supportSection hK := by
  have := isProper_fixedSchemeProj c
  refine (sectionPushforward_inv_comp_homEquiv_symm_comp
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (fixedSchemeι a c.c₁ c.c₂ c.w))
    (rightDerivedUpperShriekAdjunction Λ (fixedSchemeι a c.c₁ c.c₂ c.w))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
      (fixedSchemeι a c.c₁ c.c₂ c.w))
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (fixedSchemeι a c.c₁ c.c₂ c.w))
    (rightDerivedUpperShriekDualizingComplexIso Λ (fixedSchemeι a c.c₁ c.c₂ c.w)
      (c.support ≫ structureMorphismProduct a)
      (rightDerivedLowerShriekCompIso Λ (fixedSchemeι a c.c₁ c.c₂ c.w)
          (c.support ≫ structureMorphismProduct a)))
    (c.mate ≫ c.traceMap hK) _).trans ?_
  rw [Category.assoc, supportSection]
  refine congrArg (c.mate ≫ ·) ?_
  rw [traceMap]
  simp only [Category.assoc]
  refine congrArg ((c.verdierDualityIso hK).hom ≫ ·) ?_
  rw [Functor.map_comp, Category.assoc]
  refine congrArg ((R(c.support)^![Λ]).map (evaluationKernel a K) ≫ ·) ?_
  rw [← Functor.map_comp_assoc]
  exact c.traceMap_tail_comp_trace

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
