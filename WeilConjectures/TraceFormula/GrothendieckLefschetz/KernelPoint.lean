/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SectionPushforward
public import WeilConjectures.Tactic.ExactModProofs
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PushforwardComp

/-!
# The kernel point of a correspondence and the composition of traces

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a`,
`P = X ×_s X` and `c = (C, c₁, c₂, u)` a cohomological correspondence on `K ∈ Dctf(X, Λ)` with
proper pullback leg. This file defines the *kernel point* `θ_c(u) : Λ_P ⟶ K ⊠ 𝔻_X K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPoint`), the map
`Λ_P ⟶ Rc_* Λ_C ≅ Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` adjoint to `ũ` followed by the external duality
isomorphism `RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K)`.
Equivalently, the kernel point is the *kernel map* `Λ_P ⟶ RHom(Lp₂^* K, Rp₁^! K)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelHom`) followed by the inverse of the
Künneth–Verdier isomorphism `K ⊠ 𝔻_X K ≅ RHom(Lp₂^* K, Rp₁^! K)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPoint_eq`).

The kernel section of `c` is the kernel point followed by the evaluation kernel and the trace of
the diagonal (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelSection_eq`), and the
pushforward of a Borel–Moore section along a proper morphism is the unit followed by the direct
image of the section and the trace
(`AlgebraicGeometry.Etale.BorelMooreSection.pushforward_comp_eqToHom_eq`). Traces compose along
proper morphisms: `Rg_* τ_f ≫ τ_g = τ_{f ≫ g}`
(`AlgebraicGeometry.Etale.map_dualizingComplexTrace_comp_dualizingComplexTrace`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace BorelMooreSection

variable {B F S : Scheme.{u}}

/-- The pushforward of a Borel–Moore section `γ` of `B` along a proper `j : B ⟶ F` is
`Λ_F ⟶ Rj_* Lj^* Λ_F ≅ Rj_* Λ_B --γ--> Rj_* ω_B ⟶ ω_F`, the unit, the section and the trace
of `j`. -/
lemma pushforward_comp_eqToHom_eq {aF : F ⟶ S} {aB : B ⟶ S} [IsProper aF] [IsProper aB]
    (j : B ⟶ F) [IsProper j] (h : aB = j ≫ aF) (γ : BorelMooreSection Λ aB) :
    pushforward j (γ ≫ eqToHom (dualizingComplex_eq_of_eq Λ h)) =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app _ ≫
        (R((j)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) j).hom ≫ γ) ≫
        dualizingComplexTrace Λ j aF h.symm := by
  simp only [pushforward, Adjunction.sectionPushforward, dualizingComplexTrace, Functor.map_comp,
    Category.assoc]

end BorelMooreSection

variable (Λ) in
/-- **Composition of traces**: for proper `f : X ⟶ Y` and `g : Y ⟶ Z` over `S` with
`f ≫ g = h`, the trace `Rg_* Rf_* ω_X ⟶ Rg_* ω_Y ⟶ ω_Z` is
`Rg_* Rf_* ω_X ≅ Rh_* ω_X ⟶ ω_Z`. -/
theorem map_dualizingComplexTrace_comp_dualizingComplexTrace {X Y Z S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : X ⟶ Z) [IsProper f] [IsProper g] [IsProper h] (e : f ≫ g = h)
    {aZ : Z ⟶ S} {aY : Y ⟶ S} {aX : X ⟶ S} [IsProper aZ] [IsProper aY] [IsProper aX]
    (hg : g ≫ aZ = aY) (hf : f ≫ aY = aX) (hh : h ≫ aZ = aX) :
    (R((g)_*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f aY hf) ≫
        dualizingComplexTrace Λ g aZ hg =
      (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f g h e).hom.app _ ≫
        dualizingComplexTrace Λ h aZ hh := by
  subst hg hf
  rw [dualizingComplexTrace, dualizingComplexTrace, dualizingComplexTrace]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  subst e
  have key := Adjunction.map_trace_comp_trace (rightDerivedUpperShriekAdjunction Λ f)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f)
    (rightDerivedUpperShriekAdjunction Λ g)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) g)
    (rightDerivedUpperShriekAdjunction Λ (f ≫ g))
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (f ≫ g))
    (rightDerivedLowerStarCompIsoOfComp (ModuleCat.{u + 1} Λ) f g (f ≫ g) rfl)
    (rightDerivedLowerShriekCompIso Λ f g)
    (fun K ↦ rightDerivedLowerShriekCompIso_hom_app_comp_isoRightDerivedLowerStar Λ f g K)
    (rightDerivedUpperShriekDualizingComplexIso Λ f (g ≫ aZ)
      (rightDerivedLowerShriekCompIso Λ f (g ≫ aZ)))
    (rightDerivedUpperShriekDualizingComplexIso Λ g aZ (rightDerivedLowerShriekCompIso Λ g aZ))
    (rightDerivedUpperShriekDualizingComplexIso Λ (f ≫ g) aZ
        (rightDerivedLowerShriekCompIso Λ (f ≫ g) aZ) ≪≫
      eqToIso (dualizingComplex_eq_of_eq Λ (Category.assoc f g aZ)))
    (lowerShriekComp_dualizingComplexComp_counit_aux _ _ _ _ _ _ _ (by
      rw [rightDerivedUpperShriekDualizingComplexIso_assoc]
      simp))
  simp only [Iso.trans_inv, eqToIso.inv, Functor.map_comp, Category.assoc] at key
  rw [← (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
    (f ≫ g)).inv.naturality_assoc] at key
  simp only [Functor.map_comp, Category.assoc]
  exact_mod_proofs key

namespace CohomologicalCorrespondence

section General

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The identification `𝓗_c(K) = RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! RHom(Lp₂^* K, Rp₁^! K)` of the
trace-class source of a correspondence: the identifications `c₂ = c ≫ p₂`, `c₁ = c ≫ p₁`, the
composition isomorphisms and the exceptional inverse image of an internal hom. -/
noncomputable def traceClassSourceIso :
    c.traceClassSource ≅
      (R(c.support)^![Λ]).obj
        ((RHom(pullback a a)[ModuleCat.{u + 1} Λ].obj
          (op ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K))).obj
            ((R(pullback.fst a a)^![Λ]).obj K)) :=
  ((RHom(c.C)[ModuleCat.{u + 1} Λ]).mapIso
      (eqToIso (by rw [pullback.lift_snd]) :
        (L((c.support ≫ pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ≅
          (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K).op).app _ ≪≫
    ((RHom(c.C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
      ((rightDerivedUpperShriekIsoOfEq (pullback.lift_fst c.c₁ c.c₂ c.w).symm).app K) ≪≫
    ((RHom(c.C)[ModuleCat.{u + 1} Λ]).mapIso
        ((leftDerivedUpperStarComp _ c.support (pullback.snd a a)).app K).symm.op).app _ ≪≫
    ((RHom(c.C)[ModuleCat.{u + 1} Λ]).obj _).mapIso
      ((rightDerivedUpperShriekCompIso Λ c.support (pullback.fst a a)).app K) ≪≫
    (rightDerivedUpperShriekDerivedHomIso Λ c.support
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
      ((R(pullback.fst a a)^![Λ]).obj K)).symm

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The external duality isomorphism of the trace-class source is
`𝓗_c(K) ≅ Rc^! RHom(Lp₂^* K, Rp₁^! K)` followed by `Rc^!` of the inverse of the Künneth–Verdier
isomorphism. -/
lemma verdierDualityIso_hom_eq (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    (c.verdierDualityIso hK).hom =
      c.traceClassSourceIso.hom ≫
        (R(c.support)^![Λ]).map (kunnethVerdierIso Λ a a hK hK).inv := by
  have : c.verdierDualityIso hK =
      c.traceClassSourceIso ≪≫ (R(c.support)^![Λ]).mapIso (kunnethVerdierIso Λ a a hK hK).symm := by
    ext
    change _ = (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ _
    simp only [Category.assoc]
    rfl
  rw [this, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]

end General

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The *kernel point* `θ_c(u) : Λ_P ⟶ K ⊠ 𝔻_X K` of a cohomological correspondence on
`K ∈ Dctf(X, Λ)`: the map `Λ_P ⟶ Rc_* Λ_C ≅ Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` adjoint to the composite
`Λ_C --ũ--> RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! (K ⊠ 𝔻_X K)`. -/
noncomputable def kernelPoint [IsProper c.c₂]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    𝟙_ (DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) ⟶
      externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) :=
  Adjunction.sectionIntegral
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c.support)
    (rightDerivedUpperShriekAdjunction Λ c.support)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c.support)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) c.support)
    (c.mate ≫ (c.verdierDualityIso hK).hom)


/-- The *kernel map* `Λ_P ⟶ RHom(Lp₂^* K, Rp₁^! K)` of a cohomological correspondence: the map
`Λ_P ⟶ Rc_* Λ_C ≅ Rc_! Λ_C ⟶ RHom(Lp₂^* K, Rp₁^! K)` adjoint to the composite
`Λ_C --ũ--> RHom(Lc₂^* K, Rc₁^! K) ≅ Rc^! RHom(Lp₂^* K, Rp₁^! K)`. -/
noncomputable def kernelHom [IsProper c.c₂] :
    𝟙_ (DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) ⟶
      (RHom(pullback a a)[ModuleCat.{u + 1} Λ].obj
          (op ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K))).obj
        ((R(pullback.fst a a)^![Λ]).obj K) :=
  Adjunction.sectionIntegral
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c.support)
    (rightDerivedUpperShriekAdjunction Λ c.support)
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) c.support)
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) c.support)
    (c.mate ≫ c.traceClassSourceIso.hom)

/-- The kernel point is the kernel map followed by the inverse of the Künneth–Verdier
isomorphism `K ⊠ 𝔻_X K ≅ RHom(Lp₂^* K, Rp₁^! K)`. -/
lemma kernelPoint_eq [IsProper c.c₂] (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.kernelPoint hK = c.kernelHom ≫ (kunnethVerdierIso Λ a a hK hK).inv := by
  rw [kernelPoint, kernelHom, verdierDualityIso_hom_eq, ← Category.assoc,
    Adjunction.sectionIntegral_comp_map]

/-- The kernel section `c_* σ_c(u)` is the kernel point followed by the evaluation kernel and
the trace of the diagonal. -/
lemma kernelSection_eq [IsProper c.c₂] (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.kernelSection hK = c.kernelPoint hK ≫ evaluationKernel a K ≫ diagonalTrace a := by
  rw [kernelSection, BorelMooreSection.pushforward, supportSection, ← Category.assoc c.mate]
  exact Adjunction.sectionPushforward_comp_map_comp _ _ _ _ _ _ _

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
