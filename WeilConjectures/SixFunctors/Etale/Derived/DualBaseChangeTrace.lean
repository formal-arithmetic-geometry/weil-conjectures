/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.DualizingComplexSquare

/-!
# Dual base change and the traces of the dualizing complexes

Let `ι ≫ c = d ≫ Δ` be a cartesian square of schemes over a base `S`, with `ι` and `Δ` proper,
structure morphisms `a_P` of the target of `c` and `a = Δ ≫ a_P`. The trace
`τ_ι : Rι_* ω_{ι ≫ c ≫ a_P} ⟶ ω_{c ≫ a_P}` after dual base change
`Rc^! RΔ_* ω_a ≅ Rι_* Rd^! ω_a ≅ Rι_* ω_{d ≫ a}` is `Rc^!` of the trace
`τ_Δ : RΔ_* ω_a ⟶ ω_P` followed by `Rc^! ω_P ≅ ω_{c ≫ a_P}`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekLowerStarBaseChangeIso_hom_app_comp_trace`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- The *trace* `τ_f : Rf_* ω_X ⟶ ω_Y` of a proper morphism `f : X ⟶ Y` over `S`, for
`f ≫ a_Y = a_X`:
```
Rf_* ω_{a_X} = Rf_* ω_{f ≫ a_Y} ≅ Rf_! ω_{f ≫ a_Y} ≅ Rf_! Rf^! ω_Y ⟶ ω_Y,
```
the identification `Rf_! ≅ Rf_*`, the composition isomorphism of the dualizing complexes and the
counit of `Rf_! ⊣ Rf^!`. -/
noncomputable def dualizingComplexTrace {X Y S : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (aY : Y ⟶ S) {aX : X ⟶ S} [HasCompactification aY] [HasCompactification aX]
    [HasCompactification (f ≫ aY)] [QuasiCompact (f ≫ aY)] (h : f ≫ aY = aX) :
    (R((f)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ aX) ⟶ dualizingComplex Λ aY :=
  (R((f)_*[ModuleCat.{u + 1} Λ])).map (eqToHom (dualizingComplex_eq_of_eq Λ h.symm)) ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).inv.app
      (dualizingComplex Λ (f ≫ aY)) ≫
    (R(f)_![ModuleCat.{u + 1} Λ]).map
      (rightDerivedUpperShriekDualizingComplexIso Λ f aY
        (rightDerivedLowerShriekCompIso Λ f aY)).inv ≫
    (rightDerivedUpperShriekAdjunction Λ f).counit.app (dualizingComplex Λ aY)

variable {F C X P S : Scheme.{u}} {ι : F ⟶ C} {d : F ⟶ X} {c : C ⟶ P} {Δ : X ⟶ P} {aP : P ⟶ S}
  {a : X ⟶ S} [IsProper ι] [IsProper Δ] [HasCompactification c]
  [HasCompactification d]
  [HasCompactification aP] [HasCompactification a] [QuasiCompact c] [QuasiCompact d]
  [QuasiCompact aP] [HasCompactification (ι ≫ c)] [QuasiCompact (ι ≫ c)]
  [HasCompactification (d ≫ Δ)] [QuasiCompact (d ≫ Δ)] [HasCompactification (c ≫ aP)]
  [QuasiCompact (c ≫ aP)] [HasCompactification (Δ ≫ aP)] [QuasiCompact (Δ ≫ aP)]
  [HasCompactification (d ≫ a)] [QuasiCompact (d ≫ a)] [HasCompactification (ι ≫ c ≫ aP)]
  [QuasiCompact (ι ≫ c ≫ aP)]

/-- **Dual base change and the traces**: for a cartesian square `ι ≫ c = d ≫ Δ` with `ι` and `Δ`
proper over a base through `a_P` and `a = Δ ≫ a_P`,
```
Rc^! RΔ_* ω_a ≅ Rι_* Rd^! ω_a ≅ Rι_* ω_{d ≫ a} = Rι_* ω_{ι ≫ c ≫ a_P} ≅ Rι_! ω_{ι ≫ c ≫ a_P}
  ≅ Rι_! Rι^! ω_{c ≫ a_P} ⟶ ω_{c ≫ a_P}
```
is `Rc^!` of the trace `RΔ_* ω_a = RΔ_* ω_{Δ ≫ a_P} ≅ RΔ_! RΔ^! ω_P ⟶ ω_P` followed by
`Rc^! ω_P ≅ ω_{c ≫ a_P}`. -/
theorem rightDerivedUpperShriekLowerStarBaseChangeIso_hom_app_comp_trace
    (sq : IsPullback ι d c Δ) (hΔ : Δ ≫ aP = a) (hb : d ≫ a = ι ≫ c ≫ aP) :
    ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).app (dualizingComplex Λ a)).hom ≫
        (R((ι)_*[ModuleCat.{u + 1} Λ])).map
          ((rightDerivedUpperShriekDualizingComplexIso Λ d a
            (rightDerivedLowerShriekCompIso Λ d a)).hom ≫
            eqToHom (dualizingComplex_eq_of_eq Λ hb)) ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι).inv.app _ ≫
        (R(ι)_![ModuleCat.{u + 1} Λ]).map
          (rightDerivedUpperShriekDualizingComplexIso Λ ι (c ≫ aP)
            (rightDerivedLowerShriekCompIso Λ ι (c ≫ aP))).inv ≫
        (rightDerivedUpperShriekAdjunction Λ ι).counit.app (dualizingComplex Λ (c ≫ aP)) =
      (R(c)^![Λ]).map (dualizingComplexTrace Λ Δ aP hΔ) ≫
      (rightDerivedUpperShriekDualizingComplexIso Λ c aP
        (rightDerivedLowerShriekCompIso Λ c aP)).hom := by
  rw [dualizingComplexTrace]
  have hC := rightDerivedUpperShriekLowerStarBaseChangeMap_app_comp_counit Λ sq
    (dualizingComplex Λ aP)
  have hW := rightDerivedUpperShriekDualizingComplexIso_square Λ sq.w hΔ hb
  have hI₁ := NatTrans.naturality
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) Δ).inv
    (rightDerivedUpperShriekDualizingComplexIso Λ Δ aP (rightDerivedLowerShriekCompIso Λ Δ aP)).inv
  have hI₂ := NatTrans.naturality
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι).inv
    (rightDerivedUpperShriekDualizingComplexIso Λ ι (c ≫ aP)
      (rightDerivedLowerShriekCompIso Λ ι (c ≫ aP))).inv
  have hI₃ := NatTrans.naturality
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) ι).inv
    ((R(ι)^![Λ]).map (rightDerivedUpperShriekDualizingComplexIso Λ c aP
      (rightDerivedLowerShriekCompIso Λ c aP)).hom)
  have hε := (rightDerivedUpperShriekAdjunction Λ ι).counit.naturality
    (rightDerivedUpperShriekDualizingComplexIso Λ c aP (rightDerivedLowerShriekCompIso Λ c aP)).hom
  have hBC := (rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).hom.naturality
    (eqToHom (dualizingComplex_eq_of_eq Λ hΔ.symm) ≫
      (rightDerivedUpperShriekDualizingComplexIso Λ Δ aP
        (rightDerivedLowerShriekCompIso Λ Δ aP)).inv)
  simp only [Functor.comp_map, Functor.id_map] at hI₁ hI₂ hI₃ hε hBC
  have hBC' : (R(c)^![Λ]).map ((R((Δ)_*[ModuleCat.{u + 1} Λ])).map
      (eqToHom (dualizingComplex_eq_of_eq Λ hΔ.symm) ≫
        (rightDerivedUpperShriekDualizingComplexIso Λ Δ aP
          (rightDerivedLowerShriekCompIso Λ Δ aP)).inv)) =
      ((rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).app (dualizingComplex Λ a)).hom ≫
        (R((ι)_*[ModuleCat.{u + 1} Λ])).map ((R(d)^![Λ]).map
          (eqToHom (dualizingComplex_eq_of_eq Λ hΔ.symm) ≫
            (rightDerivedUpperShriekDualizingComplexIso Λ Δ aP
              (rightDerivedLowerShriekCompIso Λ Δ aP)).inv)) ≫
        (rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq).app
          ((R(Δ)^![Λ]).obj (dualizingComplex Λ aP)) := by
    have hinv : (rightDerivedUpperShriekLowerStarBaseChangeIso Λ sq).inv =
        rightDerivedUpperShriekLowerStarBaseChangeMap Λ sq := rfl
    rw [Iso.app_hom, ← reassoc_of% hBC, ← hinv, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [← reassoc_of% hI₂, ← reassoc_of% hI₁, ← (R((Δ)_*[ModuleCat.{u + 1} Λ])).map_comp_assoc,
    (R(c)^![Λ]).map_comp, hBC']
  have hW' := congrArg (R((ι)_*[ModuleCat.{u + 1} Λ])).map hW
  simp only [Functor.map_comp, Category.assoc] at hW' hC ⊢
  rw [reassoc_of% hC, ← hε, ← reassoc_of% hI₃, reassoc_of% hW']

end AlgebraicGeometry.Etale
