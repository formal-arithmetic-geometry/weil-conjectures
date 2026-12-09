/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelTest

/-!
# The test map of the kernel pushforward

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` and `T` separated
`Ω`-schemes of finite type with structure morphisms `a` and `a_T`, `f : T ⟶ X` a proper morphism
over `Ω`, `q = f × f : T ×_s T ⟶ X ×_s X` and `M ∈ D(T, Λ)`. This file defines the *transport*
along `f` of a test map `Rp₁_!(W ⊗ Lp₂^* M) ⟶ M` on `T ×_s T`, a test map
`Rp₁_!(Rq_* W ⊗ Lp₂^* Rf_* M) ⟶ Rf_* M` on `X ×_s X`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTransport`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT]
  [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f] [Finite Λ] in
/-- The product map followed by the first projection is the first projection followed by `f`. -/
lemma prodMap_fst : prodMap a aT hf ≫ pullback.fst a a = pullback.fst aT aT ≫ f := by
  simp

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT]
  [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f] [Finite Λ] in
/-- The product map followed by the second projection is the second projection followed by
`f`. -/
lemma prodMap_snd : prodMap a aT hf ≫ pullback.snd a a = pullback.snd aT aT ≫ f := by
  simp

instance : HasCompactification (prodMap a aT hf ≫ pullback.fst a a) :=
  HasCompactification.of_comp_eq _ (pullback.fst aT aT ≫ aT) a
    (by rw [prodMap_fst, Category.assoc, hf])

instance : QuasiCompact (prodMap a aT hf ≫ pullback.fst a a) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ a

variable [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]

/-- The *transport* along `f` of a test map `t : Rp₁_!(W ⊗ Lp₂^* M) ⟶ M` on `T ×_s T`:
```
Rp₁_!(Rq_* W ⊗ Lp₂^* Rf_* M) ≅ Rp₁_!(Rq_! W ⊗ Lp₂^* Rf_* M) ≅ Rp₁_! Rq_!(W ⊗ Lq^* Lp₂^* Rf_* M)
  ≅ Rf_! Rp₁_!(W ⊗ Lq^* Lp₂^* Rf_* M) ⟶ Rf_! Rp₁_!(W ⊗ Lp₂^* M) --Rf_! t--> Rf_! M ≅ Rf_* M,
```
the identification `Rq_! ≅ Rq_*`, the projection formula of `q`, the composition law of the square
`q ≫ p₁ = p₁ ≫ f`, the counit of `Lf^* ⊣ Rf_*` read through `q ≫ p₂ = p₂ ≫ f`, and
`Rf_! ≅ Rf_*`. -/
noncomputable def kernelTransport
    {W : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (t : (R(pullback.fst aT aT)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).obj W).obj
          ((L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])).obj M)) ⟶ M) :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj
          ((R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).obj W)).obj
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))) ⟶
      (R((f)_*[ModuleCat.{u + 1} Λ])).obj M :=
  (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
      (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
          (prodMap a aT hf)).inv.app W)).app _ ≫
        (projectionIsoApp Λ (prodMap a aT hf) W _).hom) ≫
    (rightDerivedLowerShriekSquareIso Λ (prodMap_fst hf)).hom.app _ ≫
    (R(f)_![ModuleCat.{u + 1} Λ]).map
      ((R(pullback.fst aT aT)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).obj W).map
          (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf)
            (pullback.snd aT aT) (pullback.snd a a) f (prodMap_snd hf) M)) ≫ t) ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
