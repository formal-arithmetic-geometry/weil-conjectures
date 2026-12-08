/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.External
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierPairing
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClassPushforward

/-!
# The kernel pushforward and the test maps of kernels, finite coefficients

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` and `T` separated
`Ω`-schemes of finite type with structure morphisms `a` and `a_T`, `f : T ⟶ X` a proper morphism
over `Ω`, `q = f × f : T ×_s T ⟶ X ×_s X` and `M ∈ D(T, Λ)` with `K = Rf_* M`. This file defines

* the *Verdier-dual pushforward* `χ_f : Rf_* 𝔻_T M ⟶ 𝔻_X K`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.verdierDualPushforwardMap`), the
  tensor–Hom transpose of `K ⊗ Rf_* 𝔻_T M ⟶ Rf_* (M ⊗ 𝔻_T M) ⟶ Rf_* ω_T ⟶ ω_X`;
* the *Künneth map* `Π_f : Rf_* N₁ ⊠ Rf_* N₂ ⟶ Rq_* (N₁ ⊠ N₂)`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.prodMapKunnethMap`), an isomorphism;
* the *kernel pushforward* `ρ_f = (1 ⊠ χ_f) ∘ Π_f⁻¹ : Rq_* (M ⊠ 𝔻_T M) ⟶ K ⊠ 𝔻_X K`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelPushforward`);
* the *kernel class in shriek form* `Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` of a correspondence, the
  `Rc_! ⊣ Rc^!` transpose of the mate of the coefficient followed by the external duality
  isomorphism (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelShriek`);
* the *test map* `Rp₁_!(Z ⊗ Lp₂^* K) ⟶ K` of a morphism `Z ⟶ K ⊠ 𝔻_X K`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTest`): the symmetry, the
  Künneth–Verdier pairing `Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ Rp₁^! K` and the adjunction `Rp₁_! ⊣ Rp₁^!`.
  Morphisms to `K ⊠ 𝔻_X K` are determined by their test maps
  (`CohomologicalCorrespondence.kernelTest_injective`);
* the *transport* of test maps along `f`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.kernelTransport`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

/-! ### The test map of a kernel -/

section Test

variable [HasInvertibleExponent Λ (Spec (.of Ω))] {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω))
  [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *test map* `Rp₁_!(Z ⊗ Lp₂^* K) ⟶ K` of a morphism `y : Z ⟶ K ⊠ 𝔻_X K`: the `Rp₁_! ⊣ Rp₁^!`
transpose of the symmetry followed by `Lp₂^* K ⊗ y` and the Künneth–Verdier pairing
`Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ K ⊠ ω_X ≅ Rp₁^! K`. -/
noncomputable def kernelTest
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj Z).obj
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)) ⟶ K :=
  ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
    ((derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) Z
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ≫
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
        (y : Z ⟶ (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K))) ≫
      (α_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ a).obj (op K)))).inv ≫
      (β_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ▷
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K)) ≫
      (α_ ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ a).obj (op K)))).hom ≫
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
        μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) K ((verdierDual Λ a).obj (op K)) ≫
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
      (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv)

variable {a K}

/-- Morphisms to `K ⊠ 𝔻_X K` are determined by their test maps, for `K ∈ Dctf(X, Λ)`. -/
lemma kernelTest_injective (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {y y' : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))}
    (h : kernelTest a K y = kernelTest a K y') : y = y' := by
  sorry

/-- The test map of a composite. -/
lemma kernelTest_comp
    {Z Z' : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (z : Z' ⟶ Z)
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    kernelTest a K (z ≫ y) =
      (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).map
          (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map z).app _) ≫
        kernelTest a K y := by
  sorry

end Test

/-! ### The evaluation kernel along `productDiagonal` -/

/-- The evaluation kernel `e_K : K ⊠ 𝔻_X K ⟶ RΔ_* ω_X`, with the diagonal `Δ = productDiagonal a`
of target `pullback a a`, the spelling of the kernel class. -/
noncomputable def evaluationKernelProd {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) [HasCompactification a]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) ⟶
      (R((productDiagonal a)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ a) :=
  evaluationKernel a K

/-! ### The kernel class in shriek form -/

section KernelShriek

variable [HasInvertibleExponent Λ (Spec (.of Ω))] {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)}
  [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The *kernel class in shriek form* `Rc_! Λ_C ⟶ K ⊠ 𝔻_X K` of a correspondence on
`K ∈ Dctf(X, Λ)`: the `Rc_! ⊣ Rc^!` transpose of the mate of the coefficient followed by the
external duality isomorphism `𝓗_c(K) ≅ Rc^! (K ⊠ 𝔻_X K)`. -/
noncomputable def kernelShriek (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    (R(c.support)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _) ⟶
      externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K)) :=
  ((rightDerivedUpperShriekAdjunction Λ c.support).homEquiv _ _).symm
    (c.mate ≫ (c.verdierDualityIso hK).hom)

/-- The kernel class is the `Rc_! ⊣ Rc^!` transpose of the kernel class in shriek form followed
by the evaluation kernel. -/
lemma kernelClass_eq_homEquiv (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    c.kernelClass hK =
      (rightDerivedUpperShriekAdjunction Λ c.support).homEquiv _ _
        (c.kernelShriek hK ≫ evaluationKernelProd a K) := by
  sorry

/-- The identification `Rp₁_!(Rc_! Λ_C ⊗ Lp₂^* K) ≅ Rc₁_! Lc₂^* K` of the source of the test map
of the kernel class: the projection formula of `c`, the composition isomorphism of
`c ≫ p₁ = c₁`, the left unitor and `Lc^* Lp₂^* ≅ Lc₂^*`. -/
noncomputable def kernelTestIso :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj
          ((R(c.support)_![ModuleCat.{u + 1} Λ]).obj (𝟙_ _))).obj
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)) ≅
      (R(c.c₁)_![ModuleCat.{u + 1} Λ]).obj ((L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K) :=
  (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).mapIso (projectionIsoApp Λ c.support _ _) ≪≫
    (rightDerivedLowerShriekCompIso Λ c.support (pullback.fst a a)).symm.app _ ≪≫
    (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst c.c₁ c.c₂ c.w)).app _ ≪≫
    (R(c.c₁)_![ModuleCat.{u + 1} Λ]).mapIso
      (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) _ _ ≪≫
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) c.support (pullback.snd a a) c.c₂
          (pullback.lift_snd c.c₁ c.c₂ c.w).symm).app K).symm)

end KernelShriek

/-! ### The kernel pushforward -/

section Pushforward

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *Verdier-dual pushforward* `χ_f : Rf_* 𝔻_T M ⟶ 𝔻_X (Rf_* M)` of a proper `f`: the
tensor–Hom transpose of the cup product, the evaluation and the trace,
`Rf_* M ⊗ Rf_* 𝔻_T M ⟶ Rf_* (M ⊗ 𝔻_T M) ⟶ Rf_* ω_T ⟶ ω_X`. -/
noncomputable def verdierDualPushforwardMap :
    (R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M)) ⟶
      (verdierDual Λ a).obj (op ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) :=
  (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)).homEquiv _ _
    (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)) ≫
      (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M) ≫
      dualizingComplexTrace Λ f a hf)

variable (N₁ N₂ : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The *Künneth map* `Π_f : Rf_* N₁ ⊠ Rf_* N₂ ⟶ Rq_* (N₁ ⊠ N₂)` of the product map
`q = f × f`. -/
noncomputable def prodMapKunnethMap :
    externalProduct (ModuleCat.{u + 1} Λ) a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N₁)
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N₂) ⟶
      (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) aT aT N₁ N₂) :=
  kunnethMapOfSquares (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.fst aT aT)
    (pullback.snd aT aT) (pullback.fst a a) (pullback.snd a a) f f (by simp) (by simp) N₁ N₂

instance isIso_prodMapKunnethMap [HasInvertibleExponent Λ (Spec (.of Ω))] :
    IsIso (prodMapKunnethMap hf N₁ N₂) := by
  sorry

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The *kernel pushforward* `ρ_f = (1 ⊠ χ_f) ∘ Π_f⁻¹ : Rq_* (M ⊠ 𝔻_T M) ⟶ Rf_* M ⊠ 𝔻_X (Rf_* M)`. -/
noncomputable def kernelPushforward :
    (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M))) ⟶
      externalProduct (ModuleCat.{u + 1} Λ) a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        ((verdierDual Λ a).obj (op ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))) :=
  inv (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M))) ≫
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M))

omit [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT]
  [LocallyOfFiniteType aT] [QuasiCompact aT] [IsProper f] [Finite Λ]
  [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The product map followed by the first projection is the first projection followed by `f`. -/
lemma prodMap_fst : prodMap a aT hf ≫ pullback.fst a a = pullback.fst aT aT ≫ f := by
  simp

instance : HasCompactification (prodMap a aT hf ≫ pullback.fst a a) :=
  HasCompactification.of_comp_eq _ (pullback.fst aT aT ≫ aT) a (by rw [prodMap_fst, Category.assoc, hf])

instance : QuasiCompact (prodMap a aT hf ≫ pullback.fst a a) :=
  HasCompactification.quasiCompact_of_locallyOfFiniteType _ a

variable [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]

/-- The *transport* along `f` of a test map `t : Rp₁_!(W ⊗ Lp₂^* M) ⟶ M` on `T ×_s T`:
```
Rp₁_!(Rq_* W ⊗ Lp₂^* Rf_* M) ≅ Rp₁_!(Rq_! W ⊗ Lp₂^* Rf_* M) ≅ Rp₁_! Rq_!(W ⊗ Lq^* Lp₂^* Rf_* M)
  ≅ Rf_! Rp₁_!(W ⊗ Lq^* Lp₂^* Rf_* M) ⟶ Rf_! Rp₁_!(W ⊗ Lp₂^* M) --Rf_! t--> Rf_! M ≅ Rf_* M,
```
the identification `Rq_! ≅ Rq_*`, the projection formula of `q`, the composition law of the square
`q ≫ p₁ = p₁ ≫ f`, the counit of `Lf^* ⊣ Rf_*` read through `p₂ ∘ q = f ∘ p₂`, and `Rf_! ≅ Rf_*`.
-/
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
            (pullback.snd aT aT) (pullback.snd a a) f (by simp) M)) ≫ t) ≫
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M

end Pushforward

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
