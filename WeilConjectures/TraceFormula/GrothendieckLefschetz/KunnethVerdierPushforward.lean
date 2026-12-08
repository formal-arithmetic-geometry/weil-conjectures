/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierPairing
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.EvaluationPushforward

/-!
# The Künneth–Verdier isomorphism and proper pushforward to the point

Let `Ω` be a field, `Λ` a finite ring of exponent invertible in `Ω`, `X` a proper `Ω`-scheme
with structure morphism `a`, `s = Spec Ω`, `p₁, p₂` the projections of `P = X ×_s X`, `π₁, π₂`
those of `s ×_s s`, `q = a × a : P ⟶ s ×_s s` and `K ∈ Dctf(X, Λ)`. This file shows that the
Künneth map to the point `ρ : Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ Rq_* (K ⊠ 𝔻_X K)` is an isomorphism
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.isIso_kunnethPushforwardMap`), by the
ordinary external Künneth formula, and defines the *pushforward map of internal homs*
`Rq_* RHom(Lp₂^* K, Rp₁^! K) ⟶ RHom(Lπ₂^* Ra_! K, Rπ₁^! Ra_! K)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.derivedHomPushforwardMap`), the transpose of
```
Lπ₂^* Ra_! K ⊗ Rq_* H ⟶ Rq_* (Lq^* Lπ₂^* Ra_! K ⊗ H) ⟶ Rq_* (Lp₂^* K ⊗ H) ⟶ Rq_* Rp₁^! K
  ⟶ Rπ₁^! Ra_! K,
```
`H = RHom(Lp₂^* K, Rp₁^! K)`, built from the base change counit `Lq^* Lπ₂^* Ra_* K ⟶ Lp₂^* K`,
the evaluation and the *exceptional pushforward map* `Rq_* Rp₁^! K ⟶ Rπ₁^! Ra_! K`, the transpose
of the counit of `Rp₁_! ⊣ Rp₁^!` read through `Rπ₁_! Rq_! ≅ Ra_! Rp₁_!`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.exceptionalPushforwardMap`).

The Künneth–Verdier isomorphisms `κ : K ⊠ 𝔻 K ≅ RHom(Lp₂^* K, Rp₁^! K)` of `X` and of the
point are compatible with these maps: `ρ ≫ Rq_* κ_X ≫ (pushforward map) = κ_s`
(`CohomologicalCorrespondence.kunnethPushforwardMap_comp_derivedHomPushforwardMap`). Since `κ` is
the transpose of the Künneth–Verdier pairing
`Lp₂^* K ⊗ (Lp₁^* K ⊗ Lp₂^* 𝔻K) ⟶ Lp₁^* K ⊗ Lp₂^* ω ≅ Rp₁^! K`
(`AlgebraicGeometry.Etale.whiskerLeft_kunnethVerdierIso_hom_comp_counit`), this is the same
statement for the pairings
(`CohomologicalCorrespondence.homEquiv_kunnethVerdierPairing_comp_exceptionalPushforwardMap`, not
yet proved).

## Implementation details

The proof that `ρ` is an isomorphism goes through abstract lemmas over arbitrary categories, to
which the invertible factors of `ρ` are passed explicitly: instance search does not find the
invertibility of the images of the factors under the derived functors.

The pushforward map of internal homs is built from the generic construction
`CategoryTheory.Adjunction.pushforwardPairing`, and the reduction to the pairings is the generic
`CategoryTheory.Adjunction.comp_map_comp_homEquiv_pushforwardPairing`, instantiated with all its
arguments unified from the goal: the bodies of definitions in `D(X_ét)` carry abstracted proofs
of their instance arguments, and comparing them with freshly elaborated terms makes the kernel
unfold the derived categories.

The compatibility of the pairings is the compatibility of the exceptional Künneth isomorphism
`Rp₁^! K ≅ K ⊠ ω_X` with proper direct images and the traces, together with the compatibility of
the evaluation with `ρ`
(`CohomologicalCorrespondence.kunnethPushforwardMap_comp_map_evaluationKernel_comp_trace`).
-/


@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

namespace CategoryTheory.Adjunction

/-- The *pushforward pairing* `A ⊗ Rq (R_B N) ⟶ M` of `ξ : Rq N ⟶ M`, for an adjunction
`Lq ⊣ Rq`, tensor products `T_S`, `T_P` with comparisons `tc : Lq (X ⊗ Y) ⟶ Lq X ⊗ Lq Y`, a
morphism `β : Lq A ⟶ B` and an adjunction `B ⊗ - ⊣ R_B`: the transpose along `Lq ⊣ Rq` of
`Lq (A ⊗ Rq R_B N) ⟶ Lq A ⊗ Lq Rq R_B N ⟶ B ⊗ R_B N ⟶ N`, followed by `ξ`. -/
def pushforwardPairing {𝒮 𝒟 : Type*} [Category 𝒮] [Category 𝒟] {Lq : 𝒮 ⥤ 𝒟} {Rq : 𝒟 ⥤ 𝒮}
    (adj : Lq ⊣ Rq) (TS : 𝒮 ⥤ 𝒮 ⥤ 𝒮) (TP : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    (tc : ∀ X Y : 𝒮, Lq.obj ((TS.obj X).obj Y) ⟶ (TP.obj (Lq.obj X)).obj (Lq.obj Y))
    {A : 𝒮} {B : 𝒟} (β : Lq.obj A ⟶ B) {RB : 𝒟 ⥤ 𝒟} (adjB : TP.obj B ⊣ RB) {N : 𝒟} {M : 𝒮}
    (ξ : Rq.obj N ⟶ M) : (TS.obj A).obj (Rq.obj (RB.obj N)) ⟶ M :=
  adj.homEquiv _ _ (tc A _ ≫ (TP.map β).app _ ≫ (TP.obj B).map (adj.counit.app _) ≫
    adjB.counit.app N) ≫ ξ

/-- If isomorphisms `κ_X`, `κ_S` are the transposes of pairings `pairX`, `pairS`, and `pairX`,
read through the transpose of `ρ` and transposed along `Lq ⊣ Rq`, followed by `ξ` is `pairS`,
then `ρ ≫ Rq κ_X` followed by the transpose of the pushforward pairing of `ξ` is `κ_S`. -/
lemma comp_map_comp_homEquiv_pushforwardPairing {𝒮 𝒟 : Type*} [Category 𝒮] [Category 𝒟]
    {Lq : 𝒮 ⥤ 𝒟} {Rq : 𝒟 ⥤ 𝒮} (adj : Lq ⊣ Rq) (TS : 𝒮 ⥤ 𝒮 ⥤ 𝒮) (TP : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    (tc : ∀ X Y : 𝒮, Lq.obj ((TS.obj X).obj Y) ⟶ (TP.obj (Lq.obj X)).obj (Lq.obj Y))
    (tc_nat : ∀ (X : 𝒮) {Y Y' : 𝒮} (f : Y ⟶ Y'),
      Lq.map ((TS.obj X).map f) ≫ tc X Y' = tc X Y ≫ (TP.obj _).map (Lq.map f))
    {A PS BS : 𝒮} {B PX BX : 𝒟} (β : Lq.obj A ⟶ B)
    {RA : 𝒮 ⥤ 𝒮} (adjA : TS.obj A ⊣ RA) {RB : 𝒟 ⥤ 𝒟} (adjB : TP.obj B ⊣ RB)
    (ρ : PS ⟶ Rq.obj PX) (κX : PX ≅ RB.obj BX) (κS : PS ≅ RA.obj BS) (ξ : Rq.obj BX ⟶ BS)
    (pairX : (TP.obj B).obj PX ⟶ BX) (pairS : (TS.obj A).obj PS ⟶ BS)
    (hX : (TP.obj B).map κX.hom ≫ adjB.counit.app BX = pairX)
    (hS : (TS.obj A).map κS.hom ≫ adjA.counit.app BS = pairS)
    (h : adj.homEquiv _ _ (tc A PS ≫ (TP.map β).app _ ≫ (TP.obj B).map ((adj.homEquiv _ _).symm ρ) ≫
      pairX) ≫ ξ = pairS) :
    ρ ≫ Rq.map κX.hom ≫ adjA.homEquiv _ _ (pushforwardPairing adj TS TP tc β adjB ξ) =
      κS.hom := by
  rw [pushforwardPairing, ← Category.assoc, ← Adjunction.homEquiv_naturality_left,
    ← (adjA.homEquiv _ _).apply_symm_apply κS.hom, Adjunction.homEquiv_counit, hS, ← h]
  congr 1
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_left]
  congr 2
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, reassoc_of% (tc_nat A (Rq.map κX.hom)),
    reassoc_of% (tc_nat A ρ), ← hX]
  have n₁ := (TP.map β).naturality (Lq.map ρ)
  have n₂ := (TP.map β).naturality (Lq.map (Rq.map κX.hom))
  have c := adj.counit.naturality κX.hom
  simp only [Functor.comp_map, Functor.id_map] at c
  have c' := congrArg (TP.obj B).map c
  simp only [Functor.map_comp] at c'
  rw [reassoc_of% n₂, reassoc_of% n₁, reassoc_of% c', Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

omit [Finite Λ] in
/-- A composite of morphisms in each variable of a bifunctor with an isomorphism is an
isomorphism. -/
private lemma isIso_bifunctor_map_comp {𝒞 : Type*} [Category 𝒞] (T : 𝒞 ⥤ 𝒞 ⥤ 𝒞)
    {A A' B B' Z : 𝒞} (f : A ⟶ A') (g : B ⟶ B') (k : (T.obj A').obj B' ⟶ Z) [IsIso f] [IsIso g]
    [hk : IsIso k] : IsIso ((T.map f).app B ≫ (T.obj A').map g ≫ k) := by
  infer_instance

omit [Finite Λ] in
/-- An isomorphism followed by the image of a composite of two isomorphisms under a composite of
functors is an isomorphism. -/
private lemma isIso_comp_map_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    (G : 𝒞 ⥤ 𝒞) {A B C : 𝒞} {Z : 𝒟} (x : Z ⟶ F.obj (G.obj A)) (y : A ⟶ B) (z : B ⟶ C)
    [hx : IsIso x] [IsIso y] [IsIso z] : IsIso (x ≫ F.map (G.map (y ≫ z))) := by
  infer_instance

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

/-- The Künneth map to the point `Ra_! K ⊠ 𝔻_s (Ra_! K) ⟶ R(a × a)_* (K ⊠ 𝔻_X K)` is an
isomorphism. -/
instance isIso_kunnethPushforwardMap : IsIso (kunnethPushforwardMap a K) := by
  have h₃ := isIso_kunnethMapOfSquares_pullbackMap Λ (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))) a a a
    a (Category.comp_id a) (Category.comp_id a) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) K ((verdierDual Λ a).obj (op K))
  have := isIso_projectionMap_of_finite Λ a
  have h₂ : IsIso (verdierDualExchangeMap a K) := by
    rw [verdierDualExchangeMap]
    exact isIso_comp_map_map _ _ _ _ _
      (hx := Iso.isIso_hom (((derivedHomRightDerivedLowerShriekIsoOfFinite Λ a).app
        (op K)).symm.app _))
  rw [kunnethPushforwardMap]
  exact isIso_bifunctor_map_comp _ _ _ _ (hk := h₃)

variable (a K) in
/-- The *exceptional pushforward map* `R(a × a)_* Rp₁^! K ⟶ Rπ₁^! Ra_! K`: the transpose along
`Rπ₁_! ⊣ Rπ₁^!` of
`Rπ₁_! R(a × a)_* Rp₁^! K ≅ Rπ₁_! R(a × a)_! Rp₁^! K ≅ Ra_! Rp₁_! Rp₁^! K ⟶ Ra_! K`, the
identification `R(a × a)_! ≅ R(a × a)_*`, the composition isomorphisms through
`(a × a) ≫ π₁ = p₁ ≫ a` and the counit of `Rp₁_! ⊣ Rp₁^!`. -/
noncomputable def exceptionalPushforwardMap :
    (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).obj ((R(pullback.fst a a)^![Λ]).obj K) ⟶
      (R(pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^![Λ]).obj
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) :=
  (rightDerivedUpperShriekAdjunction Λ
      (pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))).homEquiv _ _
    ((R(pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
          (prodMapStructure a)).inv.app _) ≫
      (rightDerivedLowerShriekCompIso Λ (prodMapStructure a)
        (pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))).inv.app _ ≫
      (rightDerivedLowerShriekCongrIso Λ (pullback.lift_fst _ _ _)).hom.app _ ≫
      (rightDerivedLowerShriekCompIso Λ (pullback.fst a a) a).hom.app _ ≫
      (R(a)_![ModuleCat.{u + 1} Λ]).map
        ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).counit.app K))

variable (a K) in
/-- The base change counit `L(a × a)^* Lπ₂^* Ra_! K ≅ L(a × a)^* Lπ₂^* Ra_* K ⟶ Lp₂^* K`, through
`(a × a) ≫ π₂ = p₂ ≫ a`. -/
noncomputable def sndBaseChangeCounit :
    (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).obj
        ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ⟶
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K :=
  (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).map
      ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) a).hom.app K)) ≫
    tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMapStructure a) (pullback.snd a a)
      (pullback.snd _ _) a (pullback.lift_snd _ _ _) K

variable (a K) in
/-- The *pushforward map of internal homs*
`R(a × a)_* RHom(Lp₂^* K, Rp₁^! K) ⟶ RHom(Lπ₂^* Ra_! K, Rπ₁^! Ra_! K)`, the tensor–internal-hom
transpose of the pairing
```
Lπ₂^* Ra_! K ⊗ R(a × a)_* H ⟶ R(a × a)_* (L(a × a)^* Lπ₂^* Ra_! K ⊗ H) ⟶ R(a × a)_* (Lp₂^* K ⊗ H)
  ⟶ R(a × a)_* Rp₁^! K ⟶ Rπ₁^! Ra_! K
```
(`CategoryTheory.Adjunction.pushforwardPairing`) of the tensor comparison, the base change counit
`L(a × a)^* Lπ₂^* Ra_! K ⟶ Lp₂^* K`, the evaluation of `H = RHom(Lp₂^* K, Rp₁^! K)` and the
exceptional pushforward map. -/
noncomputable def derivedHomPushforwardMap :
    (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).obj
        ((RHom(pullback a a)[ModuleCat.{u + 1} Λ].obj
          (op ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K))).obj
            ((R(pullback.fst a a)^![Λ]).obj K)) ⟶
      (RHom(pullback (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))[ModuleCat.{u + 1} Λ].obj
          (op ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))).obj
        ((R(pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^![Λ]).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) :=
  (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) _).homEquiv _ _
    (Adjunction.pushforwardPairing
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a))
      (derivedTensor (ModuleCat.{u + 1} Λ) _) (derivedTensor (ModuleCat.{u + 1} Λ) _)
      (fun X Y ↦ (leftDerivedUpperStarTensorIso (ModuleCat.{u + 1} Λ) (prodMapStructure a) X Y).hom)
      (sndBaseChangeCounit a K)
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K))
      (exceptionalPushforwardMap a K))

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable (a K) in
/-- **The Künneth–Verdier pairings and proper pushforward to the point**: the Künneth–Verdier
pairing `Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ Rp₁^! K` of `X`, read through the transpose
`L(a × a)^* (Ra_! K ⊠ 𝔻_s Ra_! K) ⟶ K ⊠ 𝔻_X K` of the Künneth map to the point and the base
change counit `L(a × a)^* Lπ₂^* Ra_! K ⟶ Lp₂^* K`, transposed along
`L(a × a)^* ⊣ R(a × a)_*` and followed by the exceptional pushforward map
`R(a × a)_* Rp₁^! K ⟶ Rπ₁^! Ra_! K`, is the Künneth–Verdier pairing of the point for `Ra_! K`. -/
theorem homEquiv_kunnethVerdierPairing_comp_exceptionalPushforwardMap :
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMapStructure a)).homEquiv _ _
        (((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) (prodMapStructure a)).app
            _).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).map
            (sndBaseChangeCounit a K)).app _ ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) (pullback a a)).obj _).map
            (((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
              (prodMapStructure a)).homEquiv _ _).symm (kunnethPushforwardMap a K)) ≫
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
          (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv) ≫
        exceptionalPushforwardMap a K =
      (α_ ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
        ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
          ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
            (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).inv ≫
        (β_ ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))).hom ▷
          (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
              (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
        (α_ ((L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
          ((L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj
              (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))))).hom ≫
        (L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
          μ (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ]))
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)
            ((verdierDual Λ (𝟙 (Spec (.of Ω)))).obj (op ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) ≫
        (L((pullback.fst (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).obj
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ◁
          (L((pullback.snd (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω))))^*[ModuleCat.{u + 1} Λ])).map
            (verdierDualEvaluation Λ (𝟙 (Spec (.of Ω))) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ≫
        (rightDerivedUpperShriekPullbackFstIso Λ (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)).inv := by
  sorry

variable (a K) in
/-- **The Künneth–Verdier isomorphism and proper pushforward to the point**: the Künneth map to
the point, followed by `R(a × a)_*` of the Künneth–Verdier isomorphism
`K ⊠ 𝔻_X K ≅ RHom(Lp₂^* K, Rp₁^! K)` of `X` and the pushforward map of internal homs, is the
Künneth–Verdier isomorphism of the point for `Ra_! K`. -/
theorem kunnethPushforwardMap_comp_derivedHomPushforwardMap
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) :
    kunnethPushforwardMap a K ≫
        (R((prodMapStructure a)_*[ModuleCat.{u + 1} Λ])).map (kunnethVerdierIso Λ a a hK hK).hom ≫
        derivedHomPushforwardMap a K =
      (kunnethVerdierIso Λ (𝟙 (Spec (.of Ω))) (𝟙 (Spec (.of Ω)))
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)).hom := by
  rw [derivedHomPushforwardMap]
  exact Adjunction.comp_map_comp_homEquiv_pushforwardPairing _ _ _ _
    (fun X _ _ f ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ X f) _ _ _ _ _ _ _ _ _
    (whiskerLeft_kunnethVerdierIso_hom_comp_counit a a hK hK)
    (whiskerLeft_kunnethVerdierIso_hom_comp_counit _ _ _ _)
    (homEquiv_kunnethVerdierPairing_comp_exceptionalPushforwardMap a K)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
