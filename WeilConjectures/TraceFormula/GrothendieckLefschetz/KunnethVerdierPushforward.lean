/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.PushforwardPairing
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

The Künneth–Verdier isomorphisms of `X` and of the point are compatible with these maps
(`CohomologicalCorrespondence.kunnethPushforwardMap_comp_derivedHomPushforwardMap`, in
`WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethVerdierPairingPushforward`).

## Implementation details

The proof that `ρ` is an isomorphism goes through abstract lemmas over arbitrary categories, to
which the invertible factors of `ρ` are passed explicitly: instance search does not find the
invertibility of the images of the factors under the derived functors.

The pushforward map of internal homs is built from the generic construction
`CategoryTheory.Adjunction.pushforwardPairing`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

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

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
