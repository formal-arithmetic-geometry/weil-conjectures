/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.EvaluationPushforward
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierPairing
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.RelativeMap
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Comparison

/-!
# Kernels on `X ×_s X` read through the Künneth–Verdier pairing

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a`,
`P = X ×_s X` with projections `p₁, p₂` and `K ∈ D(X, Λ)`. A morphism `f : Z ⟶ K ⊠ 𝔻_X K` is
read through the Künneth–Verdier pairing `Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ Rp₁^! K` and the adjunction
`Rp₁_! ⊣ Rp₁^!` as a morphism `Rp₁_! (Lp₂^* K ⊗ Z) ⟶ K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pairingTranspose`).

For `Z = Lq^* Λ`, `q = a × a`, the source is identified with `La^* Ra_! K` by proper base change
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pairingIdent`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

variable {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω)) [IsProper a]
  (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

variable [HasInvertibleExponent Λ (Spec (.of Ω))]

variable {a K} in
/-- A morphism `f : Z ⟶ K ⊠ 𝔻_X K` read through the Künneth–Verdier isomorphism
`κ : K ⊠ 𝔻_X K ≅ RHom(Lp₂^* K, Rp₁^! K)` and the adjunctions `Lp₂^* K ⊗ - ⊣ RHom(Lp₂^* K, -)` and
`Rp₁_! ⊣ Rp₁^!`, as a morphism `Rp₁_! (Lp₂^* K ⊗ Z) ⟶ K`. -/
noncomputable def pairingTranspose (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗ Z) ⟶ K :=
  ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
    (((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)).homEquiv _ _).symm
        (f ≫ (kunnethVerdierIso Λ a a hK hK).hom))

/-- The identification `Rp₁_! (Lp₂^* K ⊗ Lq^* Λ) ≅ Rp₁_! Lp₂^* K ≅ La^* Ra_! K` of the source of
`pairingTranspose` for `Z = Lq^* Λ`, by `Lq^* Λ ≅ Λ`, the right unitor and proper base change. -/
noncomputable def pairingIdent :
    (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ⊗
          (L((prodMapStructure a)^*[ModuleCat.{u + 1} Λ])).obj (𝟙_ _)) ≅
      (L((a)^*[ModuleCat.{u + 1} Λ])).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) :=
  (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ]).mapIso
      (whiskerLeftIso ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
        (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) (prodMapStructure a)) ≪≫ ρ_ _) ≪≫
    (rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a a).flip K).symm

omit [Finite Λ] [IsProper a] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The transpose along `A ⊗ - ⊣ G` of `f ≫ κ.hom` is `A ◁ f ≫ P`, for a pairing `P` with
`A ◁ κ.inv ≫ P` the counit. -/
private lemma homEquiv_symm_comp_hom_eq {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A : 𝒞}
    {G : 𝒞 ⥤ 𝒞} (adj : tensorLeft A ⊣ G)
    {E B Z : 𝒞} (f : Z ⟶ E) (κ : E ≅ G.obj B) (P : A ⊗ E ⟶ B)
    (hp : A ◁ κ.inv ≫ P = adj.counit.app B) :
    (adj.homEquiv Z B).symm (f ≫ κ.hom) = A ◁ f ≫ P := by
  rw [Adjunction.homEquiv_counit, ← hp]
  change A ◁ (f ≫ κ.hom) ≫ A ◁ κ.inv ≫ P = A ◁ f ≫ P
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {a K} in
/-- A morphism into `K ⊠ 𝔻_X K` is determined by its transpose `pairingTranspose`. -/
lemma pairingTranspose_injective (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {f g : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))}
    (h : pairingTranspose hK f = pairingTranspose hK g) : f = g := by
  have h' := ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)).homEquiv _ _).symm.injective
    (((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm.injective h)
  simpa using h'

variable {a K} in
/-- `pairingTranspose` is the transpose along `Rp₁_! ⊣ Rp₁^!` of the Künneth–Verdier pairing
`Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ Lp₁^* K ⊗ Lp₂^* ω_X ≅ Rp₁^! K`. -/
lemma pairingTranspose_eq (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K)
    {Z : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    pairingTranspose hK f =
      ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a a)).homEquiv _ _).symm
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁ f ≫
    ((α_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K)))).inv ≫
          (β_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)).hom ▷
            (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K)) ≫
          (α_ ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj K)
            ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ a).obj (op K)))).hom ≫
          (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
            Functor.LaxMonoidal.μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) K
              ((verdierDual Λ a).obj (op K)) ≫
          (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj K ◁
            (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ a K) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ a a K).inv)) := by
  rw [pairingTranspose]
  congr 1
  exact homEquiv_symm_comp_hom_eq (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) _) f
    (kunnethVerdierIso Λ a a hK hK) _ (kunnethVerdierIso_inv_pairing a a hK hK)

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
