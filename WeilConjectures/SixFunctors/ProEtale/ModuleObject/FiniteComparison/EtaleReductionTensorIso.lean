/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.Biduality.EtaleReadingHom
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReduction

/-!
# The canonical tensor isomorphism of the reduction modulo `ℓⁿ` read on the étale site

Write `ρ_X = Rν_* ∘ Φ` for the étale reading of condensed `𝒪_E ⧸ ℓⁿ`-module objects
(`ProEtale.CondensedRing.ambientEtaleReading`) and `Ψ = Φ⁻¹ ∘ ν^*` for its left adjoint. As `Ψ`
commutes with the tensor products, its right adjoint `ρ_X` is lax monoidal: transposing
`Ψ (ρ A ⊗ ρ B) ≅ Ψ ρ A ⊗ Ψ ρ B ⟶ A ⊗ B` gives maps `ρ A ⊗ ρ B ⟶ ρ (A ⊗ B)`, natural in `A` and
`B` (`ProEtale.CondensedRing.ambientEtaleReadingTensorMap`). They are isomorphisms when the
counits at `A` and `B` are, e.g. for bounded constructible `A` and `B`, and `ρ A ⊗ ρ B` is
bounded below, the unit of `ν^* ⊣ Rν_*` being invertible on `D⁺(X_ét)`.

For the reduction modulo `ℓⁿ` read on the étale site,
`etaleReduction = ρ_X ∘ ι ∘ red`, this gives the canonical isomorphism
```
(K ⊗ᴸ M)_{𝒪_E ⧸ ℓⁿ} ≅ K_{𝒪_E ⧸ ℓⁿ} ⊗ᴸ M_{𝒪_E ⧸ ℓⁿ}
```
(`ProEtale.CondensedRing.etaleReductionTensorIso`), natural in `K` and `M`: the reduction of
condensed coefficients commutes with `⊗ᴸ`
(`ProEtale.CondensedRing.boundedConstructibleIntegersModPowReductionTensorIso`), followed by the
inverse of the comparison map of `ρ_X`.

## Main definitions

- `CategoryTheory.Adjunction.isIso_tensorTranspose`: the transposed tensor maps of a right
  adjoint are invertible when the relevant counits and unit are.
- `ProEtale.CondensedRing.ambientEtaleReadingTensorMap`: `ρ A ⊗ ρ B ⟶ ρ (A ⊗ B)`.
- `ProEtale.CondensedRing.etaleReductionTensorIso`: the canonical tensor isomorphism of
  `etaleReduction`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) (δ : L.TensorIso)

/-- `tensorTranspose` is the unit at `G A ⊗ G X` followed by the image under `G` of `δ` and of
the counits. -/
lemma tensorTranspose_eq (A X : D) :
    adj.tensorTranspose δ A X = adj.unit.app (G.obj A ⊗ G.obj X) ≫
      G.map ((δ.iso _ _).hom ≫ (adj.counit.app A ⊗ₘ adj.counit.app X)) :=
  adj.homEquiv_unit _ _ _

/-- The map `G A ⊗ G X ⟶ G (A ⊗ X)` transposed from a tensor isomorphism of `L` is invertible
when the counits at `A` and `X` and the unit at `G A ⊗ G X` are. -/
lemma isIso_tensorTranspose (A X : D) [IsIso (adj.counit.app A)] [IsIso (adj.counit.app X)]
    [IsIso (adj.unit.app (G.obj A ⊗ G.obj X))] : IsIso (adj.tensorTranspose δ A X) := by
  rw [tensorTranspose_eq]
  infer_instance

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)

section Ambient

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

/-- **The lax tensor structure of the étale reading** `ρ_X = Rν_* ∘ Φ`:
`ρ A ⊗ ρ B ⟶ ρ (A ⊗ B)`, the transpose along `Φ⁻¹ ∘ ν^* ⊣ ρ_X` of
`Φ⁻¹ ν^* (ρ A ⊗ ρ B) ≅ Φ⁻¹ ν^* ρ A ⊗ Φ⁻¹ ν^* ρ B ⟶ A ⊗ B`. -/
noncomputable def ambientEtaleReadingTensorMap
    (A B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left))) :
    (ambientEtaleReading ℓ E n X).obj A ⊗ (ambientEtaleReading ℓ E n X).obj B ⟶
      (ambientEtaleReading ℓ E n X).obj (A ⊗ B) :=
  (ambientEtaleReadingAdjunction ℓ E n X).tensorTranspose
    (ambientEtaleReadingLeftAdjointTensorIso ℓ E n X) A B

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- Naturality of `ambientEtaleReadingTensorMap` in the first variable. -/
@[reassoc]
lemma ambientEtaleReadingTensorMap_natural_left
    {A A' : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left))} (f : A ⟶ A')
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left))) :
    (ambientEtaleReading ℓ E n X).map f ▷ (ambientEtaleReading ℓ E n X).obj B ≫
        ambientEtaleReadingTensorMap ℓ E n X A' B =
      ambientEtaleReadingTensorMap ℓ E n X A B ≫ (ambientEtaleReading ℓ E n X).map (f ▷ B) :=
  Adjunction.tensorTranspose_natural_left _ _ f B

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- Naturality of `ambientEtaleReadingTensorMap` in the second variable. -/
@[reassoc]
lemma ambientEtaleReadingTensorMap_natural_right
    (A : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left)))
    {B B' : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X.left))} (g : B ⟶ B') :
    (ambientEtaleReading ℓ E n X).obj A ◁ (ambientEtaleReading ℓ E n X).map g ≫
        ambientEtaleReadingTensorMap ℓ E n X A B' =
      ambientEtaleReadingTensorMap ℓ E n X A B ≫ (ambientEtaleReading ℓ E n X).map (A ◁ g) :=
  Adjunction.tensorTranspose_natural_right _ _ A g

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- The unit of `Φ⁻¹ ∘ ν^* ⊣ ρ_X` is invertible on bounded below complexes. -/
lemma isIso_ambientEtaleReadingAdjunction_unit_app
    (M : DerivedCategory (Sheaf X.left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))))
    (hM : DerivedCategory.TStructure.t.plus M) :
    IsIso ((ambientEtaleReadingAdjunction ℓ E n X).unit.app M) := by
  have := isIso_derivedComparisonAdjunction_unit_app
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) X.left M hM
  rw [ambientEtaleReadingAdjunction, Adjunction.comp_unit_app]
  infer_instance

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- **The étale reading commutes with the tensor product** of bounded constructible complexes
`A` and `B` such that `ρ A ⊗ ρ B` is bounded below: the comparison map
`ρ A ⊗ ρ B ⟶ ρ (A ⊗ B)` is an isomorphism. -/
lemma isIso_ambientEtaleReadingTensorMap
    (A B : Dᵇc(X.left)⟦Profinite.integersModPowRingObj ℓ E n⟧)
    (h : DerivedCategory.TStructure.t.plus
      ((finiteEtaleReading ℓ E n X).obj A ⊗ (finiteEtaleReading ℓ E n X).obj B)) :
    IsIso (ambientEtaleReadingTensorMap ℓ E n X A.obj B.obj) := by
  have := isIso_ambientEtaleReadingAdjunction_counit_app ℓ E n X A
  have := isIso_ambientEtaleReadingAdjunction_counit_app ℓ E n X B
  have := isIso_ambientEtaleReadingAdjunction_unit_app ℓ E n X
    ((ambientEtaleReading ℓ E n X).obj A.obj ⊗ (ambientEtaleReading ℓ E n X).obj B.obj) h
  exact Adjunction.isIso_tensorTranspose _ _ _ _

end Ambient

section Reduction

variable {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom]

omit [Fact (ringChar k ≠ ℓ)] in
/-- Naturality of `boundedConstructibleIntegersModPowReductionTensorIso` in the first
variable. -/
@[reassoc]
lemma boundedConstructibleIntegersModPowReductionTensorIso_hom_natural_left
    {K K' : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (f : K ⟶ K')
    (M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructible _).ι.map
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map (f ▷ M)) ≫
      (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n K' M).hom =
    (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n K M).hom ≫
      (boundedConstructible _).ι.map
          ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map f) ▷
        (boundedConstructible _).ι.obj
          ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj M) := by
  letI := Mod.extendScalarsMonoidal (integersModPowReduction Y.left ℓ E n)
  have h₁ :=
    (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).hom.naturality (f ▷ M)
  have h₂ := NatTrans.congr_app ((Mod.extendScalars
      (integersModPowReduction Y.left ℓ E n)).leftDerivedTensorComparison.naturality f.hom) M.obj
  have h₃ := (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).inv.naturality f
  dsimp at h₁ h₂ h₃ ⊢
  simp only [boundedConstructibleIntegersModPowReductionTensorIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, tensorIso_inv, Category.assoc]
  rw [reassoc_of% h₁, asIso_hom, reassoc_of% h₂]
  congr 2
  simp only [Iso.app_inv, ← tensorHom_id, tensorHom_comp_tensorHom, h₃, Category.id_comp]
  erw [Category.comp_id]

omit [Fact (ringChar k ≠ ℓ)] in
/-- Naturality of `boundedConstructibleIntegersModPowReductionTensorIso` in the second
variable. -/
@[reassoc]
lemma boundedConstructibleIntegersModPowReductionTensorIso_hom_natural_right
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    {M M' : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧} (g : M ⟶ M') :
    (boundedConstructible _).ι.map
        ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map (K ◁ g)) ≫
      (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n K M').hom =
    (boundedConstructibleIntegersModPowReductionTensorIso ℓ E n K M).hom ≫
      (boundedConstructible _).ι.obj
          ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K) ◁
        (boundedConstructible _).ι.map
          ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).map g) := by
  letI := Mod.extendScalarsMonoidal (integersModPowReduction Y.left ℓ E n)
  have h₁ :=
    (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).hom.naturality (K ◁ g)
  have h₂ := ((Mod.extendScalars
      (integersModPowReduction Y.left ℓ E n)).leftDerivedTensorComparison.app K.obj).naturality
    g.hom
  have h₃ := (boundedConstructibleIntegersModPowReductionCompatibility Y.left ℓ E n).inv.naturality g
  dsimp at h₁ h₂ h₃ ⊢
  simp only [boundedConstructibleIntegersModPowReductionTensorIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, tensorIso_inv, Category.assoc]
  rw [reassoc_of% h₁, asIso_hom, reassoc_of% h₂]
  congr 2
  simp only [Iso.app_inv, ← id_tensorHom, tensorHom_comp_tensorHom, h₃, Category.id_comp]
  erw [Category.comp_id]

end Reduction

end AlgebraicGeometry.ProEtale.CondensedRing
