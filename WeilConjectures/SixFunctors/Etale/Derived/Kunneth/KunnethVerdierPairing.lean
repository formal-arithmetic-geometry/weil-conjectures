/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalIhomPairing
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.Tactic.ExactByKernel

/-!
# The Künneth–Verdier isomorphism as a transpose

Let `k` be a field, `Λ` a finite ring of exponent invertible in `k`, `X`, `Y` separated
`k`-schemes of finite type with structure morphisms `a`, `b` and projections `p₁`, `p₂` of
`X ×_k Y`, `M ∈ Dctf(X, Λ)` and `N ∈ Dctf(Y, Λ)`. The inverse of the Künneth–Verdier isomorphism
`κ : M ⊠ 𝔻_Y N ≅ RHom(Lp₂^* N, Rp₁^! M)` followed by the pairing
```
Lp₂^* N ⊗ (Lp₁^* M ⊗ Lp₂^* 𝔻_Y N) ≅ Lp₁^* M ⊗ Lp₂^* (N ⊗ 𝔻_Y N) ⟶ Lp₁^* M ⊗ Lp₂^* ω_Y ≅ Rp₁^! M
```
of the evaluation and the exceptional Künneth isomorphism is the evaluation of
`RHom(Lp₂^* N, Rp₁^! M)`
(`AlgebraicGeometry.Etale.whiskerLeft_kunnethVerdierIso_inv_comp_pairing`); equivalently, `κ` is
the tensor–internal-hom transpose of the pairing.

## Implementation details

The statement is deduced from an abstract form over monoidal closed categories
(`CategoryTheory.MonoidalClosed.whiskerLeft_inv_comp_pairing_heq_counit`), in which the internal
hom, the tensor product, the Verdier dual, the evaluation and the tensor–hom adjunction are
variables, instantiated without definitional unfolding.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {k : Type u} [Field k]
  {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))

/-- `externalProductMapIso_derivedHomUnitIso_hom`, as an equality of morphisms with a fixed
spelling of the target. -/
lemma externalProductMapIso_derivedHomUnitIso_heq [HasCompactification b]
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq (externalProductMapIso (ModuleCat.{u + 1} Λ) a b
      ((derivedHomUnitIso Λ X).app M).symm (Iso.refl ((verdierDual Λ b).obj (op N)))).hom
    ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).map (MonoidalClosed.unitNatIso.hom.app M) ▷
      (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N))) := by
  exact_by_kernel heq_of_eq (externalProductMapIso_derivedHomUnitIso_hom a b M
    ((verdierDual Λ b).obj (op N)))

/-- `derivedHom_map_externalProductUnitLeftIso_hom`, as a heterogeneous equality. -/
lemma derivedHom_map_externalProductUnitLeftIso_heq [HasCompactification b]
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq ((((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).mapIso
        (externalProductUnitLeftIso Λ a b N).symm.op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).hom)
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).map
        (CategoryTheory.unitExternalMap (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ]))
          (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) N).op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))) := by
  exact_by_kernel heq_of_eq (derivedHom_map_externalProductUnitLeftIso_hom a b N
    ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
      (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b)))

variable [HasInvertibleExponent Λ (Spec (.of k))] [LocallyOfFiniteType a] [QuasiCompact a]
  [HasCompactification b] [QuasiCompact b] [HasCompactification (pullback.fst a b)]

/-- `RHom(1, α⁻¹)` is `ihom` applied to `α⁻¹`. -/
lemma derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq
    (M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj
        (op ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))).mapIso
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom
    ((ihom ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)).map
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv) := by
  exact_by_kernel HEq.refl (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj
    (op ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))).mapIso
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom

variable [IsSeparated a] [IsSeparated b] [LocallyOfFiniteType b]

omit [HasCompactification (pullback.fst a b)] in
/-- The external Hom isomorphism of `κ` is the external internal-hom map. -/
lemma externalHomIso_heq
    {M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    HEq (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
      (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b (constructibleFiniteTor_unit Λ))).hom
      (MonoidalClosed.externalIhomMap (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ]))
        (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) (𝟙_ _) M N (dualizingComplex Λ b)) := by
  exact_by_kernel HEq.refl (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
    (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b (constructibleFiniteTor_unit Λ))).hom

/-- The Künneth–Verdier isomorphism, as the composite of its four factors. -/
lemma kunnethVerdierIso_hom_eq
    {M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    (kunnethVerdierIso Λ a b hM hN).hom =
      (externalProductMapIso (ModuleCat.{u + 1} Λ) a b
        ((derivedHomUnitIso Λ X).app M).symm (Iso.refl ((verdierDual Λ b).obj (op N)))).hom ≫
      (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
        (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b
          (constructibleFiniteTor_unit Λ))).hom ≫
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).mapIso
        (externalProductUnitLeftIso Λ a b N).symm.op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).hom ≫
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj
        (op ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))).mapIso
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom := by
  exact_by_kernel Eq.refl (kunnethVerdierIso Λ a b hM hN).hom

/-- **The Künneth–Verdier isomorphism as a transpose**: the inverse of the Künneth–Verdier
isomorphism `κ : M ⊠ 𝔻_Y N ≅ RHom(Lp₂^* N, Rp₁^! M)` followed by the Künneth–Verdier pairing
`Lp₂^* N ⊗ (Lp₁^* M ⊗ Lp₂^* 𝔻_Y N) ⟶ Lp₁^* M ⊗ Lp₂^* ω_Y ≅ Rp₁^! M` is the evaluation of
`RHom(Lp₂^* N, Rp₁^! M)`. -/
theorem whiskerLeft_kunnethVerdierIso_inv_comp_pairing
    {M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N ◁ (kunnethVerdierIso Λ a b hM hN).inv ≫
      (α_ ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)
          ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N)))).inv ≫
        (β_ ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)).hom ▷
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N)) ≫
        (α_ ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)
          ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)
          ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N)))).hom ≫
        (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
          μ (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) N ((verdierDual Λ b).obj (op N)) ≫
        (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
          (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ b N) ≫
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv =
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
        ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)).counit.app
          ((R(pullback.fst a b)^![Λ]).obj M) := by
  exact_by_kernel eq_of_heq <| MonoidalClosed.whiskerLeft_inv_comp_pairing_heq_counit
    (hβ := _root_.DerivedCategory.braidedCategory' _)
    (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])) (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ]))
    (RHom(pullback a b)[ModuleCat.{u + 1} Λ])
    (derivedTensor (ModuleCat.{u + 1} Λ) (pullback a b)) rfl rfl
    M N (dualizingComplex Λ b) ((verdierDual Λ b).obj (op N)) (verdierDual_obj_eq b N)
    (verdierDualEvaluation Λ b N)
    (verdierDualEvaluation_heq b N) (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv
    (kunnethVerdierIso Λ a b hM hN)
    (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
      ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))
    (derivedTensorHomAdjunction_heq _)
    (externalProductMapIso (ModuleCat.{u + 1} Λ) a b ((derivedHomUnitIso Λ X).app M).symm
      (Iso.refl ((verdierDual Λ b).obj (op N)))).hom
    (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
      (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b (constructibleFiniteTor_unit Λ))).hom
    (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).mapIso
      (externalProductUnitLeftIso Λ a b N).symm.op).app
        ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
          (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).hom
    (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj
      (op ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N))).mapIso
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom
    (kunnethVerdierIso_hom_eq a b hM hN) (externalProductMapIso_derivedHomUnitIso_heq a b M N)
    (externalHomIso_heq a b hM hN)
    (derivedHom_map_externalProductUnitLeftIso_heq a b M N)
    (derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq a b M N)

/-- **The Künneth–Verdier isomorphism is the transpose of the Künneth–Verdier pairing**:
`Lp₂^* N ⊗ κ` followed by the evaluation of `RHom(Lp₂^* N, Rp₁^! M)` is the pairing
`Lp₂^* N ⊗ (Lp₁^* M ⊗ Lp₂^* 𝔻_Y N) ⟶ Lp₁^* M ⊗ Lp₂^* ω_Y ≅ Rp₁^! M`. -/
theorem whiskerLeft_kunnethVerdierIso_hom_comp_counit
    {M : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {N : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N ◁ (kunnethVerdierIso Λ a b hM hN).hom ≫
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ)
        ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)).counit.app
          ((R(pullback.fst a b)^![Λ]).obj M) =
      (α_ ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)
          ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N)))).inv ≫
        (β_ ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)).hom ▷
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N)) ≫
        (α_ ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)
          ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N)
          ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N)))).hom ≫
        (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
          μ (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) N ((verdierDual Λ b).obj (op N)) ≫
        (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
          (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ b N) ≫
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv := by
  rw [← whiskerLeft_kunnethVerdierIso_inv_comp_pairing a b hM hN, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end AlgebraicGeometry.Etale
