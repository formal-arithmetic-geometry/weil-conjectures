/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.Biduality.Integral
public import WeilConjectures.PoincareDuality.ProjectionFormula

/-!
# The integral purity map `Lf^* K ⊗ᴸ Rf^! 𝒪_E ⟶ Rf^! K`

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` and `f : X ⟶ Y` a morphism of separated
`k`-schemes of finite type. This file defines, on bounded constructible `𝒪_E`-complexes, the
*purity map* (or tensor map)
```
γ_{f,K} : Lf^* K ⊗ᴸ Rf^! 𝒪_{E,Y} ⟶ Rf^! K
```
(`ProEtale.CondensedRing.PadicIntegersRingObj.upperShriekUnitTensorMap`), in exactly the shape of
its `ℚ̄_ℓ`-analogue `ProEtale.CondensedRing.upperShriekUnitTensorMap`.

## Implementation details

`γ_{f,K}` is the adjunct under `Rf_! ⊣ Rf^!` of
```
Rf_! (Lf^* K ⊗ Rf^! 𝒪_E) ≅ Rf_! (Rf^! 𝒪_E ⊗ Lf^* K) ≅ Rf_! Rf^! 𝒪_E ⊗ K --ε ⊗ 1--> 𝒪_E ⊗ K ≅ K,
```
built from the Koszul braiding of `Dᵇc(X)⟦𝒪̲_E⟧`
(`ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleBraiding`, used as a local
instance), the inverse of the projection formula, the counit of `Rf_! ⊣ Rf^!` and the left unitor.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

attribute [local instance] boundedConstructibleBraiding

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The *purity map* `γ_{f,K} : Lf^* K ⊗ Rf^! 𝒪_E ⟶ Rf^! K` of a morphism `f : X ⟶ Y` on bounded
constructible `𝒪_E`-complexes: the exceptional adjoint of
```
Rf_! (Lf^* K ⊗ Rf^! 𝒪_E) ≅ Rf_! (Rf^! 𝒪_E ⊗ Lf^* K) ≅ Rf_! Rf^! 𝒪_E ⊗ K --ε ⊗ 1--> 𝒪_E ⊗ K ≅ K,
```
built from the tensor symmetry, the inverse of the projection formula for `f` and the counit of
`Rf_! ⊣ Rf^!`. -/
noncomputable def upperShriekUnitTensorMap (f : X ⟶ Y)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj K ⊗
        (boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _) ⟶
      (boundedConstructibleUpperShriek ℓ E f).obj K :=
  (boundedConstructibleUpperShriekAdjunction ℓ E f).homEquiv _ _
    ((boundedConstructibleLowerShriek ℓ E f).map (β_ _ _).hom ≫
      inv (((boundedConstructibleExceptionalProjection ℓ E f).app
        ((boundedConstructibleUpperShriek ℓ E f).obj (𝟙_ _))).app K) ≫
      ((boundedConstructibleUpperShriekAdjunction ℓ E f).counit.app (𝟙_ _) ▷ K) ≫ (λ_ K).hom)

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
