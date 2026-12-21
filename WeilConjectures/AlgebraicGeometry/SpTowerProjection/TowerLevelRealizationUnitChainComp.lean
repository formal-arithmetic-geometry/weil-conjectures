/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitChain

/-!
# The unitor chain map after the identification of the realized unit

Precomposing `realizationUnitorChain` with `realizationTensorUnitChainIso ⊗ 1` gives the total
tensor comparison of the realization followed by the realization of the left unitor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme SpTowerShriek SpTowerClasses SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

/-- Precomposing `realizationUnitorChain` with `realizationTensorUnitChainIso ⊗ 1` gives the total
tensor comparison of the realization followed by the realization of the left unitor. -/
theorem totalTensor_map_comp_realizationUnitorChain (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)]
    (P : CochainComplex (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ) :
    (WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
        (B l E T n)).map (Prod.mkHom (realizationTensorUnitChainIso l E T n).hom (𝟙 _)) ≫
      realizationUnitorChain l E T n P =
    (realizationTotalTensorIso T (R l E n)).hom.app (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ), P) ≫
      ((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex (.up ℤ)).map
        (λ_ P).hom :=
  totalTensor_map_comp_realizationUnitorChainOf T (R l E n) _ _ P
end AlgebraicGeometry.ProEtale.SpTowerProjection
