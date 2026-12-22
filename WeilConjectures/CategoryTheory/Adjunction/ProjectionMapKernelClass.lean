/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMap
public import WeilConjectures.CategoryTheory.Monoidal.KernelAdjunctionClass

/-!
# The kernel of a class through a right adjoint projection map

Let `Δ ⊣ Δ'` be an adjunction with `Δ` monoidal and `c : Δ' 𝟙 ⟶ K` a class. If the right adjoint
projection map of a comparison `φ` of the tensor products is, at the unit, the monoidal
projection map, then the kernel `CategoryTheory.Adjunction.kernelOfClass` of `c` is the left
unitor, followed by the inverse of the right adjoint projection map of `φ` and `c ⊗ 1`
(`CategoryTheory.Adjunction.kernelOfClass_app_eq_rightAdjointProjectionMap`). This is the form
in which `CategoryTheory.Adjunction.map_unitorProjectionInv_comp_whisker_comp_mateEquiv` computes
the transport of the kernel.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open MonoidalCategory

variable {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D] [MonoidalCategory E]
  {Δ : E ⥤ D} [Δ.Monoidal] {Δ' : D ⥤ E} (adjΔ : Δ ⊣ Δ') {K : E} (c : Δ'.obj (𝟙_ D) ⟶ K)
  [∀ Y, IsIso (adjΔ.monoidalProjection (𝟙_ D) Y)]

/-- The kernel of a class `c` is `Δ' Δ Y ≅ Δ' (𝟙 ⊗ Δ Y) ≅ Δ' 𝟙 ⊗ Y ⟶ K ⊗ Y`, the inverse being
that of the right adjoint projection map of any comparison `φ` whose right adjoint projection
map at the unit is the monoidal projection map. -/
lemma kernelOfClass_app_eq_rightAdjointProjectionMap
    (φ : (Functor.postcompose₂.obj Δ).obj (curriedTensor E) ⟶
      (((Functor.whiskeringLeft₂ D).obj Δ).obj Δ).obj (curriedTensor D))
    (hφ : ∀ Y, ((adjΔ.rightAdjointProjectionMap φ).app (𝟙_ D)).app Y =
      adjΔ.monoidalProjection (𝟙_ D) Y)
    (Y : E) [IsIso (((adjΔ.rightAdjointProjectionMap φ).app (𝟙_ D)).app Y)] :
    (kernelOfClass adjΔ c).app Y =
      Δ'.map ((leftUnitorNatIso D).inv.app (Δ.obj Y)) ≫
        inv (((adjΔ.rightAdjointProjectionMap φ).app (𝟙_ D)).app Y) ≫
        ((curriedTensor E).map c).app Y := by
  simp only [kernelOfClass_app, hφ]
  rfl

end CategoryTheory.Adjunction
