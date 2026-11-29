/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.Free
public import WeilConjectures.CategoryTheory.ModuleObjects.SMulNatTrans

/-!
# Multiplication by a global section on free module objects

The multiplication by a global section `s : 𝟙 ⟶ R` on the free module object `Rⁿ` is the
biproduct of the multiplications by `s` on the summands `R`
(`CategoryTheory.Mod.smulNatTrans_app_finiteFree`).
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
  [BraidedCategory C] (R : C) [MonObj R] [IsCommMonObj R]

/-- Multiplication by a global section on the free module object `Rⁿ` is the biproduct of the
multiplications on the summands. -/
lemma smulNatTrans_app_finiteFree (s : 𝟙_ C ⟶ R) (n : ℕ) :
    (smulNatTrans s).app (finiteFree R n) =
      biproduct.map (f := fun _ : Fin n ↦ regular R) (g := fun _ ↦ regular R)
        fun _ ↦ (smulNatTrans s).app (regular R) := by
  refine biproduct.hom_ext' _ _ fun j ↦ ?_
  rw [biproduct.ι_map]
  exact (smulNatTrans s).naturality (biproduct.ι (fun _ : Fin n ↦ regular R) j)

end CategoryTheory.Mod
