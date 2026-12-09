/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Internal Hom comparisons of a composite up to a monoidal isomorphism

Let `F : C ⥤ D`, `G : D ⥤ E` and `H : C ⥤ E` be lax monoidal functors between monoidal closed
categories and `τ : F ⋙ G ≅ H` a monoidal natural isomorphism. The internal Hom comparison
`H [A, B] ⟶ [H A, H B]` is the composite of the comparisons of `F` and `G`, up to `τ`
(`CategoryTheory.Functor.LaxMonoidal.ihomComparison_app_of_iso`).
-/

@[expose] public section

namespace CategoryTheory.Functor.LaxMonoidal

open MonoidalCategory MonoidalClosed

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [MonoidalClosed C] [MonoidalClosed D]
  [MonoidalClosed E]

/-- For a monoidal natural isomorphism `τ : F ⋙ G ≅ H`, the internal Hom comparison of `H` is the
comparison of `F` followed by the comparison of `G`, transported along `τ`:
```
G F [A, B] ⟶ H [A, B] ⟶ [H A, H B] ⟶ [G F A, H B]
  = G F [A, B] ⟶ G [F A, F B] ⟶ [G F A, G F B] ⟶ [G F A, H B].
```
-/
lemma ihomComparison_app_of_iso (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) [F.LaxMonoidal]
    [G.LaxMonoidal] [H.LaxMonoidal] (τ : F ⋙ G ≅ H) [NatTrans.IsMonoidal τ.hom] (A B : C) :
    τ.hom.app _ ≫ (ihomComparison H A).app B ≫ (pre (τ.hom.app A)).app (H.obj B) =
      G.map ((ihomComparison F A).app B) ≫ (ihomComparison G (F.obj A)).app (F.obj B) ≫
        (ihom (G.obj (F.obj A))).map (τ.hom.app B) := by
  rw [← ihomComparison_app_comp_map_app, ihomComparison_comp_app, Category.assoc]
  rfl

end CategoryTheory.Functor.LaxMonoidal
