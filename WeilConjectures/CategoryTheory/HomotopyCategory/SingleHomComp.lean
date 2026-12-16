/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullMonoidal

/-!
# Composites of the morphisms of homotopy categories induced out of complexes in degree `0`

For additive functors `G`, `H` and morphisms `φ : G A ⟶ B`, `ψ : H B ⟶ D`, the composite of the
morphisms `G(A[0]) ⟶ B[0]` and `H(B[0]) ⟶ D[0]` of the homotopy categories induced by `φ` and `ψ`
is the morphism `(G ⋙ H)(A[0]) ⟶ D[0]` induced by `H φ ≫ ψ`
(`CategoryTheory.Functor.mapHomotopyCategory_map_mapHomotopyCategorySingleHom_comp`). Hence a
square of additive functors commuting with given morphisms out of the image of `A` commutes with
the induced morphisms of the homotopy categories
(`CategoryTheory.Functor.mapHomotopyCategorySingleHom_square`).
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject C₃]

/-- The composite of the morphisms `G(A[0]) ⟶ B[0]` and `H(B[0]) ⟶ D[0]` induced by `φ : G A ⟶ B`
and `ψ : H B ⟶ D` is the morphism `(G ⋙ H)(A[0]) ⟶ D[0]` induced by `H φ ≫ ψ`. -/
lemma mapHomotopyCategory_map_mapHomotopyCategorySingleHom_comp {G : C₁ ⥤ C₂} {H : C₂ ⥤ C₃}
    [G.Additive] [H.Additive] {A : C₁} {B : C₂} {D : C₃} (φ : G.obj A ⟶ B) (ψ : H.obj B ⟶ D) :
    (H.mapHomotopyCategory (.up ℤ)).map (mapHomotopyCategorySingleHom G φ) ≫
        mapHomotopyCategorySingleHom H ψ =
      mapHomotopyCategorySingleHom (G ⋙ H) (H.map φ ≫ ψ) := by
  have h := mapHomotopyCategorySingleHom_comp (𝟙 (G ⋙ H)) φ ψ
  rw [NatTrans.mapHomotopyCategory_id, NatTrans.id_app, NatTrans.id_app] at h
  erw [Category.id_comp, Category.id_comp] at h
  exact h

variable {C₄ : Type*} [Category C₄] [Preadditive C₄] [HasZeroObject C₄]

/-- An isomorphism `e : G ⋙ N' ≅ N ⋙ P` of additive functors compatible with morphisms
`εG : G a ⟶ b`, `uX : N' b ⟶ d`, `uY : N a ⟶ c` and `εP : P c ⟶ d` is compatible with the
induced morphisms of the homotopy categories out of complexes in degree `0`. -/
lemma mapHomotopyCategorySingleHom_square {G : C₁ ⥤ C₃} {N : C₁ ⥤ C₂} {N' : C₃ ⥤ C₄}
    {P : C₂ ⥤ C₄} [G.Additive] [N.Additive] [N'.Additive] [P.Additive] (e : G ⋙ N' ≅ N ⋙ P)
    {a : C₁} {b : C₃} {c : C₂} {d : C₄} (εG : G.obj a ⟶ b) (uX : N'.obj b ⟶ d)
    (uY : N.obj a ⟶ c) (εP : P.obj c ⟶ d) (h : e.hom.app a ≫ P.map uY ≫ εP = N'.map εG ≫ uX) :
    (mapHomotopyCategoryCommIsoHom (.up ℤ) e).app _ ≫
        (P.mapHomotopyCategory (.up ℤ)).map (mapHomotopyCategorySingleHom N uY) ≫
        mapHomotopyCategorySingleHom P εP =
      (N'.mapHomotopyCategory (.up ℤ)).map (mapHomotopyCategorySingleHom G εG) ≫
        mapHomotopyCategorySingleHom N' uX := by
  rw [mapHomotopyCategoryCommIsoHom_app, mapHomotopyCategorySingleHom_comp, h,
    mapHomotopyCategory_map_mapHomotopyCategorySingleHom_comp]

end CategoryTheory.Functor
