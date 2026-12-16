/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ExchangeFormalism.Morphism
public import WeilConjectures.CategoryTheory.ExchangeFormalism.Shriek

/-!
# Morphisms of exchange formalisms and the compact-support exchange maps

A morphism `M : F ⟶ G` of exchange formalisms (`CategoryTheory.ExchangeFormalism.Morphism`) is
compatible with the base change maps of the pushforwards
(`CategoryTheory.ExchangeFormalism.Morphism.squareCompatible_pfBaseChange`) and with the
compact-support exchange maps `g^* (p_* i_!) ⟶ (p'_* i'_!) g'^*`
(`CategoryTheory.ExchangeFormalism.Morphism.squareCompatible_shriekBaseChange`), through its
commutation squares with the pullbacks and with the compactly supported direct images.
-/

@[expose] public section

universe w₁ w₂ v₁ v₂ v u

namespace CategoryTheory.ExchangeFormalism.Morphism

open NatTrans

variable {𝒞 : Type u} [Category.{v} 𝒞] {𝒪 : MorphismProperty 𝒞}
  {F : ExchangeFormalism.{w₁, v₁} 𝒞 𝒪} {G : ExchangeFormalism.{w₂, v₂} 𝒞 𝒪} (M : Morphism F G)

/-- The base change maps `r_* ⋙ b^* ⟶ t^* ⋙ l_*` of the pushforwards are compatible with the
commutation squares. -/
lemma squareCompatible_pfBaseChange {U' U Z' Z : 𝒞} (t : U' ⟶ U) (l : U' ⟶ Z') (r : U ⟶ Z)
    (b : Z' ⟶ Z) (w : t ≫ r = l ≫ b) :
    SquareCompatible (Functor.pasteSquareIso (M.pfIso r) (M.pbIso b))
      (Functor.pasteSquareIso (M.pbIso t) (M.pfIso l)) (F.pfBaseChange t l r b w)
      (G.pfBaseChange t l r b w) := by
  have hF : F.pfBaseChange t l r b w =
      Adjunction.exchangeRight (F.adj r) (F.adj l) (F.sqIso t l r b w).symm := by
    rw [Adjunction.exchangeRight_eq_mateEquiv]
    rfl
  have hG : G.pfBaseChange t l r b w =
      Adjunction.exchangeRight (G.adj r) (G.adj l) (G.sqIso t l r b w).symm := by
    rw [Adjunction.exchangeRight_eq_mateEquiv]
    rfl
  rw [hF, hG]
  exact SquareCompatible.exchangeRight (M.isMateSquare_pfIso r) (M.isMateSquare_pfIso l)
    (M.squareCompatible_sqIso t l r b w).inv

variable {X Y Z X' Y' Z' : 𝒞}

/-- **The compact-support exchange maps `g^* (p_* i_!) ⟶ (p'_* i'_!) g'^*` are compatible with
the commutation squares** of the pullbacks and of the compactly supported direct images. -/
lemma squareCompatible_shriekBaseChange (i : X ⟶ Z) (p : Z ⟶ Y) (i' : X' ⟶ Z') (p' : Z' ⟶ Y')
    [Fact (𝒪 i)] [Fact (𝒪 i')] (g' : X' ⟶ X) (h : Z' ⟶ Z) (g : Y' ⟶ Y) (wi : g' ≫ i = i' ≫ h)
    (wp : h ≫ p = p' ≫ g) [IsIso (F.baseChange g' i' i h wi)]
    [IsIso (G.baseChange g' i' i h wi)] :
    SquareCompatible (Functor.pasteSquareIso (M.shriekIso i p) (M.pbIso g))
      (Functor.pasteSquareIso (M.pbIso g') (M.shriekIso i' p'))
      (F.shriekBaseChange i p i' p' g' h g wi wp) (G.shriekBaseChange i p i' p' g' h g wi wp) := by
  have hc := (SquareCompatible.associator_hom (M.shIso i) (M.pfIso p) (M.pbIso g)).comp
    ((SquareCompatible.whiskerLeft (M.shIso i) (M.squareCompatible_pfBaseChange h p' p g wp)).comp
    ((SquareCompatible.associator_inv (M.shIso i) (M.pbIso h) (M.pfIso p')).comp
    ((SquareCompatible.whiskerRight (M.pfIso p')
      (M.squareCompatible_baseChange g' i' i h wi).isIso_inv).comp
    (SquareCompatible.associator_hom (M.pbIso g') (M.shIso i') (M.pfIso p')))))
  refine SquareCompatible.of_eq_natTrans hc ?_ ?_ <;>
  · ext K
    simp [shriekBaseChange]

end CategoryTheory.ExchangeFormalism.Morphism
