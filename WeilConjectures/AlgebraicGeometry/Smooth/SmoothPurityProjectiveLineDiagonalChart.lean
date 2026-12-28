/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineLevels
public import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineDiagonal
public import WeilConjectures.SixFunctors.Etale.Derived.EtaleLowerShriekCompactification

/-!
# The fibre square of the projective line as a projective line over itself

Let `P = ℙ¹_S` and `W = P ×_S P`, the fibre product formed from the compactification
`(𝟙, P ⟶ S)` of `P`. This file identifies `W` with the projective line `ℙ¹_P` over `P`, so that
the second projection of `W` becomes the structure morphism `ℙ¹_P ⟶ P`, the first projection
becomes `ProjectiveSpace.map _ (P ↘ S)`, and the diagonal of `P` becomes
`ProjectiveSpace.diagonal`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.projectiveLineFibreSquareChart`: the isomorphism
  `W ≅ ℙ¹_P`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme

variable (S : Scheme.{u})

set_option hygiene false in
/-- The projective line `P = ℙ¹_S`. -/
local notation "𝐏" => ℙ(Option (ULift.{u} (Fin 1)); S)

set_option hygiene false in
/-- The compactification `(𝟙, ℙ¹_S ⟶ S)` of the projective line. -/
local notation "𝐜" => projectiveLineCompactification S

set_option hygiene false in
/-- The fibre product `W = P ×_S P` of the projective line. -/
local notation "𝐖" => pullback (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)

/-- The isomorphism `W = P ×_S P ≅ ℙ¹_P` exchanging the two factors: the second projection of
`W` is the structure morphism of `ℙ¹_P` and the first one is `ProjectiveSpace.map _ (P ↘ S)`. -/
def projectiveLineFibreSquareChart : 𝐖 ≅ ℙ(Option (ULift.{u} (Fin 1)); 𝐏) :=
  pullback.congrHom rfl (Category.id_comp _) ≪≫ pullbackSymmetry _ _ ≪≫
    (ProjectiveSpace.isoPullback (Option (ULift.{u} (Fin 1))) S).symm

/-- The chart `W ≅ ℙ¹_P` carries the structure morphism `ℙ¹_P ⟶ P` to the second projection. -/
@[reassoc (attr := simp)]
theorem projectiveLineFibreSquareChart_hom_comp_structure :
    (projectiveLineFibreSquareChart S).hom ≫ (ℙ(Option (ULift.{u} (Fin 1)); 𝐏) ↘ 𝐏) =
      pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) := by
  simp only [projectiveLineFibreSquareChart, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [(Iso.inv_comp_eq _).mpr (ProjectiveSpace.isoPullback_hom_fst _ S).symm]
  simp

/-- The chart `W ≅ ℙ¹_P` carries `ProjectiveSpace.map _ (P ↘ S)` to the first projection. -/
@[reassoc (attr := simp)]
theorem projectiveLineFibreSquareChart_hom_comp_map :
    (projectiveLineFibreSquareChart S).hom ≫
        ProjectiveSpace.map (Option (ULift.{u} (Fin 1))) (𝐏 ↘ S) =
      pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) := by
  simp only [projectiveLineFibreSquareChart, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [(Iso.inv_comp_eq _).mpr (ProjectiveSpace.isoPullback_hom_snd _ S).symm]
  simp

/-- The chart `W ≅ ℙ¹_P` carries the diagonal of `P` to `ProjectiveSpace.diagonal`. -/
@[reassoc (attr := simp)]
theorem selfGraph_comp_projectiveLineFibreSquareChart_hom :
    (𝐜).selfGraph ≫ (projectiveLineFibreSquareChart S).hom =
      ProjectiveSpace.diagonal (Option (ULift.{u} (Fin 1))) S := by
  refine ProjectiveSpace.hom_ext_map _ (𝐏 ↘ S) ?_ ?_
  · simp [Compactification.selfGraph]
  · simp [Compactification.selfGraph]

end AlgebraicGeometry.ProEtale.SpTowerCalculus
