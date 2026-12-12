/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The fibre square of a morphism of `S`-schemes

For a morphism `f : Z ⟶ B` of `S`-schemes, the fibre product `Z ×_B Z`, as an `S`-scheme through
the first projection, with its projections and its diagonal as morphisms of `S`-schemes.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {Z B : Over S} (f : Z ⟶ B)

/-- The fibre product `Z ×_B Z` of a morphism `f : Z ⟶ B`, as a scheme over `S`. -/
noncomputable abbrev fibreSquare : Over S :=
  Over.mk (pullback.fst f.left f.left ≫ Z.hom)

/-- The first projection `Z ×_B Z ⟶ Z`. -/
noncomputable abbrev fibreSquareFst : fibreSquare f ⟶ Z :=
  Over.homMk (pullback.fst f.left f.left)

/-- The second projection `Z ×_B Z ⟶ Z`. -/
noncomputable abbrev fibreSquareSnd : fibreSquare f ⟶ Z :=
  Over.homMk (pullback.snd f.left f.left) (by
    simp only [Over.mk_left, Over.mk_hom, ← Over.w f, pullback.condition_assoc])

/-- The diagonal `Z ⟶ Z ×_B Z`. -/
noncomputable abbrev fibreSquareDiagonal : Z ⟶ fibreSquare f :=
  Over.homMk (pullback.diagonal f.left) (by simp)

/-- The fibre square of `f` is cartesian. -/
lemma isPullback_fibreSquare :
    IsPullback (fibreSquareSnd f) (fibreSquareFst f) f f :=
  IsPullback.of_map (Over.forget _) (by ext1; exact pullback.condition.symm)
    (IsPullback.of_hasPullback f.left f.left).flip

instance [LocallyOfFiniteType Z.hom] : LocallyOfFiniteType (fibreSquare f).hom :=
  have : LocallyOfFiniteType f.left := by
    have : LocallyOfFiniteType (f.left ≫ B.hom) := by rw [Over.w f]; infer_instance
    exact locallyOfFiniteType_of_comp f.left B.hom
  inferInstanceAs (LocallyOfFiniteType (pullback.fst f.left f.left ≫ Z.hom))

instance [QuasiCompact Z.hom] [QuasiSeparated B.hom] : QuasiCompact (fibreSquare f).hom :=
  have : QuasiCompact f.left := by
    have : QuasiCompact (f.left ≫ B.hom) := by rw [Over.w f]; infer_instance
    exact QuasiCompact.of_comp f.left B.hom
  inferInstanceAs (QuasiCompact (pullback.fst f.left f.left ≫ Z.hom))

instance [IsSeparated Z.hom] : IsSeparated (fibreSquare f).hom :=
  have : IsSeparated f.left := by
    have : IsSeparated (f.left ≫ B.hom) := by rw [Over.w f]; infer_instance
    exact IsSeparated.of_comp f.left B.hom
  inferInstanceAs (IsSeparated (pullback.fst f.left f.left ≫ Z.hom))

end AlgebraicGeometry
