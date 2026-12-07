/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
public import WeilConjectures.AlgebraicGeometry.DerivedCategories

/-!
# The raw cohomology presheaf of an étale higher direct image

## Main definitions

- `AlgebraicGeometry.Etale.higherDirectImageRawPresheafFunctor`: the presheaf
  `U ↦ Hᵠ(X ×_S U, G)` on `S_ét`, as a functor of the sheaf `G` on `X_ét`.
- `AlgebraicGeometry.Etale.affineEtalePullback`: the base change `U ↦ U ×_S X` of affine
  étale `S`-schemes.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

namespace Etale

open Scheme

/-- The raw cohomology presheaf functor: a sheaf `G` on `X_ét` goes to the presheaf
`U ↦ Hom(f^* ℤ[U][0], G[q])` on `S_ét`, where `ℤ[U]` is the free abelian sheaf on `U`, so that
its value at `U` is the étale cohomology `Hᵠ(X ×_S U, G)`. Its sheafification is `Rᵠf_* G`
(`nonempty_higherDirectImageRawPresheafFunctor_sheafification_iso`). -/
noncomputable abbrev higherDirectImageRawPresheafFunctor {X S : Scheme.{u}} (f : X ⟶ S)
    (q : ℕ) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :=
  DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0 ⋙
    shiftFunctor _ (q : ℤ) ⋙ preadditiveYoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (uliftYoneda.{u + 1} ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
        presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
        upperStar AddCommGrpCat.{u + 1} f ⋙
        DerivedCategory.Plus.singleFunctor _ 0).op

set_option backward.isDefEq.respectTransparency.types false in
/-- The base change `V ↦ V ×_S X` of affine étale `S`-schemes along `f : X ⟶ S`. -/
noncomputable def affineEtalePullback {X S : Scheme.{u}} (f : X ⟶ S) :
    S.AffineEtale ⥤ Scheme.{u} where
  obj V := Limits.pullback ((AffineEtale.Spec S).obj V).hom f
  map g := Limits.pullback.map _ _ _ _ ((AffineEtale.Spec S).map g).left (𝟙 X) (𝟙 S)
    (by simpa using (MorphismProperty.Over.w ((AffineEtale.Spec S).map g)).symm) (by simp)
  map_id V := by
    apply Limits.pullback.hom_ext
    · simp only [Limits.pullback.lift_fst, Limits.pullback.map, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    · simp
  map_comp g h := by
    apply Limits.pullback.hom_ext
    · simp
      rfl
    · simp


end Etale

end AlgebraicGeometry
