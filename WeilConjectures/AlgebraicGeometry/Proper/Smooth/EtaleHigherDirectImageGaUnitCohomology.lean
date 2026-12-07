/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
public import WeilConjectures.AlgebraicGeometry.DerivedCategories
public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.EtaleHigherDirectImageGaAction
public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.AlgebraicGeometry.Sites.GaUnitCohomologyComparison

/-!
# Raw étale cohomology of `𝔾ₐ` on affine étale schemes is Zariski cohomology of `𝒪`

For a morphism `f : X ⟶ S`, the raw cohomology presheaf `U ↦ Hᵠ(X ×_S U, 𝔾ₐ)` on the affine
étale site of `S` is isomorphic to the universe lift of the presheaf `U ↦ Hᵠ(X ×_S U, 𝒪)` of
Zariski cohomology of the structure sheaf, linearly over `Γ(U, 𝒪)` (Stacks 03DW).

## Main definitions

- `AlgebraicGeometry.Etale.higherDirectImageRawPresheafFunctor`: the presheaf
  `U ↦ Hᵠ(X ×_S U, G)` on `S_ét`, as a functor of the sheaf `G` on `X_ét`.
- `AlgebraicGeometry.Etale.affineEtalePullback`: the base change `U ↦ X ×_S U` of affine
  étale `S`-schemes.

## Main statements

- `AlgebraicGeometry.Etale.exists_higherDirectImageRawPresheaf_gaSheaf_unitCohomology_comparison`

## References

* Stacks Project, Tag 03DW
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
/-- The base change `V ↦ X ×_S V` of affine étale `S`-schemes along `f : X ⟶ S`. -/
noncomputable def affineEtalePullback {X S : Scheme.{u}} (f : X ⟶ S) :
    S.AffineEtale ⥤ Scheme.{u} where
  obj V := Limits.pullback f ((AffineEtale.Spec S).obj V).hom
  map g := Limits.pullback.map _ _ _ _ (𝟙 X) ((AffineEtale.Spec S).map g).left (𝟙 S) (by simp)
    (by simpa using (MorphismProperty.Over.w ((AffineEtale.Spec S).map g)).symm)
  map_id V := by
    apply Limits.pullback.hom_ext
    · simp
    · simp only [Limits.pullback.lift_snd, Limits.pullback.map, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
  map_comp g h := by
    apply Limits.pullback.hom_ext
    · simp
    · simp
      rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **Raw étale cohomology of `𝔾ₐ` is Zariski cohomology of `𝒪`.** For a morphism
`f : X ⟶ S`, the raw presheaf `U ↦ Hᵠ(X ×_S U, 𝔾ₐ)` on the affine étale site of `S` is
isomorphic to the universe lift of the presheaf `U ↦ Hᵠ(X ×_S U, 𝒪)` of Zariski cohomology of
the structure sheaf, by a morphism `ψ` sending the action `higherDirectImageGaSMul` of
`a ∈ Γ(U, 𝒪)` to multiplication by its pullback to `X ×_S U`. -/
theorem exists_higherDirectImageRawPresheaf_gaSheaf_unitCohomology_comparison
    {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ) :
    ∃ ψ : (AffineEtale.Spec S).op ⋙ (higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf ⟶
        (affineEtalePullback f).op ⋙ Modules.unitCohomologyFunctor q ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u},
      (∀ V : S.AffineEtale, Function.Bijective (ψ.app (op V))) ∧
      ∀ (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
        (x : ((higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf).obj
          (op ((AffineEtale.Spec S).obj V))),
        (ψ.app (op V) (higherDirectImageGaSMul f ((AffineEtale.Spec S).obj V) q a x)).down =
          (Limits.pullback.snd f ((AffineEtale.Spec S).obj V).hom).appTop a •
            (show Modules.H (X := Limits.pullback f ((AffineEtale.Spec S).obj V).hom)
              (SheafOfModules.unit _) q from (ψ.app (op V) x).down) := by
  sorry

end Etale

end AlgebraicGeometry
