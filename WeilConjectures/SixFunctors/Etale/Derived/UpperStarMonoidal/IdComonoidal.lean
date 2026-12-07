/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.ComonoidalOfUnitLaws
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarIdCoherence
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Comp

/-!
# The identity isomorphism of the derived pullback along an identity is comonoidal

The identification `L(𝟙 X)^* ≅ 𝟭` (`AlgebraicGeometry.Etale.leftDerivedUpperStarId`) is compatible
with the tensor comparison `L(𝟙 X)^*(K ⊗ᴸ M) ⟶ L(𝟙 X)^*K ⊗ᴸ L(𝟙 X)^*M`
(`AlgebraicGeometry.Etale.leftDerivedUpperStar_δ_comp_leftDerivedUpperStarId`).

## Implementation details

The composition isomorphism `L(𝟙 ≫ 𝟙)^* ≅ L(𝟙)^* ⋙ L(𝟙)^*` is compatible with the tensor
comparisons (`AlgebraicGeometry.Etale.leftDerivedUpperStarTensorComparison_comp`) and satisfies
the two unit laws with `L(𝟙)^* ≅ 𝟭`; this forces the comonoidality of `L(𝟙)^* ≅ 𝟭`
(`CategoryTheory.Functor.OplaxMonoidal.δ_comp_tensorHom_of_unitLaws`).
-/

@[expose] public section

universe u' u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.DerivedCategory

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] (X : Scheme.{u}) [(𝟙 X)^*[A].PreservesFlat]

/-- **The identification `L(𝟙 X)^* ≅ 𝟭` is comonoidal**: the tensor comparison of `L(𝟙 X)^*`
followed by `L(𝟙)^* ≅ 𝟭` on each factor is `L(𝟙)^* ≅ 𝟭` on the tensor product. -/
lemma leftDerivedUpperStar_δ_comp_leftDerivedUpperStarId
    (K M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    letI := leftDerivedUpperStarMonoidal A (𝟙 X)
    δ L((𝟙 X)^*[A]) K M ≫
        ((leftDerivedUpperStarId A X).hom.app K ⊗ₘ (leftDerivedUpperStarId A X).hom.app M) =
      (leftDerivedUpperStarId A X).hom.app (K ⊗ M) := by
  let := leftDerivedUpperStarMonoidal A (𝟙 X)
  have := isIso_leftDerivedUpperStarOplaxMonoidal_δ A (𝟙 X)
  exact Functor.OplaxMonoidal.δ_comp_tensorHom_of_unitLaws _ (leftDerivedUpperStarId A X)
    (leftDerivedUpperStarComp A (𝟙 X) (𝟙 X) (𝟙 X) (Category.comp_id _).symm).hom
    (fun K ↦ leftDerivedUpperStarComp_id_left_hom_app A (𝟙 X) K)
    (fun K ↦ leftDerivedUpperStarComp_id_right_hom_app A (𝟙 X) K)
    (fun K M ↦ leftDerivedUpperStarTensorComparison_comp A (𝟙 X) (𝟙 X) (𝟙 X)
      (Category.comp_id _).symm K M) K M

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.Etale

open Scheme _root_.DerivedCategory

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] {X Y : Scheme.{u}} (s : Y ⟶ X) (p : X ⟶ Y)
  (h : s ≫ p = 𝟙 Y) [(s)^*[A].PreservesFlat] [(p)^*[A].PreservesFlat]
  [(𝟙 Y)^*[A].PreservesFlat]

/-- **The identification `Lp^* ⋙ Ls^* ≅ 𝟭` for a section `s` of `p` is comonoidal.** -/
lemma leftDerivedUpperStarCompSectionIso_δ
    (M N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    letI := leftDerivedUpperStarMonoidal A s
    letI := leftDerivedUpperStarMonoidal A p
    L((s)^*[A]).map (δ L((p)^*[A]) M N) ≫ δ L((s)^*[A]) _ _ ≫
        ((leftDerivedUpperStarCompSectionIso A s p h).hom.app M ⊗ₘ
          (leftDerivedUpperStarCompSectionIso A s p h).hom.app N) =
      (leftDerivedUpperStarCompSectionIso A s p h).hom.app (M ⊗ N) := by
  let := leftDerivedUpperStarMonoidal A s
  let := leftDerivedUpperStarMonoidal A p
  have hc := leftDerivedUpperStarTensorComparison_comp A s p (𝟙 Y) h.symm M N
  have hi := leftDerivedUpperStar_δ_comp_leftDerivedUpperStarId A Y M N
  have key : L((s)^*[A]).map (δ L((p)^*[A]) M N) ≫ δ L((s)^*[A]) _ _ =
      (leftDerivedUpperStarComp A s p (𝟙 Y) h.symm).inv.app (M ⊗ N) ≫
        ((leftDerivedUpperStarTensorComparison A (𝟙 Y)).app M).app N ≫
        ((leftDerivedUpperStarComp A s p (𝟙 Y) h.symm).hom.app M ⊗ₘ
          (leftDerivedUpperStarComp A s p (𝟙 Y) h.symm).hom.app N) := by
    rw [hc, Iso.inv_hom_id_app_assoc]
    rfl
  simp only [reassoc_of% key, leftDerivedUpperStarCompSectionIso, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, tensorHom_comp_tensorHom, Iso.hom_inv_id_app_assoc]
  exact congrArg _ hi

/-- The image of a morphism `g : M ⊗ N ⟶ Z` under `Lp^* ⋙ Ls^*`, for a section `s` of `p`, read
through `Lp^* ⋙ Ls^* ≅ 𝟭`, is `g`. -/
lemma leftDerivedUpperStarCompSectionIso_μ_map
    {M N Z : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)} (g : M ⊗ N ⟶ Z) :
    letI := leftDerivedUpperStarMonoidal A s
    letI := leftDerivedUpperStarMonoidal A p
    Functor.LaxMonoidal.μ L((s)^*[A]) _ _ ≫
        L((s)^*[A]).map (Functor.LaxMonoidal.μ L((p)^*[A]) M N) ≫
        L((s)^*[A]).map (L((p)^*[A]).map g) ≫
        (leftDerivedUpperStarCompSectionIso A s p h).hom.app Z =
      ((leftDerivedUpperStarCompSectionIso A s p h).hom.app M ⊗ₘ
        (leftDerivedUpperStarCompSectionIso A s p h).hom.app N) ≫ g := by
  let := leftDerivedUpperStarMonoidal A s
  let := leftDerivedUpperStarMonoidal A p
  exact Functor.LaxMonoidal.μ_map_map_comp_of_comonoidal L((s)^*[A]) L((p)^*[A])
    (fun X ↦ (leftDerivedUpperStarCompSectionIso A s p h).hom.app X) g
    ((leftDerivedUpperStarCompSectionIso A s p h).hom.naturality g)
    (leftDerivedUpperStarCompSectionIso_δ A s p h M N)

end AlgebraicGeometry.Etale
