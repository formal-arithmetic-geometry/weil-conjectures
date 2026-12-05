/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.Biduality.Integral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalComp

/-!
# The derived pullbacks of bounded constructible `𝒪_E`-complexes are braided and their composition
isomorphisms are monoidal

This is the `𝒪_E`-analogue of
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalComp`: the
composition and identity isomorphisms of `Lf^*` on `Dᵇc(-)⟦𝒪̲_E⟧`
(`ProEtale.CondensedRing.boundedConstructibleUpperStarComp`,
`ProEtale.CondensedRing.boundedConstructibleUpperStarId`) commute with the tensor comparisons,
and `Lf^*` is braided for the Koszul braidings
(`ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleUpperStar_map_braiding_hom_δ`).
They are restrictions of the coefficient-generic statements on the ambient derived categories.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme Functor

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  {X Y Z : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The tensor comparison of the derived pullback of bounded constructible `𝒪_E`-complexes is the
tensor comparison of the ambient derived pullback. -/
lemma boundedConstructibleUpperStar_δ_hom
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) K M).hom =
      δ L((f.left)^*⟦Profinite.padicIntegersRingObj ℓ E⟧) K.obj M.obj :=
  ObjectProperty.monoidalLift_δ_hom _ _ K M

/-- **The composition isomorphism of the derived pullbacks of bounded constructible
`𝒪_E`-complexes is monoidal**: it commutes with the tensor comparisons. -/
lemma boundedConstructibleUpperStarComp_hom_app_tensor_δ
    (K M : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ (f ≫ g)) K M ≫
        ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ f g).hom.app
            K ⊗ₘ
          (boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ f g).hom.app
            M) =
      (boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E) ℓ f g).hom.app
          (K ⊗ M) ≫
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).map (δ
            (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g) K M) ≫
        δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) _ _ := by
  refine ObjectProperty.hom_ext (P := boundedConstructible _) ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStar_map_hom,
    boundedConstructibleUpperStar_δ_hom, boundedConstructibleUpperStarComp_hom_app_hom,
    ObjectProperty.tensorHom_hom']
  have key := δ_leftDerivedUpperStar_comp_of_eq (Profinite.padicIntegersRingObj ℓ E) f.left
    g.left (Over.comp_left _ _ _ f g) K.obj M.obj
  simp only [eqToHom_comp_of_self] at key
  exact key

variable (X) in
/-- **The identity isomorphism of the derived pullback of bounded constructible
`𝒪_E`-complexes is monoidal**: `L(𝟙 X)^*(K ⊗ M) ⟶ L(𝟙 X)^* K ⊗ L(𝟙 X)^* M ⟶ K ⊗ M` is the
identity isomorphism. -/
lemma boundedConstructibleUpperStarId_hom_app_tensor_δ
    (K M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ (𝟙 X)) K M ≫
        ((boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ X).hom.app K ⊗ₘ
          (boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ X).hom.app M) =
      (boundedConstructibleUpperStarId (Profinite.padicIntegersRingObj ℓ E) ℓ X).hom.app
        (K ⊗ M) := by
  refine ObjectProperty.hom_ext (P := boundedConstructible _) ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStar_δ_hom,
    boundedConstructibleUpperStarId_hom_app_hom, ObjectProperty.tensorHom_hom']
  have key := δ_leftDerivedUpperStar_id_of_eq (Profinite.padicIntegersRingObj ℓ E)
    (Over.id_left X) K.obj M.obj
  simp only [eqToHom_comp_of_self] at key
  exact key

section Braided

attribute [local instance] boundedConstructibleBraiding

omit [Fact (ringChar k).Prime] [IsSeparated X.hom] [Fact (ringChar k ≠ ℓ)] in
lemma boundedConstructible_braiding_hom_hom
    (K M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (β_ K M).hom.hom =
      (@BraidedCategory.braiding _ _ _ (DerivedCategory.braidedCategory' _) K.obj M.obj).hom :=
  @ObjectProperty.fullBraidedSubcategory_braiding_hom_hom _ _ _ _ _
    (DerivedCategory.braidedCategory' _) K M

/-- **The derived pullback of bounded constructible `𝒪_E`-complexes is braided** for the Koszul
braidings: `Lf^* β_{K, M} ≫ δ_{M, K} = δ_{K, M} ≫ β_{Lf^* K, Lf^* M}`. -/
lemma boundedConstructibleUpperStar_map_braiding_hom_δ
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).map (β_ K M).hom ≫
        δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) M K =
      δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) K M ≫
        (β_ ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj K)
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj
            M)).hom := by
  refine ObjectProperty.hom_ext (P := boundedConstructible _) ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStar_δ_hom,
    boundedConstructibleUpperStar_map_hom, boundedConstructible_braiding_hom_hom]
  exact leftDerivedUpperStar_map_braiding_hom_δ (Profinite.padicIntegersRingObj ℓ E) f.left
    K.obj M.obj

end Braided

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
