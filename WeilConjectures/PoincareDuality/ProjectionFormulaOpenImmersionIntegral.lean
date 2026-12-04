/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.ProjectionFormulaOfCompactification
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionRefinement
public import WeilConjectures.PoincareDuality.RefinementProjection
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.Integral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.RefinementCoherence
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalCompIntegral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionUpperShriek
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.Integral

/-!

# The comparison of compactifications intertwines the integral exceptional projection morphisms

Let `f : X ⟶ Y` be a morphism of separated `k`-schemes of finite type and `c₁`, `c₂` two
compactifications of `f`. The comparison `Rf_!^{c₁} ≅ Rf_!^{c₂}` of the lower shrieks of bounded
constructible `𝒪_E`-complexes
(`ProEtale.CondensedRing.boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers`)
intertwines the exceptional projection morphisms
`PF^c : Rf_!^c K ⊗ B ⟶ Rf_!^c (K ⊗ Lf^* B)`
(`boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_hom_app_whiskerRight_comp`).

This is the `𝒪_E`-analogue of the first part of
`WeilConjectures.PoincareDuality.ProjectionFormulaOpenImmersion`, with the same proof:

1. On bounded constructible complexes, the exceptional projection morphism of a compactification
   `c = (X ⟶[i] Z ⟶[p] Y)` is the projection morphism of `Lp^* ⊣ Rp_*`, followed by the inverse
   projection comparison of `i_! ⊣ Li^*` and the identification `Lf^* ≅ Lp^* ⋙ Li^*`
   (`PadicIntegersRingObj.homMk_exceptionalProjectionMorphismOfCompactification_eq`).
2. The comparison `i₁_! ⋙ Rp₁_* ≅ i_! ⋙ Rp_*` along a refinement of factorizations intertwines
   these morphisms
   (`boundedConstructibleLowerShriekRefinementIso_hom_app_whiskerRight_comp`),
   by the abstract `CategoryTheory.Adjunction.whiskerRight_refinement_comp_exceptionalProjection`;
   hence so does the comparison of two compactifications, through a common refinement.

## Implementation details

The comparison `boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers` is not exposed;
this file imports its defining module with `import all` to unfold it
(`boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_eq_refinementIso`).

As in `WeilConjectures.PoincareDuality.ProjectionFormulaOpenImmersion`, the comparisons of
factorizations are typed by `i_! ⋙ Rp_*` and those of compactifications by `Rf_!^c`, whose
categories carry different proof terms; the two typings are related only for a variable natural
transformation
(`natTrans_app_whiskerRight_comp_homMk_exceptionalProjectionMorphismOfCompactification`).

## References

* SGA 4, Exposé XVII, 5.1.2 and 5.2.2

-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

set_option hygiene false in
/-- The condensed ring `𝒪̲_E`. -/
local notation "𝐎" => Profinite.padicIntegersRingObj.{u} ℓ E

namespace PadicIntegersRingObj

section Bridge

section OpenImmersion

variable {U X : Over (Spec (.of k))}
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] (j : U ⟶ X) [IsOpenImmersion j.left]

/-- The projection comparison of `j_! ⊣ Lj^*` on bounded constructible `𝒪_E`-complexes is that of
the ambient derived categories. -/
lemma boundedConstructibleOpenImmersionProjectionComparison_hom (M : Dᵇc(U.left)⟦𝐎⟧)
    (N : Dᵇc(X.left)⟦𝐎⟧) :
    (boundedConstructible _).ι.map
      ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ j).projectionComparison
        M N) =
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction _ j.left).projectionComparison
        M.obj N.obj :=
  Adjunction.ι_map_projectionComparison_restrictFullyFaithful _ _ _ M N

/-- The projection comparison of `j_! ⊣ Lj^*` on bounded constructible `𝒪_E`-complexes is an
isomorphism: the derived projection formula for the extension by zero. -/
instance isIso_boundedConstructibleOpenImmersionProjectionComparison (M : Dᵇc(U.left)⟦𝐎⟧)
    (N : Dᵇc(X.left)⟦𝐎⟧) :
    IsIso ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
      j).projectionComparison M N) := by
  have : IsIso ((boundedConstructible _).ι.map
      ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
        j).projectionComparison M N)) := by
    rw [boundedConstructibleOpenImmersionProjectionComparison_hom]
    infer_instance
  exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map _

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] in
/-- On the ambient derived categories, the extension by zero of bounded constructible
`𝒪_E`-complexes acts on morphisms as that of the derived categories. -/
lemma ι_map_boundedConstructibleOpenImmersionLowerShriek_map {K K' : Dᵇc(U.left)⟦𝐎⟧}
    (φ : K ⟶ K') :
    (boundedConstructible _).ι.map ((boundedConstructibleOpenImmersionLowerShriek _ ℓ j).map φ) =
      (D((j.left)_!open⟦_⟧)).map ((boundedConstructible _).ι.map φ) :=
  rfl

end OpenImmersion

section LowerStar

variable {Z Y : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] (g : Z ⟶ Y)

/-- The projection morphism of `Lg^* ⊣ Rg_*` on bounded constructible `𝒪_E`-complexes is that of
the ambient derived categories. -/
lemma boundedConstructibleProjectionMorphism_hom (A : Dᵇc(Z.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    (boundedConstructible _).ι.map
      ((boundedConstructibleUpperStarLowerStarAdjunction ℓ E g).projectionMorphism A B) =
      (derivedUpperStarLowerStarAdjunction _ g.left).projectionMorphism A.obj B.obj :=
  Adjunction.ι_map_projectionMorphism_restrictFullyFaithful _ _ _ A B

omit [Fact (Nat.Prime (ringChar k))] in
/-- On the ambient derived categories, the pushforward of bounded constructible `𝒪_E`-complexes
acts on morphisms as that of the derived categories. -/
lemma ι_map_boundedConstructibleLowerStar_map {A A' : Dᵇc(Z.left)⟦𝐎⟧} (φ : A ⟶ A') :
    (boundedConstructible _).ι.map ((boundedConstructibleLowerStar ℓ E g).map φ) =
      (R((g.left)_*⟦_⟧)).map ((boundedConstructible _).ι.map φ) :=
  rfl

end LowerStar

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The inclusion of bounded constructible `𝒪_E`-complexes into the derived category commutes with
left whiskering. -/
lemma boundedConstructible_ι_map_whiskerLeft {W : Over (Spec (.of k))} [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom] [IsSeparated W.hom] (A : Dᵇc(W.left)⟦𝐎⟧) {M N : Dᵇc(W.left)⟦𝐎⟧}
    (φ : M ⟶ N) :
    (boundedConstructible _).ι.map (A ◁ φ) = A.obj ◁ (boundedConstructible _).ι.map φ :=
  rfl

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] {f : X ⟶ Y}

/-- **The exceptional projection morphism of a compactification on bounded constructible
`𝒪_E`-complexes**: for a compactification `c = (X ⟶[i] Z ⟶[p] Y)` of `f`, `PF^c_{K,B}` is the
projection morphism of `Lp^* ⊣ Rp_*` at `i_! K`, followed by `Rp_*` of the inverse of the
projection comparison of `i_! ⊣ Li^*` and of `Li^* Lp^* ≅ Lf^*`. -/
lemma homMk_exceptionalProjectionMorphismOfCompactification_eq (c : Compactification f.left)
    (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧)
    (ε : (boundedConstructibleUpperStar _ ℓ c.overI).obj
      ((boundedConstructibleUpperStar _ ℓ c.overG).obj B) ⟶
        (boundedConstructibleUpperStar _ ℓ f).obj B)
    (hε : (boundedConstructible _).ι.map ε =
      (leftDerivedUpperStarOverCompactificationIso _ c).inv.app B.obj) :
    ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
        (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) =
      (boundedConstructibleUpperStarLowerStarAdjunction ℓ E c.overG).projectionMorphism
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj K) B ≫
        (boundedConstructibleLowerStar ℓ E c.overG).map
          (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
              c.overI).projectionComparison K
              ((boundedConstructibleUpperStar _ ℓ c.overG).obj B)) ≫
            (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map
              (K ◁ ε)) := by
  refine (ObjectProperty.fullyFaithfulι (boundedConstructible _)).map_injective ?_
  conv_lhs => rw [ObjectProperty.ι_map, ObjectProperty.homMk_hom,
    exceptionalProjectionMorphismOfCompactification_eq_adjunction]
  conv_rhs =>
    rw [Functor.map_comp, boundedConstructibleProjectionMorphism_hom,
      ι_map_boundedConstructibleLowerStar_map, Functor.map_comp, Functor.map_inv]
    simp only [boundedConstructibleOpenImmersionProjectionComparison_hom]
    rw [ι_map_boundedConstructibleOpenImmersionLowerShriek_map]
    simp only [boundedConstructible_ι_map_whiskerLeft, hε]
  rfl

end Bridge

section Refine

variable {X Z Z₁ Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Z.hom]
  [QuasiCompact Z.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Z₁.hom] [QuasiCompact Z₁.hom]
  [IsSeparated Z₁.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- **The projection morphism of a composite** `h ≫ p₁` on bounded constructible
`𝒪_E`-complexes: the projection morphism of `Lp₁^* ⊣ Rp₁_*` followed by `Rp₁_*` of that of
`Lh^* ⊣ Rh_*`, through the composition isomorphisms. -/
lemma boundedConstructibleProjectionMorphism_comp (h : Z ⟶ Z₁) (p₁ : Z₁ ⟶ Y)
    (A : Dᵇc(Z.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ E (h ≫ p₁)).projectionMorphism A B =
      (boundedConstructibleLowerStarComp ℓ E h p₁).inv.app A ▷ B ≫
        (boundedConstructibleUpperStarLowerStarAdjunction ℓ E p₁).projectionMorphism
          ((boundedConstructibleLowerStar ℓ E h).obj A) B ≫
        (boundedConstructibleLowerStar ℓ E p₁).map
          ((boundedConstructibleUpperStarLowerStarAdjunction ℓ E h).projectionMorphism A
            ((boundedConstructibleUpperStar _ ℓ p₁).obj B)) ≫
        (boundedConstructibleLowerStarComp ℓ E h p₁).hom.app _ ≫
        (boundedConstructibleLowerStar ℓ E (h ≫ p₁)).map
          (A ◁ (boundedConstructibleUpperStarComp _ ℓ h p₁).inv.app B) := by
  rw [Adjunction.projectionMorphism_eq_of_iso _
    ((boundedConstructibleUpperStarLowerStarAdjunction ℓ E p₁).comp
      (boundedConstructibleUpperStarLowerStarAdjunction ℓ E h))
    (boundedConstructibleUpperStarComp _ ℓ h p₁) (fun M N ↦ by
      rw [Functor.OplaxMonoidal.comp_δ]
      exact boundedConstructibleUpperStarComp_hom_app_tensor_δ ℓ E h p₁ M N) A B,
    Adjunction.projectionMorphism_comp]
  simp only [Category.assoc]
  rfl

section Refinement

variable {i : X ⟶ Z} {i₁ : X ⟶ Z₁} {h : Z ⟶ Z₁} [IsOpenImmersion i.left] [IsOpenImmersion i₁.left]

/-- The comparison `i₁_! ⋙ Rp₁_* ≅ i_! ⋙ Rp_*` along a refinement (`𝒪_E`-coefficient) is `Rp₁_*`
of the abstract pushforward comparison `CategoryTheory.Adjunction.refinementPushforward`, followed
by the composition isomorphism. -/
lemma boundedConstructibleLowerShriekRefinementIso_hom_app (sq : IsPullback (𝟙 X) i i₁ h)
    {p₁ : Z₁ ⟶ Y}
    [IsIso (boundedConstructibleOpenImmersionLowerShriekRefinementPushforward ℓ E sq)]
    [∀ M, IsIso (Adjunction.restrictionComparison
      (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction 𝐎 ℓ i)
      (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction 𝐎 ℓ i₁)
      (boundedConstructibleUpperStarTriangleComparison 𝐎 ℓ
        sq.toCommSq.snd_comp_eq_of_fst_eq_id) M)]
    (M : Dᵇc(X.left)⟦𝐎⟧) :
    (boundedConstructibleLowerShriekRefinementIso ℓ E sq (p₁ := p₁) rfl).hom.app M =
      (boundedConstructibleLowerStar ℓ E p₁).map (Adjunction.refinementPushforward
        (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction 𝐎 ℓ i)
        (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction 𝐎 ℓ i₁)
        (boundedConstructibleUpperStarLowerStarAdjunction ℓ E h)
        (boundedConstructibleUpperStarTriangleComparison 𝐎 ℓ
          sq.toCommSq.snd_comp_eq_of_fst_eq_id) M) ≫
        (boundedConstructibleLowerStarComp ℓ E h p₁).hom.app _ := by
  have hR := isIso_boundedConstructibleOpenImmersionLowerShriekRefinement 𝐎 ℓ sq
  simp only [boundedConstructibleLowerShriekRefinementIso,
    boundedConstructibleOpenImmersionLowerShriekRefinementPushforward, Iso.trans_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, asIso_hom, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_inv_app, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id, Functor.map_comp, NatIso.isIso_inv_app]
  simp only [boundedConstructibleOpenImmersionLowerShriekRefinement_app,
    Adjunction.refinementPushforward, Functor.map_comp]

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  [IsOpenImmersion i.left] [IsOpenImmersion i₁.left] in
/-- The composition isomorphisms of the pullbacks of `𝒪_E`-complexes along `i₁ = i ≫ h` and
`f = i₁ ≫ p₁ = i ≫ h ≫ p₁` are compatible. -/
lemma boundedConstructibleUpperStarComp_refinement_hom_app {p₁ : Z₁ ⟶ Y} {f : X ⟶ Y}
    (w : i ≫ h = i₁) (hf₁ : i₁ ≫ p₁ = f) (hf : i ≫ h ≫ p₁ = f) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    (eqToIso (congrArg (boundedConstructibleUpperStar 𝐎 ℓ) hf₁.symm) ≪≫
        boundedConstructibleUpperStarComp 𝐎 ℓ i₁ p₁).hom.app B ≫
      (boundedConstructibleUpperStarTriangleComparison 𝐎 ℓ w).hom.app
        ((boundedConstructibleUpperStar 𝐎 ℓ p₁).obj B) =
    (eqToIso (congrArg (boundedConstructibleUpperStar 𝐎 ℓ) hf.symm) ≪≫
        boundedConstructibleUpperStarComp 𝐎 ℓ i (h ≫ p₁)).hom.app B ≫
      (boundedConstructibleUpperStar 𝐎 ℓ i).map
        ((boundedConstructibleUpperStarComp 𝐎 ℓ h p₁).hom.app B) := by
  subst w hf₁
  simp only [boundedConstructibleUpperStarTriangleComparison, Iso.trans_hom,
    eqToIso_refl, Iso.refl_hom, Category.id_comp, boundedConstructibleUpperStarComp_assoc_app]
  rw [eqToHom_refl, Category.id_comp]

/-- **The comparison along a refinement intertwines the exceptional projection morphisms** of
`𝒪_E`-complexes: for factorizations `f = i ≫ p` and `f = i₁ ≫ p₁` into open immersions followed by
morphisms and a refinement `h` (`i ≫ h = i₁` cartesian, `h ≫ p₁ = p`), the comparison
`ρ : i₁_! ⋙ Rp₁_* ≅ i_! ⋙ Rp_*` carries the exceptional projection morphism of `(i₁, p₁)` to that
of `(i, p)`. -/
theorem boundedConstructibleLowerShriekRefinementIso_hom_app_whiskerRight_comp
    (sq : IsPullback (𝟙 X) i i₁ h) {p₁ : Z₁ ⟶ Y} {p : Z ⟶ Y} (wp : h ≫ p₁ = p) {f : X ⟶ Y}
    (hf : i ≫ p = f) (hf₁ : i₁ ≫ p₁ = f)
    [IsIso (boundedConstructibleOpenImmersionLowerShriekRefinementPushforward ℓ E sq)]
    (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    (boundedConstructibleLowerShriekRefinementIso ℓ E sq wp).hom.app K ▷ B ≫
        (boundedConstructibleUpperStarLowerStarAdjunction ℓ E p).projectionMorphism
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ i).obj K) B ≫
        (boundedConstructibleLowerStar ℓ E p).map
          (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
              i).projectionComparison K ((boundedConstructibleUpperStar _ ℓ p).obj B)) ≫
            (boundedConstructibleOpenImmersionLowerShriek _ ℓ i).map
              (K ◁ (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) hf.symm) ≪≫
                boundedConstructibleUpperStarComp _ ℓ i p).inv.app B)) =
      (boundedConstructibleUpperStarLowerStarAdjunction ℓ E p₁).projectionMorphism
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ i₁).obj K) B ≫
        (boundedConstructibleLowerStar ℓ E p₁).map
          (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
              i₁).projectionComparison K ((boundedConstructibleUpperStar _ ℓ p₁).obj B)) ≫
            (boundedConstructibleOpenImmersionLowerShriek _ ℓ i₁).map
              (K ◁ (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) hf₁.symm) ≪≫
                boundedConstructibleUpperStarComp _ ℓ i₁ p₁).inv.app B)) ≫
        (boundedConstructibleLowerShriekRefinementIso ℓ E sq wp).hom.app
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) := by
  subst wp hf
  obtain rfl : i ≫ h = i₁ := sq.toCommSq.snd_comp_eq_of_fst_eq_id
  have hR := isIso_boundedConstructibleOpenImmersionLowerShriekRefinement 𝐎 ℓ sq
  have : ∀ M, IsIso (Adjunction.restrictionComparison
      (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction 𝐎 ℓ i)
      (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction 𝐎 ℓ (i ≫ h))
      (boundedConstructibleUpperStarTriangleComparison 𝐎 ℓ
        sq.toCommSq.snd_comp_eq_of_fst_eq_id) M) := fun M ↦ by
    rw [← boundedConstructibleOpenImmersionLowerShriekRefinement_app]
    infer_instance
  rw [boundedConstructibleLowerShriekRefinementIso_hom_app,
    boundedConstructibleLowerShriekRefinementIso_hom_app]
  have key := Adjunction.whiskerRight_refinement_comp_exceptionalProjection
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction 𝐎 ℓ i)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction 𝐎 ℓ (i ≫ h))
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ E h)
    (boundedConstructibleUpperStarTriangleComparison 𝐎 ℓ sq.toCommSq.snd_comp_eq_of_fst_eq_id)
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ E (h ≫ p₁))
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ E p₁)
    (fun K M ↦ by
      refine Adjunction.μ_comp_hom_app_eq_of_δ _ (fun K M ↦ ?_) K M
      simp only [boundedConstructibleUpperStarTriangleComparison, Iso.trans_hom, eqToIso_refl,
        Iso.refl_hom, Category.id_comp, Functor.OplaxMonoidal.comp_δ]
      exact boundedConstructibleUpperStarComp_hom_app_tensor_δ ℓ E i h K M)
    (boundedConstructibleLowerStarComp ℓ E h p₁) (boundedConstructibleUpperStarComp 𝐎 ℓ h p₁)
    (boundedConstructibleProjectionMorphism_comp ℓ E h p₁)
    (eqToIso (congrArg (boundedConstructibleUpperStar 𝐎 ℓ) rfl) ≪≫
      boundedConstructibleUpperStarComp 𝐎 ℓ i (h ≫ p₁))
    (eqToIso (congrArg (boundedConstructibleUpperStar 𝐎 ℓ) hf₁.symm) ≪≫
      boundedConstructibleUpperStarComp 𝐎 ℓ (i ≫ h) p₁)
    (boundedConstructibleUpperStarComp_refinement_hom_app ℓ E
      sq.toCommSq.snd_comp_eq_of_fst_eq_id hf₁ rfl) K B
  simpa only [Category.assoc] using key

end Refinement

section Compactification

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] {f : X ⟶ Y}

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] in
/-- The composition isomorphism `Lf^* ≅ Lp^* ⋙ Li^*` of a compactification on bounded
constructible `𝒪_E`-complexes, through `f = i ≫ p`, is that of the ambient derived categories. -/
lemma ι_map_eqToIso_trans_upperStarComp_inv_app_compactification (c : Compactification f.left)
    (B : Dᵇc(Y.left)⟦𝐎⟧) :
    (boundedConstructible _).ι.map
      ((eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
        boundedConstructibleUpperStarComp _ ℓ c.overI c.overG).inv.app B) =
      (leftDerivedUpperStarOverCompactificationIso _ c).inv.app B.obj := by
  rw [leftDerivedUpperStarOverCompactificationIso_eq]
  exact ι_map_eqToIso_trans_boundedConstructibleUpperStarComp_inv_app _ ℓ c.overI c.overG
    c.overI_overG B

/-- **The comparison along a refinement of compactifications intertwines the exceptional
projection morphisms** of `𝒪_E`-complexes. -/
theorem boundedConstructibleLowerShriekRefinementIso_hom_app_whiskerRight_comp_compactification
    {c d : Compactification f.left} (r : Compactification.OverRefinement d c)
    [IsIso (boundedConstructibleOpenImmersionLowerShriekRefinementPushforward ℓ E r.isPullback)]
    (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    (boundedConstructibleLowerShriekRefinementIso ℓ E r.isPullback r.hom_overG).hom.app K ▷ B ≫
        ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ d K.obj B.obj) =
      ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) ≫
        (boundedConstructibleLowerShriekRefinementIso ℓ E r.isPullback r.hom_overG).hom.app
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) := by
  rw [homMk_exceptionalProjectionMorphismOfCompactification_eq ℓ E d K B _
      (ι_map_eqToIso_trans_upperStarComp_inv_app_compactification ℓ E d B),
    homMk_exceptionalProjectionMorphismOfCompactification_eq ℓ E c K B _
      (ι_map_eqToIso_trans_upperStarComp_inv_app_compactification ℓ E c B)]
  simpa only [Category.assoc] using
    boundedConstructibleLowerShriekRefinementIso_hom_app_whiskerRight_comp ℓ E r.isPullback
      r.hom_overG d.overI_overG c.overI_overG K B

/-- The comparison `boundedConstructibleLowerShriekRefinementIso` along a refinement of
compactifications intertwines the exceptional projection morphisms of `𝒪_E`-complexes, through
its inverse. -/
theorem boundedConstructibleLowerShriekRefinementIso_inv_app_whiskerRight_comp_compactification
    {c d : Compactification f.left} (r : Compactification.OverRefinement d c)
    [IsIso (boundedConstructibleOpenImmersionLowerShriekRefinementPushforward ℓ E r.isPullback)]
    (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj K ⊗ B)
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
        (exceptionalProjectionMorphismOfCompactification _ d K.obj B.obj) ≫
        (boundedConstructibleLowerShriekRefinementIso ℓ E r.isPullback r.hom_overG).inv.app
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) =
      (boundedConstructibleLowerShriekRefinementIso ℓ E r.isPullback r.hom_overG).inv.app K ▷ B ≫
        ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) := by
  rw [← cancel_mono ((boundedConstructibleLowerShriekRefinementIso ℓ E r.isPullback
      r.hom_overG).hom.app _), Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rw [Category.assoc,
    ← boundedConstructibleLowerShriekRefinementIso_hom_app_whiskerRight_comp_compactification ℓ E
      r K B, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
  erw [id_whiskerRight, Category.id_comp]

/-- A natural transformation `i_! ⋙ Rp_* ⟶ i'_! ⋙ Rp'_*` between the lower shrieks of two
compactifications on `𝒪_E`-complexes which intertwines their exceptional projection morphisms also
does so as a natural transformation `Rf_!^c ⟶ Rf_!^d`. -/
theorem natTrans_app_whiskerRight_comp_homMk_exceptionalProjectionMorphismOfCompactification
    {c d : Compactification f.left}
    (η : boundedConstructibleOpenImmersionLowerShriek 𝐎 ℓ c.overI ⋙
        boundedConstructibleLowerStar ℓ E c.overG ⟶
      boundedConstructibleOpenImmersionLowerShriek 𝐎 ℓ d.overI ⋙
        boundedConstructibleLowerStar ℓ E d.overG)
    (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧)
    (h : η.app K ▷ B ≫
        ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ d K.obj B.obj) =
      ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) ≫
        η.app (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B)) :
    @NatTrans.app _ _ _ _ (boundedConstructibleLowerShriekOfCompactification ℓ E c)
        (boundedConstructibleLowerShriekOfCompactification ℓ E d) η K ▷ B ≫
        ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ d K.obj B.obj) =
      ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) ≫
        @NatTrans.app _ _ _ _ (boundedConstructibleLowerShriekOfCompactification ℓ E c)
          (boundedConstructibleLowerShriekOfCompactification ℓ E d) η
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) := h

/-- `natTrans_app_whiskerRight_comp_homMk_exceptionalProjectionMorphismOfCompactification` for a
natural transformation in the other direction. -/
theorem homMk_exceptionalProjectionMorphismOfCompactification_comp_natTrans_app
    {c d : Compactification f.left}
    (η : boundedConstructibleOpenImmersionLowerShriek 𝐎 ℓ d.overI ⋙
        boundedConstructibleLowerStar ℓ E d.overG ⟶
      boundedConstructibleOpenImmersionLowerShriek 𝐎 ℓ c.overI ⋙
        boundedConstructibleLowerStar ℓ E c.overG)
    (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧)
    (h : ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ d K.obj B.obj) ≫
        η.app (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) =
      η.app K ▷ B ≫ ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj)) :
    ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E d).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ d K.obj B.obj) ≫
        @NatTrans.app _ _ _ _ (boundedConstructibleLowerShriekOfCompactification ℓ E d)
          (boundedConstructibleLowerShriekOfCompactification ℓ E c) η
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) =
      @NatTrans.app _ _ _ _ (boundedConstructibleLowerShriekOfCompactification ℓ E d)
          (boundedConstructibleLowerShriekOfCompactification ℓ E c) η K ▷ B ≫
        ObjectProperty.homMk
          (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
          (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
            (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) := h

end Compactification

end Refine

end PadicIntegersRingObj

section Compactification

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] {f : X ⟶ Y}

/-- Unfolding `boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers`: the comparison
through the chosen common refinement. -/
lemma boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_eq_refinementIso
    (c₁ c₂ : Compactification f.left) :
    haveI := (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some.isProper
    haveI := (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some.isProper
    haveI := isIso_boundedConstructibleOpenImmersionLowerShriekRefinementPushforward_padicIntegers
      ℓ E (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some.isPullback
    haveI := isIso_boundedConstructibleOpenImmersionLowerShriekRefinementPushforward_padicIntegers
      ℓ E (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some.isPullback
    boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers ℓ E c₁ c₂ =
      PadicIntegersRingObj.boundedConstructibleLowerShriekRefinementIso ℓ E
          (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some.isPullback
          (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some.hom_overG ≪≫
        (PadicIntegersRingObj.boundedConstructibleLowerShriekRefinementIso ℓ E
          (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some.isPullback
          (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some.hom_overG).symm := by
  unfold boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers
  rfl

open PadicIntegersRingObj in
/-- **The comparison of the lower shrieks of two compactifications intertwines the exceptional
projection morphisms** of `𝒪_E`-complexes: through
`boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers : Rf_!^{c₁} ≅ Rf_!^{c₂}`, the
exceptional projection morphism of `c₁` is that of `c₂`. -/
theorem boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_hom_app_whiskerRight_comp
    (c₁ c₂ : Compactification f.left) (K : Dᵇc(X.left)⟦𝐎⟧) (B : Dᵇc(Y.left)⟦𝐎⟧) :
    (boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers ℓ E c₁ c₂).hom.app K ▷ B ≫
        ObjectProperty.homMk
          (X := (PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E
            c₂).obj K ⊗ B)
          (Y := (PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E
            c₂).obj (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ c₂ K.obj B.obj) =
      ObjectProperty.homMk
          (X := (PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E
            c₁).obj K ⊗ B)
          (Y := (PadicIntegersRingObj.boundedConstructibleLowerShriekOfCompactification ℓ E
            c₁).obj (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
          (exceptionalProjectionMorphismOfCompactification _ c₁ K.obj B.obj) ≫
        (boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers ℓ E c₁ c₂).hom.app
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B) := by
  have := (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some.isProper
  have := (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some.isProper
  have := isIso_boundedConstructibleOpenImmersionLowerShriekRefinementPushforward_padicIntegers ℓ E
    (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some.isPullback
  have := isIso_boundedConstructibleOpenImmersionLowerShriekRefinementPushforward_padicIntegers ℓ E
    (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some.isPullback
  have h₁ := boundedConstructibleLowerShriekRefinementIso_hom_app_whiskerRight_comp_compactification
    ℓ E (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some K B
  have h₂ := boundedConstructibleLowerShriekRefinementIso_inv_app_whiskerRight_comp_compactification
    ℓ E (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some K B
  have h₁' := natTrans_app_whiskerRight_comp_homMk_exceptionalProjectionMorphismOfCompactification
    ℓ E (PadicIntegersRingObj.boundedConstructibleLowerShriekRefinementIso ℓ E
      (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some.isPullback
      (Compactification.exists_overRefinement c₁ c₂).choose_spec.1.some.hom_overG).hom K B h₁
  have h₂' := homMk_exceptionalProjectionMorphismOfCompactification_comp_natTrans_app
    ℓ E (PadicIntegersRingObj.boundedConstructibleLowerShriekRefinementIso ℓ E
      (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some.isPullback
      (Compactification.exists_overRefinement c₁ c₂).choose_spec.2.some.hom_overG).inv K B h₂
  rw [boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_eq_refinementIso]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc, comp_whiskerRight]
  rw [← h₂', ← Category.assoc, h₁', Category.assoc]

end Compactification

end AlgebraicGeometry.ProEtale.CondensedRing
