/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdier
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.RelativeMap
public import WeilConjectures.SixFunctors.Etale.Derived.WeilOperations

/-!
# The transpose of the exceptional Künneth isomorphism for a first projection

For `a : X ⟶ Spec k`, `b : Y ⟶ Spec k` and the first projection `p₁ : X ×_k Y ⟶ X`, the
exceptional Künneth isomorphism `Rp₁^! M ≅ M ⊠ ω_b`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekPullbackFstIso`) is, read through the
adjunction `Rp₁_! ⊣ Rp₁^!`, the composite
```
Rp₁_!(Lp₁^* M ⊗ Lp₂^* ω_b) ≅ Rp₁_!(Lp₂^* ω_b ⊗ Lp₁^* M) ≅ Rp₁_! Lp₂^* ω_b ⊗ M
  ≅ La^* Rb_! Rb^! Λ ⊗ M ⟶ La^* Λ ⊗ M ≅ M
```
of the symmetry, the inverse of the projection formula, the inverse of proper base change, the
counit of `Rb_! ⊣ Rb^!` and the unitors
(`AlgebraicGeometry.Etale.homEquiv_symm_rightDerivedUpperShriekPullbackFstIso_inv`).

## Implementation details

The statement is written with the derived tensor product as a bifunctor
(`AlgebraicGeometry.Etale.derivedTensor`), as is the definition of the exceptional Künneth
isomorphism, and the computation is an abstract statement about bifunctors
(`CategoryTheory.Adjunction.map_comp_homEquiv_symm_comp_eq_of_bifunctor`), all of whose
arguments are unified from the goal.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace CategoryTheory.Adjunction

/-- An abstract form of the transpose of the exceptional Künneth isomorphism, for bifunctors
`T𝒞`, `T𝒟` in place of tensor products: for an adjunction `F ⊣ G` with a projection
isomorphism `π : T𝒟 (F A) B ≅ F (T𝒞 A (Fp B))` natural in both variables and a map `τ` whose
transpose is `π⁻¹` followed by the counit, the transpose of a composite through `τ` is computed
by the inverse of `π` and the transpose `t₁ ≫ t₂` of `BC`. -/
lemma map_comp_homEquiv_symm_comp_eq_of_bifunctor {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (T𝒞 : 𝒞 ⥤ 𝒞 ⥤ 𝒞) (T𝒟 : 𝒟 ⥤ 𝒟 ⥤ 𝒟) {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G)
    {Fp : 𝒟 ⥤ 𝒞}
    (π : ∀ (A : 𝒞) (B : 𝒟), (T𝒟.obj (F.obj A)).obj B ≅ F.obj ((T𝒞.obj A).obj (Fp.obj B)))
    (hπl : ∀ {A A' : 𝒞} (f : A ⟶ A') (B : 𝒟), (T𝒟.map (F.map f)).app B ≫ (π A' B).hom =
      (π A B).hom ≫ F.map ((T𝒞.map f).app (Fp.obj B)))
    (hπr : ∀ (A : 𝒞) {B B' : 𝒟} (g : B ⟶ B'), (T𝒟.obj (F.obj A)).map g ≫ (π A B').hom =
      (π A B).hom ≫ F.map ((T𝒞.obj A).map (Fp.map g)))
    {I U V M M' : 𝒟} {W ω' Z : 𝒞} (lu : ∀ K : 𝒟, (T𝒟.obj I).obj K ⟶ K)
    (hlu : ∀ {K K' : 𝒟} (f : K ⟶ K'), (T𝒟.obj I).map f ≫ lu K' = lu K ≫ f)
    (τ : (T𝒞.obj (G.obj U)).obj (Fp.obj M') ⟶ G.obj ((T𝒟.obj U).obj M'))
    (hτ : (adj.homEquiv _ _).symm τ =
      (π (G.obj U) M').inv ≫ (T𝒟.map (adj.counit.app U)).app M')
    (x' : W ⟶ (T𝒞.obj ω').obj Z) (c : Z ⟶ Fp.obj M') (i : M' ≅ M)
    (x : W ⟶ (T𝒞.obj ω').obj (Fp.obj M)) (hx : x' ≫ (T𝒞.obj ω').map (c ≫ Fp.map i.hom) = x)
    (BC : ω' ⟶ G.obj U) (t₁ : F.obj ω' ⟶ V) (t₂ : V ⟶ U)
    (ht : F.map BC ≫ adj.counit.app U = t₁ ≫ t₂) (v : U ⟶ I) :
    F.map x' ≫ F.map ((T𝒞.obj ω').map c) ≫ F.map ((T𝒞.map BC).app (Fp.obj M')) ≫
        (adj.homEquiv _ _).symm τ ≫ ((T𝒟.map v).app M' ≫ lu M' ≫ i.hom) =
      F.map x ≫ (π ω' M).inv ≫ (T𝒟.map (t₁ ≫ t₂ ≫ v)).app M ≫ lu M := by
  rw [hτ]
  simp only [Category.assoc]
  have h₁ : F.map ((T𝒞.map BC).app (Fp.obj M')) ≫ (π (G.obj U) M').inv =
      (π ω' M').inv ≫ (T𝒟.map (F.map BC)).app M' := by
    rw [Iso.comp_inv_eq, Category.assoc, hπl, Iso.inv_hom_id_assoc]
  have hx' : x' ≫ (T𝒞.obj ω').map c = x ≫ (T𝒞.obj ω').map (Fp.map i.inv) := by
    rw [← hx, Category.assoc, ← Functor.map_comp, Category.assoc, ← Fp.map_comp, Iso.hom_inv_id,
      Fp.map_id, Category.comp_id]
  have h₂ : F.map x' ≫ F.map ((T𝒞.obj ω').map c) ≫ (π ω' M').inv =
      F.map x ≫ (π ω' M).inv ≫ (T𝒟.obj (F.obj ω')).map i.inv := by
    rw [← F.map_comp_assoc, hx', F.map_comp_assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, hπr, Iso.inv_hom_id_assoc]
  have h₃ : (T𝒟.obj (F.obj ω')).map i.inv ≫ (T𝒟.map (t₁ ≫ t₂ ≫ v)).app M' ≫ lu M' ≫ i.hom =
      (T𝒟.map (t₁ ≫ t₂ ≫ v)).app M ≫ lu M := by
    rw [NatTrans.naturality_assoc, reassoc_of% (hlu i.inv), Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← NatTrans.comp_app_assoc, ← T𝒟.map_comp, ht,
    ← NatTrans.comp_app_assoc, ← T𝒟.map_comp, Category.assoc, h₃]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

-- Some imported files declare private instances which shadow the standard ones; the statements of
-- this file use the standard instances, as do the definitions of the exceptional Künneth
-- isomorphism.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {k : Type u} [Field k]

/-- The transpose along `Rf_! ⊣ Rf^!` of the tensor map `Rf^! M ⊗ Lf^* N ⟶ Rf^!(M ⊗ N)` is the
inverse of the projection formula followed by the counit. -/
lemma homEquiv_symm_lowerShriekRightAdjointTensorMapOfDerivedTensor {P X : Scheme.{u}}
    (f : P ⟶ X) [HasCompactification f]
    (M N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((rightDerivedUpperShriekAdjunction Λ f).homEquiv _ _).symm
        (lowerShriekRightAdjointTensorMapOfDerivedTensor (rightDerivedUpperShriekAdjunction Λ f)
          M N) =
      (projectionIsoApp Λ f ((R(f)^![Λ]).obj M) N).inv ≫
        ((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekAdjunction Λ f).counit.app M)).app N := by
  rw [lowerShriekRightAdjointTensorMapOfDerivedTensor, lowerShriekRightAdjointTensorMap]
  unfold Adjunction.projectionTensorMap
  refine (Equiv.symm_apply_apply _ _).trans ?_
  exact congrArg (· ≫ _)
    (IsIso.inv_eq_of_hom_inv_id (f := (projectionIsoApp Λ f _ N).hom) (Iso.hom_inv_id _))

omit [Finite Λ] in
/-- The right unit law of the composition isomorphisms of derived pullbacks, for any morphism
`g₁₂` representing the composite `g ≫ 𝟙 = g`. -/
lemma leftDerivedUpperStarComp_id_right_hom_app_eq_eqToHom {T S : Scheme.{u}} {g g₁₂ : T ⟶ S}
    (e : g₁₂ = g) (hg : g₁₂ = g ≫ 𝟙 S)
    (K : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp _ g (𝟙 S) g₁₂ hg).hom.app K ≫
        L((g)^*[ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) S).hom.app K) =
      eqToHom (congrArg (fun g ↦ L((g)^*[ModuleCat.{u + 1} Λ]).obj K) e) := by
  subst e
  rw [leftDerivedUpperStarComp_id_right_hom_app, eqToHom_refl]

omit [Finite Λ] in
/-- The symmetry of `⊗ᴸ` followed by the cast along `p ≫ 𝟙 = p` and the identification
`L(p ≫ 𝟙)^* ≅ L(𝟙)^* ⋙ Lp^* ≅ Lp^*`, as it occurs in the exceptional Künneth isomorphism, is the
symmetry. -/
lemma derivedTensorBraiding_inv_comp_leftDerivedUpperStarComp_id {P X : Scheme.{u}}
    (p : P ⟶ X) (A : _root_.DerivedCategory (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (h : (L((p ≫ 𝟙 X)^*[ModuleCat.{u + 1} Λ])).obj M = (L((p)^*[ModuleCat.{u + 1} Λ])).obj M) :
    (((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).obj A).mapIso (eqToIso h) ≪≫
        ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) P).app A).app
          ((L((p)^*[ModuleCat.{u + 1} Λ])).obj M)).inv ≫
      ((-⊗ᴸ-(P)[ModuleCat.{u + 1} Λ]).obj A).map
        ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) p (𝟙 X)).hom.app M ≫
          L((p)^*[ModuleCat.{u + 1} Λ]).map
            ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).app M).hom) =
      ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) P).inv.app A).app
        ((L((p)^*[ModuleCat.{u + 1} Λ])).obj M) := by
  rw [Iso.trans_inv, Category.assoc, Functor.mapIso_inv, eqToIso.inv, ← Functor.map_comp,
    Iso.app_hom,
    leftDerivedUpperStarComp_id_right_hom_app_eq_eqToHom (Category.comp_id p),
    eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The counit form of the definition of the exceptional base change map, with the base change
isomorphism of the lower shriek. -/
lemma map_rightDerivedUpperShriekBaseChangeMap_app_counit_eq {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} [HasCompactification f]
    [HasCompactification f'] [QuasiCompact f'] (sq : IsPullback g' f' f g)
    (M : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (R(f')_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekBaseChangeMap Λ sq).app M) ≫
        (rightDerivedUpperShriekAdjunction _ f').counit.app _ =
      (rightDerivedLowerShriekBaseChangeIso Λ sq ((R(f)^![Λ]).obj M)).inv ≫
        L((g)^*[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekAdjunction _ f).counit.app M) := by
  rw [map_rightDerivedUpperShriekBaseChangeMap_app_counit]
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  congr 1
  exact NatIso.isIso_inv_app _ _

set_option backward.isDefEq.respectTransparency true in
/-- **The transpose of the exceptional Künneth isomorphism for a first projection**: read through
`Rp₁_! ⊣ Rp₁^!`, the inverse of `Rp₁^! M ≅ M ⊠ ω_b` is
`Rp₁_!(Lp₁^* M ⊗ Lp₂^* ω_b) ≅ Rp₁_!(Lp₂^* ω_b ⊗ Lp₁^* M) ≅ Rp₁_! Lp₂^* ω_b ⊗ M ≅ La^* Rb_! ω_b ⊗ M
  ⟶ La^* Λ ⊗ M ≅ Λ ⊗ M ≅ M`. -/
theorem homEquiv_symm_rightDerivedUpperShriekPullbackFstIso_inv
    [HasInvertibleExponent Λ (Spec (.of k))] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
    (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [HasCompactification b] [QuasiCompact b] [HasCompactification (pullback.fst a b)]
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((rightDerivedUpperShriekAdjunction Λ (pullback.fst a b)).homEquiv _ _).symm
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv =
      (R(pullback.fst a b)_![ModuleCat.{u + 1} Λ]).map
          (((derivedTensorBraiding (ModuleCat.{u + 1} Λ) (pullback a b)).inv.app
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).app
            ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)) ≫
        (projectionIsoApp Λ (pullback.fst a b) _ M).inv ≫
        ((-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekBaseChangeIso Λ (IsPullback.of_hasPullback a b).flip
            (dualizingComplex Λ b)).inv ≫
          (L((a)^*[ModuleCat.{u + 1} Λ])).map
            ((rightDerivedUpperShriekAdjunction Λ b).counit.app (𝟙_ _)) ≫
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) a).hom)).app M ≫
        (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X M).hom := by
  rw [rightDerivedUpperShriekPullbackFstIso, rightDerivedUpperShriekDerivedTensorIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv, Iso.app_hom,
    asIso_hom, Category.assoc]
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  refine Adjunction.map_comp_homEquiv_symm_comp_eq_of_bifunctor
    (-⊗ᴸ-(pullback a b)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(X)[ModuleCat.{u + 1} Λ])
    (rightDerivedUpperShriekAdjunction Λ (pullback.fst a b))
    (projectionIsoApp Λ (pullback.fst a b))
    (fun f B ↦ projectionIsoApp_hom_naturality_left Λ _ f B)
    (fun A _ _ g ↦ projectionIsoApp_hom_naturality_right Λ _ A g)
    (fun K ↦ (derivedTensorLeftUnitor (ModuleCat.{u + 1} Λ) X K).hom)
    (fun f ↦ leftUnitor_naturality f) _ ?_ _ _ _ _ ?_ _ _ _ ?_ _
  · exact homEquiv_symm_lowerShriekRightAdjointTensorMapOfDerivedTensor _ _ _
  · exact derivedTensorBraiding_inv_comp_leftDerivedUpperStarComp_id _ _ _ _
  · exact map_rightDerivedUpperShriekBaseChangeMap_app_counit_eq _ _

end AlgebraicGeometry.Etale
