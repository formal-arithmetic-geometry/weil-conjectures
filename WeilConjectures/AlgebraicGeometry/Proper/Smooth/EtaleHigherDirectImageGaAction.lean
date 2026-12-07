/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.AbelianRepresentableCohomologyMapNaturality
public import WeilConjectures.AlgebraicGeometry.AbelianHigherDirectImageNaturalComparison
public import WeilConjectures.AlgebraicGeometry.CyclicDerivedHomComparisonBijective
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius
public import WeilConjectures.AlgebraicGeometry.Sites.GaPullback

/-!
# Functions on the base act on the raw cohomology presheaf of `𝔾ₐ`

For a morphism `f : X ⟶ S` and an étale `S`-scheme `U`, the value at `U` of the raw cohomology
presheaf whose sheafification is `Rᵠf_* 𝔾ₐ` is identified with the étale cohomology
`Hᵠ(X ×_S U, 𝔾ₐ)` (`higherDirectImageGaCohomology`), naturally in `U` and in the coefficient
sheaf. A function `a ∈ Γ(U, 𝒪)` acts on it through multiplication by its pullback to
`X ×_S U`, and the map induced by the Frobenius of `𝔾ₐ` is `p`-semilinear for this action.

## Main definitions

- `AlgebraicGeometry.Etale.abelianHigherDirectImageRawPresheafMap`: the map of raw cohomology
  presheaves induced by a map of coefficient sheaves.
- `AlgebraicGeometry.Etale.higherDirectImageGaCohomology`: the identification of the raw
  cohomology of `𝔾ₐ` at `U` with `Hᵠ(X ×_S U, 𝔾ₐ)`.
- `AlgebraicGeometry.Etale.higherDirectImageGaSMul`: the action of `a ∈ Γ(U, 𝒪)` on the raw
  cohomology of `𝔾ₐ`.

## Main statements

- `AlgebraicGeometry.Etale.higherDirectImageGaCohomology_bijective`: the identification is
  bijective.
- `AlgebraicGeometry.Etale.higherDirectImageGaCohomology_naturality`: it is natural in `U`.
- `AlgebraicGeometry.Etale.higherDirectImageGaSMul_comp_frobenius`: `F (a x) = aᵖ F x`.

## Implementation details

The identification is the evaluation of a raw derived `Hom` class at the universal section
(`abelianRepresentableCohomologyMap`), followed by `fst^* 𝔾ₐ ≅ 𝔾ₐ` for the étale projection
`fst : X ×_S U ⟶ X`. The action is transported along it from the map induced on cohomology by
`gaMul`.

## References

* Stacks Project, Tag 03Q8
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace AlgebraicGeometry.Etale

open Scheme

/-- The map of raw cohomology presheaves `U ↦ Hᵠ(U ×_S Y, -)` induced by a map of coefficient
sheaves on `Y_ét`. -/
noncomputable def abelianHigherDirectImageRawPresheafMap {S Y : Scheme.{u}} (h : Y ⟶ S)
    (p : ℕ) {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) :
    abelianHigherDirectImageRawPresheaf h p F ⟶ abelianHigherDirectImageRawPresheaf h p G :=
  Functor.whiskerLeft _
    (preadditiveYoneda.map (((DerivedCategory.Plus.singleFunctor _ 0).map φ)⟦(p : ℤ)⟧'))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of bounded below derived `Hom` with `Ext` is natural in the target. -/
lemma abelianPlusHomExtEquiv_comp {Y : Scheme.{u}}
    {A F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (q : ℕ)
    (ξ : (DerivedCategory.Plus.singleFunctor _ 0).obj A ⟶
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) :
    abelianPlusHomExtEquiv A G q (ξ ≫ ((DerivedCategory.Plus.singleFunctor _ 0).map φ)⟦(q : ℤ)⟧') =
      (abelianPlusHomExtEquiv A F q ξ).comp (Ext.mk₀ φ) (add_zero q) := by
  apply (Ext.homAddEquiv).injective
  simp only [Ext.homAddEquiv_apply, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  let C := Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}
  let I : DerivedCategory.Plus C ⥤ DerivedCategory C := DerivedCategory.Plus.ι
  let j := DerivedCategory.Plus.singleFunctorιIso C 0
  unfold abelianPlusHomExtEquiv
  simp only [AddEquiv.trans_apply]
  rw [← Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply,
    ← Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply]
  change j.inv.app A ≫ I.map (ξ ≫ ((DerivedCategory.Plus.singleFunctor C 0).map φ)⟦(q : ℤ)⟧') ≫
      ((I.commShiftIso (q : ℤ)).app ((DerivedCategory.Plus.singleFunctor C 0).obj G)).hom =
    (j.inv.app A ≫ I.map ξ ≫
      ((I.commShiftIso (q : ℤ)).app ((DerivedCategory.Plus.singleFunctor C 0).obj F)).hom) ≫
      ((DerivedCategory.singleFunctor C 0).map φ)⟦(q : ℤ)⟧'
  have h₁ := (I.commShiftIso (q : ℤ)).hom.naturality
    ((DerivedCategory.Plus.singleFunctor C 0).map φ)
  have h₂ : I.map ((DerivedCategory.Plus.singleFunctor C 0).map φ) =
      (DerivedCategory.singleFunctor C 0).map φ := rfl
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
  erw [h₁, h₂]
  rfl

/-- The evaluation of raw derived `Hom` classes at the universal section is natural in the
coefficient sheaf. -/
lemma abelianRepresentableCohomologyMap_comp {X Y : Scheme.{u}} (h : Y ⟶ X)
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (q : ℕ) (W : X.Etale)
    (ξ : (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((upperStar AddCommGrpCat.{u + 1} h).obj ((abelianRepresentable X).obj W)) ⟶
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) :
    abelianRepresentableCohomologyMap h G q W
        (ξ ≫ ((DerivedCategory.Plus.singleFunctor _ 0).map φ)⟦(q : ℤ)⟧') =
      Sheaf.H.map ((upperStar AddCommGrpCat.{u + 1} (pullback.fst h W.hom)).map φ) q
        (abelianRepresentableCohomologyMap h F q W ξ) := by
  change (Ext.mk₀ (abelianRepresentableGenerator h W)).comp
      ((abelianPlusHomExtEquiv _ G q _).mapExactFunctor _) (zero_add q) =
    ((Ext.mk₀ (abelianRepresentableGenerator h W)).comp
      ((abelianPlusHomExtEquiv _ F q ξ).mapExactFunctor _) (zero_add q)).comp
        (Ext.mk₀ _) (add_zero q)
  rw [abelianPlusHomExtEquiv_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

section Ga

variable {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ)

instance (U : S.Etale) : Etale (pullback.fst f U.hom) := by
  have := U.prop
  infer_instance

/-- The raw cohomology of `𝔾ₐ` at an étale `S`-scheme `U` is the étale cohomology
`Hᵠ(X ×_S U, 𝔾ₐ)`: a raw derived `Hom` class is evaluated at the universal section and then
transported along `fst^* 𝔾ₐ ≅ 𝔾ₐ`. -/
noncomputable def higherDirectImageGaCohomology (U : S.Etale) :
    (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) →+
      Sheaf.H (pullback f U.hom).gaSheaf q :=
  (Sheaf.H.map (upperStarGaSheafToGaSheaf (pullback.fst f U.hom)) q).comp
    (abelianRepresentableCohomologyMap f X.gaSheaf q U)

/-- The identification of the raw cohomology of `𝔾ₐ` with étale cohomology is bijective. -/
lemma higherDirectImageGaCohomology_bijective (U : S.Etale) :
    Function.Bijective (higherDirectImageGaCohomology f q U) := by
  let e := asIso (upperStarGaSheafToGaSheaf (pullback.fst f U.hom))
  have he : Function.Bijective (Sheaf.H.map e.hom q) := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨Sheaf.H.map e.inv q y, ?_⟩⟩
    · have hx := congrArg (Sheaf.H.map e.inv q) hxy
      rwa [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, e.hom_inv_id,
        Sheaf.H.map_id_apply, Sheaf.H.map_id_apply] at hx
    · rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  exact he.comp (abelianRepresentableCohomologyMap_bijective f X.gaSheaf q U)

/-- The identification of the raw cohomology of `𝔾ₐ` with étale cohomology is natural in the
coefficient sheaf: it intertwines the map induced by an endomorphism `φ` of `𝔾ₐ_X` with the map
induced by `ψ` on `𝔾ₐ_{X ×_S U}`, if `fst^* φ` corresponds to `ψ`. -/
lemma higherDirectImageGaCohomology_map (U : S.Etale) {φ : X.gaSheaf ⟶ X.gaSheaf}
    {ψ : (pullback f U.hom).gaSheaf ⟶ (pullback f U.hom).gaSheaf}
    (hφ : (upperStar AddCommGrpCat.{u + 1} (pullback.fst f U.hom)).map φ ≫
        upperStarGaSheafToGaSheaf (pullback.fst f U.hom) =
      upperStarGaSheafToGaSheaf (pullback.fst f U.hom) ≫ ψ)
    (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U)) :
    higherDirectImageGaCohomology f q U ((abelianHigherDirectImageRawPresheafMap f q φ).app _ x) =
      Sheaf.H.map ψ q (higherDirectImageGaCohomology f q U x) := by
  change Sheaf.H.map _ q (abelianRepresentableCohomologyMap f X.gaSheaf q U
      (x ≫ ((DerivedCategory.Plus.singleFunctor _ 0).map φ)⟦(q : ℤ)⟧')) = _
  erw [abelianRepresentableCohomologyMap_comp f φ q U x]
  change Sheaf.H.map _ q (Sheaf.H.map _ q _) =
    Sheaf.H.map ψ q (Sheaf.H.map _ q _)
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, hφ]
  rfl

/-- The identification of the raw cohomology of `𝔾ₐ` with étale cohomology is natural in the
étale `S`-scheme `U`: restriction along `v : V ⟶ U` corresponds to the pullback on étale
cohomology along `X ×_S V ⟶ X ×_S U`, followed by `g^* 𝔾ₐ ≅ 𝔾ₐ`. -/
lemma higherDirectImageGaCohomology_naturality {U V : S.Etale} (v : V ⟶ U)
    (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U)) :
    higherDirectImageGaCohomology f q V ((abelianHigherDirectImageRawPresheaf f q X.gaSheaf).map
        v.op x) =
      Sheaf.H.map (upperStarGaSheafToGaSheaf
          (pullback.map f V.hom f U.hom (𝟙 X) v.left (𝟙 S) (by simp) (by simp))) q
        (cohomologyMap (pullback.map f V.hom f U.hom (𝟙 X) v.left (𝟙 S) (by simp) (by simp))
          _ q (higherDirectImageGaCohomology f q U x)) := by
  let g := pullback.map f V.hom f U.hom (𝟙 X) v.left (𝟙 S) (by simp) (by simp)
  have hg : g ≫ pullback.fst f U.hom = pullback.fst f V.hom := by simp [g]
  let i := upperStarComp AddCommGrpCat.{u + 1} g (pullback.fst f U.hom)
    (pullback.fst f V.hom) hg.symm
  have hn := abelianRepresentableCohomologyMap_naturality f X.gaSheaf q U V v x
  dsimp only at hn
  change Sheaf.H.map _ q (abelianRepresentableCohomologyMap f X.gaSheaf q V _) = _
  rw [← hn]
  change Sheaf.H.map _ q (Sheaf.H.map (i.inv.app X.gaSheaf) q _) =
    Sheaf.H.map _ q (cohomologyMap g _ q (Sheaf.H.map _ q _))
  rw [cohomologyMap_map, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply,
    upperStarComp_inv_app_comp_upperStarGaSheafToGaSheaf]
  rfl

end Ga

/-- **Functions on the base act on the raw cohomology of `𝔾ₐ`.** For an étale `S`-scheme `U`, a
function `a ∈ Γ(U, 𝒪)` acts on `Hᵠ(X ×_S U, 𝔾ₐ)`, presented as raw derived `Hom`, by the map
induced on cohomology by multiplication by its pullback to `X ×_S U`. -/
noncomputable def higherDirectImageGaSMul {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Etale) (q : ℕ)
    (a : Γ(U.left, ⊤)) :
    (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) ⟶
      (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) :=
  let e := AddEquiv.ofBijective _ (higherDirectImageGaCohomology_bijective f q U)
  AddCommGrpCat.ofHom (e.symm.toAddMonoidHom.comp
    ((Sheaf.H.map (gaMul ((pullback.snd f U.hom).appTop a)) q).comp e.toAddMonoidHom))

/-- Under the identification `higherDirectImageGaCohomology`, the action of `a ∈ Γ(U, 𝒪)` is
the map induced by multiplication by its pullback to `X ×_S U`. -/
lemma higherDirectImageGaCohomology_smul {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Etale) (q : ℕ)
    (a : Γ(U.left, ⊤)) (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U)) :
    higherDirectImageGaCohomology f q U (higherDirectImageGaSMul f U q a x) =
      Sheaf.H.map (gaMul ((pullback.snd f U.hom).appTop a)) q
        (higherDirectImageGaCohomology f q U x) :=
  (AddEquiv.ofBijective _ (higherDirectImageGaCohomology_bijective f q U)).apply_symm_apply _

/-- The map induced by the Frobenius of `𝔾ₐ` on the raw cohomology presheaf is semilinear for
the action `higherDirectImageGaSMul` of functions on the base: `F (a x) = aᵖ F x`. -/
lemma higherDirectImageGaSMul_comp_frobenius {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Etale)
    (q : ℕ) (p : ℕ) [Fact p.Prime] (hp : (p : Γ(X, ⊤)) = 0) (a : Γ(U.left, ⊤)) :
    higherDirectImageGaSMul f U q a ≫
        (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U) =
      (abelianHigherDirectImageRawPresheafMap f q (X.gaFrobenius p hp)).app (op U) ≫
        higherDirectImageGaSMul f U q (a ^ p) := by
  let Fr := (pullback f U.hom).gaFrobenius p ((pullback.fst f U.hom).natCast_eq_zero_of_base hp)
  have hF := upperStar_map_gaFrobenius_comp_upperStarGaSheafToGaSheaf (pullback.fst f U.hom) p hp
  ext x
  apply (higherDirectImageGaCohomology_bijective f q U).1
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    higherDirectImageGaCohomology_map f q U hF, higherDirectImageGaCohomology_smul,
    higherDirectImageGaCohomology_smul, higherDirectImageGaCohomology_map f q U hF,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, gaMul_comp_gaFrobenius, map_pow]

end AlgebraicGeometry.Etale
