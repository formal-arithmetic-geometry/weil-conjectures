/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.EtaleHigherDirectImageGaDefs
public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.EtaleHigherDirectImageGaAction
public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.AlgebraicGeometry.Sites.GaCohomologyPullback
public import Mathlib.Algebra.Category.Grp.Ulift
import WeilConjectures.AlgebraicGeometry.AbelianRepresentableCohomologyMapNaturality
import WeilConjectures.AlgebraicGeometry.Sites.GaZariskiComparison

/-!
# Raw étale cohomology of `𝔾ₐ` and Zariski cohomology of `𝒪`

On the affine étale site of `S`, the raw presheaf `U ↦ Hᵠ(U ×_S X, 𝔾ₐ)` is isomorphic to the
presheaf `U ↦ Hᵠ(U ×_S X, 𝒪)` of Zariski cohomology, linearly over `Γ(U, 𝒪)` (Stacks, Tag 03DW).

## Main definitions

- `AlgebraicGeometry.Etale.higherDirectImageGaToGaCohomology`: the identification of the raw
  cohomology `Hᵠ(X ×_S U, 𝔾ₐ)` with the étale cohomology of `𝔾ₐ` on `U ×_S X`.

## Implementation details

The raw derived `Hom` presentation is identified with the cohomology of `fst^* 𝔾ₐ ≅ 𝔾ₐ` on
`X ×_S U` by `higherDirectImageGaEquiv`, and then transported to `U ×_S X` along the symmetry
of the fibre product. The comparison with Zariski cohomology is
`Scheme.unitCohomologyToGaCohomology`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

namespace Etale

open Scheme

variable {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ)

/-- The raw cohomology `Hᵠ(X ×_S U, 𝔾ₐ)`, presented as raw derived `Hom`, as the étale
cohomology of `𝔾ₐ` on `U ×_S X`: the comparison `higherDirectImageGaEquiv` with the cohomology
of `fst^* 𝔾ₐ`, followed by `fst^* 𝔾ₐ ≅ 𝔾ₐ` and the pullback along the symmetry
`U ×_S X ≅ X ×_S U`. -/
noncomputable def higherDirectImageGaToGaCohomology (U : S.Etale) :
    (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U) →+
      Sheaf.H (pullback U.hom f).gaSheaf q :=
  (gaCohomologyPullback (pullbackSymmetry U.hom f).hom q).comp
    ((Sheaf.H.map (upperStarGaSheafToGaSheaf (pullback.fst f U.hom)) q).comp
      (higherDirectImageGaEquiv f U q).toAddMonoidHom)

lemma higherDirectImageGaToGaCohomology_apply (U : S.Etale)
    (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U)) :
    higherDirectImageGaToGaCohomology f q U x =
      gaCohomologyPullback (pullbackSymmetry U.hom f).hom q
        (Sheaf.H.map (upperStarGaSheafToGaSheaf (pullback.fst f U.hom)) q
          (higherDirectImageGaEquiv f U q x)) :=
  rfl

/-- `higherDirectImageGaToGaCohomology` is bijective (Stacks, Tag 03Q8). -/
theorem higherDirectImageGaToGaCohomology_bijective (U : S.Etale) :
    Function.Bijective (higherDirectImageGaToGaCohomology f q U) :=
  (gaCohomologyPullback_bijective_of_isIso _ q).comp
    ((Sheaf.H.map_bijective_of_iso (asIso (upperStarGaSheafToGaSheaf _)) q).comp
      (higherDirectImageGaEquiv f U q).bijective)

/-- `higherDirectImageGaToGaCohomology` sends the action `higherDirectImageGaSMul` of
`a ∈ Γ(U, 𝒪)` to multiplication by its pullback to `U ×_S X`. -/
theorem higherDirectImageGaToGaCohomology_higherDirectImageGaSMul (U : S.Etale)
    (a : Γ(U.left, ⊤)) (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U)) :
    higherDirectImageGaToGaCohomology f q U (higherDirectImageGaSMul f U q a x) =
      Sheaf.H.map (gaMul ((pullback.fst U.hom f).appTop a)) q
        (higherDirectImageGaToGaCohomology f q U x) := by
  rw [higherDirectImageGaToGaCohomology_apply, higherDirectImageGaToGaCohomology_apply,
    higherDirectImageGaEquiv_higherDirectImageGaSMul, ← Sheaf.H.map_comp_apply, gaRestrictedMul,
    Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Sheaf.H.map_comp_apply,
    gaCohomologyPullback_map_gaMul]
  have e := congrArg (fun t ↦ t.appTop a) (pullbackSymmetry_hom_comp_snd U.hom f)
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at e
  exact congrArg (fun b ↦ Sheaf.H.map (gaMul b) q _) e

/-- `higherDirectImageGaToGaCohomology` is natural in the étale `S`-scheme `U`: restriction
along `v : U ⟶ U'` corresponds to the pullback along `U ×_S X ⟶ U' ×_S X`. -/
theorem higherDirectImageGaToGaCohomology_naturality {U U' : S.Etale} (v : U ⟶ U')
    (x : (abelianHigherDirectImageRawPresheaf f q X.gaSheaf).obj (op U')) :
    higherDirectImageGaToGaCohomology f q U
        ((abelianHigherDirectImageRawPresheaf f q X.gaSheaf).map v.op x) =
      gaCohomologyPullback (pullback.map U.hom f U'.hom f v.left (𝟙 X) (𝟙 S) (by simp)
        (by simp)) q (higherDirectImageGaToGaCohomology f q U' x) := by
  have hn := abelianRepresentableCohomologyMap_naturality f X.gaSheaf q U' U v x
  dsimp only at hn
  rw [higherDirectImageGaToGaCohomology_apply, higherDirectImageGaToGaCohomology_apply,
    higherDirectImageGaEquiv_apply, higherDirectImageGaEquiv_apply, ← hn,
    map_upperStarGaSheafToGaSheaf_upperStarComp_inv_cohomologyMap,
    gaCohomologyPullback_gaCohomologyPullback _ _ _ rfl,
    gaCohomologyPullback_gaCohomologyPullback _ _ _ rfl]
  congr 2
  apply pullback.hom_ext <;> simp

/-- The additive equivalence `Hᵠ(T, 𝒪) ≃ Hᵠ(T, 𝔾ₐ)` given by
`unitCohomologyToGaCohomology`. -/
private noncomputable abbrev unitCohomologyGaEquiv (T : Scheme.{u}) (q : ℕ) :=
  AddEquiv.ofBijective (unitCohomologyToGaCohomology T q)
    (unitCohomologyToGaCohomology_bijective T q)

set_option backward.isDefEq.respectTransparency.types false in
/-- The components of the comparison in
`exists_higherDirectImageRawPresheaf_gaSheaf_unitCohomology_comparison`. -/
private noncomputable def gaZariskiComparisonApp {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ)
    (V : S.AffineEtaleᵒᵖ) :
    ((AffineEtale.Spec S).op ⋙ (higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf).obj V ⟶
      ((affineEtalePullback f).op ⋙ Modules.unitCohomologyFunctor q ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}).obj V :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((unitCohomologyGaEquiv (pullback ((AffineEtale.Spec S).obj V.unop).hom f)
      q).symm.toAddMonoidHom.comp
      (higherDirectImageGaToGaCohomology f q ((AffineEtale.Spec S).obj V.unop))))

set_option backward.isDefEq.respectTransparency.types false in
private lemma gaZariskiComparisonApp_naturality {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ)
    {V V' : S.AffineEtaleᵒᵖ} (g : V ⟶ V') :
    ((AffineEtale.Spec S).op ⋙ (higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf).map g ≫
        gaZariskiComparisonApp f q V' =
      gaZariskiComparisonApp f q V ≫ ((affineEtalePullback f).op ⋙
        Modules.unitCohomologyFunctor q ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}).map g := by
  ext x
  apply ULift.ext
  apply (unitCohomologyGaEquiv _ q).injective
  refine ((unitCohomologyGaEquiv _ q).apply_symm_apply _).trans ?_
  refine (higherDirectImageGaToGaCohomology_naturality f q ((AffineEtale.Spec S).map g.unop)
    x).trans ?_
  refine Eq.trans ?_ (unitCohomologyToGaCohomology_naturality _ q _).symm
  exact congrArg (gaCohomologyPullback _ q) ((unitCohomologyGaEquiv _ q).apply_symm_apply _).symm

set_option backward.isDefEq.respectTransparency.types false in
private lemma gaZariskiComparisonApp_bijective {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ)
    (V : S.AffineEtale) :
    Function.Bijective (gaZariskiComparisonApp f q (op V)) :=
  AddEquiv.ulift.symm.bijective.comp ((unitCohomologyGaEquiv _ q).symm.bijective.comp
    (higherDirectImageGaToGaCohomology_bijective f q _))

set_option backward.isDefEq.respectTransparency.types false in
private lemma gaZariskiComparisonApp_smul {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ)
    (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
    (x : ((higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf).obj
      (op ((AffineEtale.Spec S).obj V))) :
    (gaZariskiComparisonApp f q (op V)
        (higherDirectImageGaSMul f ((AffineEtale.Spec S).obj V) q a x)).down =
      (Limits.pullback.fst ((AffineEtale.Spec S).obj V).hom f).appTop a •
        (show Modules.H (X := Limits.pullback ((AffineEtale.Spec S).obj V).hom f)
          (SheafOfModules.unit _) q from (gaZariskiComparisonApp f q (op V) x).down) := by
  apply (unitCohomologyGaEquiv _ q).injective
  refine ((unitCohomologyGaEquiv _ q).apply_symm_apply _).trans ?_
  refine (higherDirectImageGaToGaCohomology_higherDirectImageGaSMul f q _ a x).trans ?_
  refine Eq.trans ?_ (unitCohomologyToGaCohomology_smul _ q _ _).symm
  exact congrArg _ ((unitCohomologyGaEquiv _ q).apply_symm_apply _).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- **Raw étale cohomology of `𝔾ₐ` is Zariski cohomology of `𝒪`.** For a morphism
`f : X ⟶ S`, the raw presheaf `U ↦ Hᵠ(U ×_S X, 𝔾ₐ)` on the affine étale site of `S` is
isomorphic to the universe lift of the presheaf `U ↦ Hᵠ(U ×_S X, 𝒪)` of Zariski cohomology of
the structure sheaf, by a morphism `ψ` sending the action `higherDirectImageGaSMul` of
`a ∈ Γ(U, 𝒪)` to multiplication by its pullback to `U ×_S X`. -/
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
          (Limits.pullback.fst ((AffineEtale.Spec S).obj V).hom f).appTop a •
            (show Modules.H (X := Limits.pullback ((AffineEtale.Spec S).obj V).hom f)
              (SheafOfModules.unit _) q from (ψ.app (op V) x).down) :=
  ⟨NatTrans.mk (gaZariskiComparisonApp f q) fun _ _ g ↦ gaZariskiComparisonApp_naturality f q g,
    gaZariskiComparisonApp_bijective f q, gaZariskiComparisonApp_smul f q⟩

end Etale

end AlgebraicGeometry
