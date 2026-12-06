/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs
public import WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarCoherence
public import WeilConjectures.AlgebraicGeometry.DerivedCategories
public import WeilConjectures.AlgebraicGeometry.EtaleTensorSectionsSheaf
public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.EtaleHigherDirectImageGaAction
public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic
public import WeilConjectures.AlgebraicGeometry.AbelianHigherDirectImageFunctorComparison
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusCompatibility
import WeilConjectures.Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import WeilConjectures.AlgebraicGeometry.AbelianHigherDirectImagePresheaf

/-!
# Étale higher direct images of `𝔾ₐ` and coherent higher direct images of `𝒪`

For a quasi-compact quasi-separated morphism `f : X ⟶ S`, the étale higher direct image
`Rᵠf_* 𝔾ₐ` is the étale sheaf associated to the quasi-coherent `𝒪_S`-module `Rᵠf_* 𝒪_X`, and on
a base where the prime `p` vanishes, the map induced by the Frobenius `x ↦ xᵖ` of `𝔾ₐ`
corresponds to a Frobenius-linear endomorphism of this étale sheaf
(`AlgebraicGeometry.Etale.exists_higherDirectImage_gaSheaf_iso_etaleTensorSectionsSheaf`).

## Main definitions

- `AlgebraicGeometry.Etale.higherDirectImageRawPresheafFunctor`: the presheaf
  `U ↦ Hᵠ(X ×_S U, G)` on `S_ét`, as a functor of the sheaf `G` on `X_ét`.
- `AlgebraicGeometry.Etale.affineEtaleBaseChange`: the base change `U ↦ U ×_S X` of affine
  étale `S`-schemes.

## Implementation details

`Rᵠf_* 𝔾ₐ` is the sheafification of the raw presheaf `U ↦ Hᵠ(X ×_S U, 𝔾ₐ)`, naturally in the
coefficient sheaf (`nonempty_higherDirectImageRawPresheafFunctor_sheafification_iso`). Since
affine étale schemes form a dense subsite, a bijective morphism between the restrictions of this
presheaf and of the universe lift of the étale sheaf of `Rᵠf_* 𝒪_X` to affine étale schemes
(`exists_higherDirectImageRawPresheaf_gaSheaf_comparison`) extends to a locally bijective
morphism `φ` of presheaves on `S_ét`, which sheafifies to the isomorphism `e`. The
endomorphism `F` is the transport of the Frobenius along `e` (the universe lift is fully
faithful). Its Frobenius-linearity holds on affine étale schemes because `φ` intertwines the two
Frobenius maps, and then everywhere by `etaleSheaf_hom_smul_of_affineEtale`.

On an affine étale `S`-scheme `U`, the comparison `φ` is the composite of an isomorphism from
`Hᵠ(U ×_S X, 𝔾ₐ)` to the Zariski cohomology `Hᵠ(U ×_S X, 𝒪)`
(`exists_higherDirectImageRawPresheaf_gaSheaf_unitCohomology_comparison`, Stacks 03DW) and an
isomorphism from `Hᵠ(U ×_S X, 𝒪)` to `Γ(U, (Rᵠf_* 𝒪_X)|_U)`
(`exists_unitCohomology_etaleTensorSectionsSheaf_comparison`, Leray and flat base change),
both natural in `U` and linear over `Γ(U, 𝒪)`. Here `Γ(U, 𝒪)` acts on the raw presheaf through
`higherDirectImageGaSMul`, and on Zariski cohomology through multiplication by the pullback
to `U ×_S X`. Since the Frobenius is `p`-semilinear for `higherDirectImageGaSMul`
(`higherDirectImageGaSMul_comp_frobenius`), the linearity of `φ` gives its compatibility with
the Frobenius maps.

## References

* Stacks Project, Tags 03DW and 071N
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

/-- The sheafified raw cohomology presheaf functor is naturally isomorphic to the degree-`q`
étale higher direct image functor `G ↦ Hᵠ(Rf_* G[0])`. -/
theorem nonempty_higherDirectImageRawPresheafFunctor_sheafification_iso {X S : Scheme.{u}}
    (f : X ⟶ S) (q : ℕ) :
    Nonempty (higherDirectImageRawPresheafFunctor f q ⋙
        presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u + 1} ≅
      DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0 ⋙
        (lowerStar AddCommGrpCat.{u + 1} f).rightDerivedFunctor ⋙
        DerivedCategory.homologyFunctor _ (q : ℤ)) := by
  obtain ⟨e⟩ := nonempty_abelianHigherDirectImage_sheafificationFunctorIso f q
  exact ⟨e ≪≫ Functor.isoWhiskerLeft
    (DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (lowerStar AddCommGrpCat.{u + 1} f).rightDerivedFunctorPlusCompatibility
        (DerivedCategory.homologyFunctor _ (q : ℤ)))⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The base change `V ↦ V ×_S X` of affine étale `S`-schemes along `f : X ⟶ S`. -/
noncomputable def affineEtaleBaseChange {X S : Scheme.{u}} (f : X ⟶ S) :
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

set_option backward.isDefEq.respectTransparency.types false in
/-- **Raw étale cohomology of `𝔾ₐ` is Zariski cohomology of `𝒪`.** For a morphism
`f : X ⟶ S`, the raw presheaf `U ↦ Hᵠ(U ×_S X, 𝔾ₐ)` on the affine étale site of `S` is
isomorphic to the universe lift of the presheaf `U ↦ Hᵠ(U ×_S X, 𝒪)` of Zariski cohomology of
the structure sheaf, by a morphism `ψ` sending the action `higherDirectImageGaSMul` of
`a ∈ Γ(U, 𝒪)` to multiplication by its pullback to `U ×_S X`. -/
theorem exists_higherDirectImageRawPresheaf_gaSheaf_unitCohomology_comparison
    {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ) :
    ∃ ψ : (AffineEtale.Spec S).op ⋙ (higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf ⟶
        (affineEtaleBaseChange f).op ⋙ Modules.unitCohomologyFunctor q ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u},
      (∀ V : S.AffineEtale, Function.Bijective (ψ.app (op V))) ∧
      ∀ (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
        (x : ((higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf).obj
          (op ((AffineEtale.Spec S).obj V))),
        (ψ.app (op V) (higherDirectImageGaSMul f ((AffineEtale.Spec S).obj V) q a x)).down =
          (Limits.pullback.fst ((AffineEtale.Spec S).obj V).hom f).appTop a •
            (show Modules.H (X := Limits.pullback ((AffineEtale.Spec S).obj V).hom f)
              (SheafOfModules.unit _) q from (ψ.app (op V) x).down) := by
  sorry

set_option backward.isDefEq.respectTransparency.types false in
/-- **Zariski cohomology of `𝒪` on affine étale `S`-schemes and coherent higher direct
images.** For a quasi-compact quasi-separated `f : X ⟶ S`, the presheaf
`U ↦ Hᵠ(U ×_S X, 𝒪)` on the affine étale site of `S` is isomorphic to the presheaf
`U ↦ Γ(U, (Rᵠf_* 𝒪_X)|_U)`, after universe lift, by a `Γ(U, 𝒪)`-linear morphism. -/
theorem exists_unitCohomology_etaleTensorSectionsSheaf_comparison {X S : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [HasInjectiveResolutions X.Modules]
    (q : ℕ) [((Modules.higherDirectImage f q).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent] :
    ∃ χ : (affineEtaleBaseChange f).op ⋙ Modules.unitCohomologyFunctor q ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶
        (AffineEtale.Spec S).op ⋙
          ((sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
            (Modules.etaleTensorSectionsSheaf
              ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)))).obj,
      (∀ V : S.AffineEtale, Function.Bijective (χ.app (op V))) ∧
      ∀ (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
        (z : Modules.H (X := Limits.pullback ((AffineEtale.Spec S).obj V).hom f)
          (SheafOfModules.unit _) q),
        (χ.app (op V)
            (ULift.up
              ((Limits.pullback.fst ((AffineEtale.Spec S).obj V).hom f).appTop a • z))).down =
          (((Modules.tensorPullback ((AffineEtale.Spec S).obj V).hom).obj
            ((Modules.higherDirectImage f q).obj
              (SheafOfModules.unit X.ringCatSheaf))).smul a).asHom.hom
            (χ.app (op V) (ULift.up z)).down := by
  sorry

set_option backward.isDefEq.respectTransparency.types false in
/-- **Raw étale cohomology of `𝔾ₐ` and coherent higher direct images of `𝒪`, linearly.** For a
quasi-compact quasi-separated `f : X ⟶ S`, the restrictions to the affine étale site of `S` of
the raw presheaf `U ↦ Hᵠ(X ×_S U, 𝔾ₐ)` (`higherDirectImageRawPresheafFunctor`) and of the
universe lift of the presheaf `U ↦ Γ(U, (Rᵠf_* 𝒪_X)|_U)` are isomorphic, by a morphism `φ`
which is `Γ(U, 𝒪)`-linear for the action `higherDirectImageGaSMul` of functions on the raw
presheaf. -/
theorem exists_linear_higherDirectImageRawPresheaf_gaSheaf_comparison {X S : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [HasInjectiveResolutions X.Modules]
    (q : ℕ) [((Modules.higherDirectImage f q).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent] :
    ∃ φ : (AffineEtale.Spec S).op ⋙ (higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf ⟶
        (AffineEtale.Spec S).op ⋙
          ((sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
            (Modules.etaleTensorSectionsSheaf
              ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)))).obj,
      (∀ V : S.AffineEtale, Function.Bijective (φ.app (op V))) ∧
      ∀ (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
        (x : ((higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf).obj
          (op ((AffineEtale.Spec S).obj V))),
        (φ.app (op V) (higherDirectImageGaSMul f ((AffineEtale.Spec S).obj V) q a x)).down =
          (((Modules.tensorPullback ((AffineEtale.Spec S).obj V).hom).obj
            ((Modules.higherDirectImage f q).obj
              (SheafOfModules.unit X.ringCatSheaf))).smul a).asHom.hom
            (φ.app (op V) x).down := by
  obtain ⟨ψ, hψb, hψl⟩ := exists_higherDirectImageRawPresheaf_gaSheaf_unitCohomology_comparison f q
  obtain ⟨χ, hχb, hχl⟩ := exists_unitCohomology_etaleTensorSectionsSheaf_comparison f q
  refine ⟨ψ ≫ χ, fun V ↦ (hχb V).comp (hψb V), fun V a x ↦ ?_⟩
  have hψ : ψ.app (op V) (higherDirectImageGaSMul f ((AffineEtale.Spec S).obj V) q a x) =
      ULift.up ((Limits.pullback.fst ((AffineEtale.Spec S).obj V).hom f).appTop a •
        (show Modules.H (X := Limits.pullback ((AffineEtale.Spec S).obj V).hom f)
          (SheafOfModules.unit _) q from (ψ.app (op V) x).down)) :=
    ULift.ext (hψl V a x)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hψ]
  exact hχl V a (ψ.app (op V) x).down

/-- **Raw étale cohomology of `𝔾ₐ` and coherent higher direct images of `𝒪` on affine étale
schemes.** For a quasi-compact quasi-separated `f : X ⟶ S`, the restrictions to the affine étale
site of `S` of the raw presheaf `U ↦ Hᵠ(X ×_S U, 𝔾ₐ)` (`higherDirectImageRawPresheafFunctor`)
and of the universe lift of the presheaf `U ↦ Γ(U, (Rᵠf_* 𝒪_X)|_U)` are isomorphic, by a
morphism `φ` under which the map induced by the Frobenius of `𝔾ₐ` is Frobenius-linear over
`Γ(U, 𝒪)`: if `φ y = a • φ x`, then `φ (Frob y) = aᵖ • φ (Frob x)`. -/
theorem exists_higherDirectImageRawPresheaf_gaSheaf_comparison {X S : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [HasInjectiveResolutions X.Modules]
    (q : ℕ) [((Modules.higherDirectImage f q).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent]
    (p : ℕ) [Fact p.Prime] (hpS : (p : Γ(S, ⊤)) = 0) :
    ∃ φ : (AffineEtale.Spec S).op ⋙ (higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf ⟶
        (AffineEtale.Spec S).op ⋙
          ((sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
            (Modules.etaleTensorSectionsSheaf
              ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)))).obj,
      (∀ V : S.AffineEtale, Function.Bijective (φ.app (op V))) ∧
      ∀ (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
        (x y : ((higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf).obj
          (op ((AffineEtale.Spec S).obj V))),
        (φ.app (op V) y).down =
            (((Modules.tensorPullback ((AffineEtale.Spec S).obj V).hom).obj
              ((Modules.higherDirectImage f q).obj
                (SheafOfModules.unit X.ringCatSheaf))).smul a).asHom.hom
              (φ.app (op V) x).down →
          (φ.app (op V) (((higherDirectImageRawPresheafFunctor f q).map
              (X.gaFrobenius p (f.natCast_eq_zero_of_base hpS))).app
              (op ((AffineEtale.Spec S).obj V)) y)).down =
            (((Modules.tensorPullback ((AffineEtale.Spec S).obj V).hom).obj
              ((Modules.higherDirectImage f q).obj
                (SheafOfModules.unit X.ringCatSheaf))).smul (a ^ p)).asHom.hom
              (φ.app (op V) (((higherDirectImageRawPresheafFunctor f q).map
                (X.gaFrobenius p (f.natCast_eq_zero_of_base hpS))).app
                (op ((AffineEtale.Spec S).obj V)) x)).down := by
  obtain ⟨φ, hbij, hlin⟩ := exists_linear_higherDirectImageRawPresheaf_gaSheaf_comparison f q
  refine ⟨φ, hbij, fun V a x y hxy ↦ ?_⟩
  have hy : y = higherDirectImageGaSMul f ((AffineEtale.Spec S).obj V) q a x :=
    (hbij V).1 (ULift.ext (hxy.trans (hlin V a x).symm))
  subst hy
  have hF := ConcreteCategory.congr_hom (higherDirectImageGaSMul_comp_frobenius f
    ((AffineEtale.Spec S).obj V) q p (f.natCast_eq_zero_of_base hpS) a) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hF
  change (φ.app (op V) ((abelianHigherDirectImageRawPresheafMap f q
    (X.gaFrobenius p (f.natCast_eq_zero_of_base hpS))).app (op ((AffineEtale.Spec S).obj V))
      (higherDirectImageGaSMul f _ q a x))).down = _
  rw [hF]
  exact hlin V (a ^ p) _

/-- Let `E` be an abelian sheaf on `S_ét` with endomorphisms `σ U a` of its sections over each
`U` for `a : Γ(U, 𝒪)`, compatible with restriction (`σ U a` restricts to `σ V (g^* a)`). An
endomorphism `F` of `E` which satisfies `F (σ U a e) = σ U (aᵖ) (F e)` on all affine étale
`S`-schemes satisfies it on all étale `S`-schemes. -/
theorem etaleSheaf_hom_smul_of_affineEtale {S : Scheme.{u}}
    (E : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (σ : ∀ U : S.Etale, Γ(U.left, ⊤) → (E.obj.obj (op U) ⟶ E.obj.obj (op U)))
    (hσ : ∀ (U V : S.Etale) (g : V ⟶ U) (a : Γ(U.left, ⊤)),
      σ U a ≫ E.obj.map g.op = E.obj.map g.op ≫ σ V (g.left.appTop a))
    (p : ℕ) (F : E ⟶ E)
    (h : ∀ (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
      (e : E.obj.obj (op ((AffineEtale.Spec S).obj V))),
      F.hom.app _ ((σ _ a).hom e) = (σ _ (a ^ p)).hom (F.hom.app _ e))
    (U : S.Etale) (a : Γ(U.left, ⊤)) (e : E.obj.obj (op U)) :
    F.hom.app (op U) ((σ U a).hom e) = (σ U (a ^ p)).hom (F.hom.app (op U) e) := by
  refine Functor.IsCoverDense.ext_of_concrete (AffineEtale.Spec S) _ E U (fun V g ↦ ?_)
  have hr (b : Γ(U.left, ⊤)) (w : E.obj.obj (op U)) :
      E.obj.map g.op ((σ U b).hom w) = (σ _ (g.left.appTop b)).hom (E.obj.map g.op w) :=
    ConcreteCategory.congr_hom (hσ U _ g b) w
  rw [← NatTrans.naturality_apply, hr, h, NatTrans.naturality_apply, ← map_pow, ← hr]

/-- **Étale higher direct images of `𝔾ₐ` are the étale sheaves of the coherent higher direct
images of `𝒪`.** For a quasi-compact quasi-separated morphism `f : X ⟶ S` and `q : ℕ`, the
degree-`q` étale higher direct image of `𝔾ₐ` is the universe lift of the étale sheaf of the
quasi-coherent `𝒪_S`-module `Rᵠf_* 𝒪_X`. If the prime `p` vanishes on `S`, the map induced by
the Frobenius of `𝔾ₐ` corresponds under this isomorphism to a Frobenius-linear endomorphism `F`
of the étale sheaf of `Rᵠf_* 𝒪_X` (`F (a e) = aᵖ F e`). -/
theorem exists_higherDirectImage_gaSheaf_iso_etaleTensorSectionsSheaf {X S : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [HasInjectiveResolutions X.Modules]
    (q : ℕ) [((Modules.higherDirectImage f q).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent]
    (p : ℕ) [Fact p.Prime] (hpS : (p : Γ(S, ⊤)) = 0) :
    ∃ (F : Modules.etaleTensorSectionsSheaf
          ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)) ⟶
        Modules.etaleTensorSectionsSheaf
          ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf))),
      (∀ (U : S.Etale) (a : Γ(U.left, ⊤))
        (e : Γ((Modules.tensorPullback U.hom).obj
          ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)), ⊤)),
        F.hom.app (op U)
            ((((Modules.tensorPullback U.hom).obj ((Modules.higherDirectImage f q).obj
              (SheafOfModules.unit X.ringCatSheaf))).smul a).asHom.hom e) =
          (((Modules.tensorPullback U.hom).obj ((Modules.higherDirectImage f q).obj
              (SheafOfModules.unit X.ringCatSheaf))).smul (a ^ p)).asHom.hom
            (F.hom.app (op U) e)) ∧
      ∃ e : (DerivedCategory.homologyFunctor _ q).obj
            ((lowerStar AddCommGrpCat.{u + 1} f).rightDerivedFunctor.obj
              ((DerivedCategory.singleFunctor _ 0).obj X.gaSheaf)) ≅
          (sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
            (Modules.etaleTensorSectionsSheaf
              ((Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf))),
        (DerivedCategory.homologyFunctor _ q).map
            ((lowerStar AddCommGrpCat.{u + 1} f).rightDerivedFunctor.map
              ((DerivedCategory.singleFunctor _ 0).map
                (X.gaFrobenius p (f.natCast_eq_zero_of_base hpS)))) ≫ e.hom =
          e.hom ≫ (sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}).map
            F := by
  classical
  let M := (Modules.higherDirectImage f q).obj (SheafOfModules.unit X.ringCatSheaf)
  let E := Modules.etaleTensorSectionsSheaf M
  let L := sheafCompose S.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1, u}
  let P := higherDirectImageRawPresheafFunctor f q
  let Fr := X.gaFrobenius p (f.natCast_eq_zero_of_base hpS)
  obtain ⟨Θ⟩ := nonempty_higherDirectImageRawPresheafFunctor_sheafification_iso f q
  obtain ⟨φ', hbij, hlin⟩ := exists_higherDirectImageRawPresheaf_gaSheaf_comparison f q p hpS
  obtain ⟨φ, hφ'⟩ : ∃ φ : (P.obj X.gaSheaf) ⟶ (L.obj E).obj,
      Functor.whiskerLeft (AffineEtale.Spec S).op φ = φ' :=
    ⟨_, (Functor.IsCoverDense.restrictHomEquivHom (G := AffineEtale.Spec S)).symm_apply_apply φ'⟩
  have hφ (V : S.AffineEtale) : φ.app (op ((AffineEtale.Spec S).obj V)) = φ'.app (op V) := by
    rw [← hφ']
    rfl
  have : Presheaf.IsLocallyInjective S.smallEtaleTopology φ :=
    Functor.IsCoverDense.isLocallyInjective_of_injective (AffineEtale.Spec S) _ φ
      (fun V ↦ by simpa only [hφ] using (hbij V).1)
  have : Presheaf.IsLocallySurjective S.smallEtaleTopology φ :=
    Functor.IsCoverDense.isLocallySurjective_of_surjective (AffineEtale.Spec S) _ φ
      (fun V ↦ by simpa only [hφ] using (hbij V).2)
  let ψ := AbelianComparison.sheafifyIsoOfLocallyBijective φ
  have hψ : toSheafify S.smallEtaleTopology _ ≫ ψ.hom.hom = φ :=
    AbelianComparison.toSheafify_comp_sheafifyIsoOfLocallyBijective_hom φ
  let e := (Θ.app X.gaSheaf).symm ≪≫ ψ
  let H := (DerivedCategory.homologyFunctor _ q).map
    ((lowerStar AddCommGrpCat.{u + 1} f).rightDerivedFunctor.map
      ((DerivedCategory.singleFunctor _ 0).map Fr))
  let F := L.preimage (e.inv ≫ H ≫ e.hom)
  have hF : L.map F = e.inv ≫ H ≫ e.hom := L.map_preimage _
  have hFψ : L.map F = ψ.inv ≫ (presheafToSheaf _ _).map (P.map Fr) ≫ ψ.hom := by
    rw [hF]
    have hΘ := Θ.hom.naturality Fr
    dsimp only [Functor.comp_map] at hΘ
    simp only [e, H, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc,
      Iso.app_hom, Iso.app_inv]
    rw [← reassoc_of% hΘ, Iso.hom_inv_id_app_assoc]
    rfl
  have key : φ ≫ (L.map F).hom = P.map Fr ≫ φ := by
    rw [hFψ, ← hψ]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have h1 : ψ.hom.hom ≫ ψ.inv.hom = 𝟙 _ := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]
      rfl
    rw [reassoc_of% h1, ← Category.assoc (P.map Fr), toSheafify_naturality, Category.assoc]
  have hkey (V : S.Etale) (w : (P.obj X.gaSheaf).obj (op V)) :
      F.hom.app (op V) (φ.app (op V) w).down = (φ.app (op V) ((P.map Fr).app (op V) w)).down :=
    congrArg ULift.down (ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app (op V)) key) w)
  have haff (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
      (z : Γ((Modules.tensorPullback ((AffineEtale.Spec S).obj V).hom).obj M, ⊤)) :
      F.hom.app (op ((AffineEtale.Spec S).obj V))
          ((((Modules.tensorPullback ((AffineEtale.Spec S).obj V).hom).obj M).smul a).asHom.hom
            z) =
        (((Modules.tensorPullback ((AffineEtale.Spec S).obj V).hom).obj M).smul
          (a ^ p)).asHom.hom (F.hom.app (op ((AffineEtale.Spec S).obj V)) z) := by
    have hb := hbij V
    rw [← hφ] at hb
    obtain ⟨x, hx⟩ := hb.2 (ULift.up z)
    obtain ⟨y, hy⟩ := hb.2
      (ULift.up ((((Modules.tensorPullback _).obj M).smul a).asHom.hom z))
    have h := hlin V a x y
    rw [← hφ, hx, hy] at h
    have h' := h rfl
    rw [← hkey, ← hkey, hx, hy] at h'
    exact h'
  refine ⟨F, ?_, e, ?_⟩
  · exact etaleSheaf_hom_smul_of_affineEtale E
      (fun U a ↦ (((Modules.tensorPullback U.hom).obj M).smul a).asHom)
      (fun _ _ g a ↦ Modules.etaleTensorSectionsRestriction_smul M g a) p F haff
  · rw [hF, Iso.hom_inv_id_assoc]

end Etale

end AlgebraicGeometry
