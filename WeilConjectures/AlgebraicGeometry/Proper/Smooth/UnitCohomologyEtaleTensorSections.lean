/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.EtaleHigherDirectImageGaDefs
public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic
public import WeilConjectures.AlgebraicGeometry.EtaleTensorSectionsSheaf
public import Mathlib.Algebra.Category.Grp.Ulift
public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.UnitCohomologyEtaleBijective

/-!
# Zariski cohomology of `𝒪` on affine étale schemes and coherent higher direct images

For a quasi-compact quasi-separated `f : X ⟶ S`, the presheaf `U ↦ Hᵠ(U ×_S X, 𝒪)` on the affine
étale site of `S` is isomorphic to `U ↦ Γ(U, (Rᵠf_* 𝒪_X)|_U)`, linearly over `Γ(U, 𝒪)`
(Leray and flat base change; Stacks, Tags 01XJ and 02KH).

## Implementation details

The comparison is `AlgebraicGeometry.Etale.etaleComparison`: on an affine étale `S`-scheme `V`
mapping into an affine open `W` of `S` it is the composite of flat base change
`Hᵠ(V ×_S X, 𝒪) ≅ Γ(V) ⊗_{Γ(W)} Hᵠ(W ×_S X, 𝒪)`, the Leray isomorphism over `W` and base change of
sections of quasi-coherent modules; these local comparisons are glued using the étale sheaf
property of `V ↦ Γ(V, V^*M)`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

namespace Etale

open Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] Modules.enoughInjectives

/-- The universe lift of a bijective additive map is bijective. -/
lemma uliftFunctor_map_bijective {A B : AddCommGrpCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Bijective φ) :
    Function.Bijective (AddCommGrpCat.uliftFunctor.{u + 1, u}.map φ) :=
  AddEquiv.ulift.symm.bijective.comp (hφ.comp AddEquiv.ulift.bijective)

lemma uliftFunctor_map_down {A B : AddCommGrpCat.{u}} (φ : A ⟶ B)
    (y : AddCommGrpCat.uliftFunctor.{u + 1, u}.obj A) :
    (AddCommGrpCat.uliftFunctor.{u + 1, u}.map φ y).down = φ y.down :=
  rfl

variable {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ)

instance (V : S.AffineEtale) : IsAffine ((AffineEtale.Spec S).obj V).left :=
  inferInstanceAs (IsAffine (Scheme.Spec.obj V.left))

lemma affineEtalePullback_unitCohomology_map {V V' : S.AffineEtaleᵒᵖ} (h : V ⟶ V') :
    ((affineEtalePullback f).op ⋙ Modules.unitCohomologyFunctor q).map h =
      AddCommGrpCat.ofHom (Modules.unitCohomologyPullback
        (etalePullbackMap f ((AffineEtale.Spec S).map h.unop)) q) :=
  rfl

lemma etaleTensorSectionsSheaf_affineEtale_map (M : S.Modules) [M.IsQuasicoherent]
    {V V' : S.AffineEtaleᵒᵖ} (h : V ⟶ V') :
    ((AffineEtale.Spec S).op ⋙ (Modules.etaleTensorSectionsSheaf M).obj).map h =
      sealedRestriction M ((AffineEtale.Spec S).map h.unop) := by
  rw [Functor.comp_map, Functor.op_map, sealedRestriction_eq]
  exact etaleTensorSectionsPresheaf_map' M _

variable [QuasiCompact f] [QuasiSeparated f] [(unitHigherDirectImage f q).IsQuasicoherent]

/-- The comparison on the affine étale site, before universe lift. -/
def affineEtaleComparison :
    (affineEtalePullback f).op ⋙ Modules.unitCohomologyFunctor q ⟶
      (AffineEtale.Spec S).op ⋙
        (Modules.etaleTensorSectionsSheaf (unitHigherDirectImage f q)).obj where
  app V := AddCommGrpCat.ofHom (etaleComparison f q ((AffineEtale.Spec S).obj V.unop))
  naturality V V' h := by
    rw [affineEtalePullback_unitCohomology_map, etaleTensorSectionsSheaf_affineEtale_map]
    ext x
    exact (etaleComparison_naturality f q ((AffineEtale.Spec S).map h.unop) x).symm

end

set_option backward.isDefEq.respectTransparency.types false in
/-- **Zariski cohomology of `𝒪` on affine étale `S`-schemes and coherent higher direct
images.** For a quasi-compact quasi-separated `f : X ⟶ S`, the presheaf
`U ↦ Hᵠ(U ×_S X, 𝒪)` on the affine étale site of `S` is isomorphic to the presheaf
`U ↦ Γ(U, (Rᵠf_* 𝒪_X)|_U)`, after universe lift, by a `Γ(U, 𝒪)`-linear morphism. -/
theorem exists_unitCohomology_etaleTensorSectionsSheaf_comparison {X S : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [HasInjectiveResolutions X.Modules]
    (q : ℕ) [((Modules.higherDirectImage f q).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsQuasicoherent] :
    ∃ χ : (affineEtalePullback f).op ⋙ Modules.unitCohomologyFunctor q ⋙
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
            (χ.app (op V) (ULift.up z)).down :=
  ⟨Functor.whiskerRight (affineEtaleComparison f q) AddCommGrpCat.uliftFunctor.{u + 1, u},
    fun _ ↦ uliftFunctor_map_bijective _ (etaleComparison_bijective f q _),
    fun _ a z ↦ (etaleComparison_smul f q _ a z).trans (Modules.smul_apply _ _).symm⟩

end Etale

end AlgebraicGeometry
