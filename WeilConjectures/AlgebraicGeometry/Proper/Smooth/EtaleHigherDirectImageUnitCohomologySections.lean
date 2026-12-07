/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.EtaleTensorSectionsSheaf
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic
public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.EtaleHigherDirectImageGaUnitCohomology

/-!
# Zariski cohomology of `𝒪` on affine étale schemes and coherent higher direct images

For a quasi-compact quasi-separated `f : X ⟶ S`, the presheaf `U ↦ Hᵠ(X ×_S U, 𝒪)` on the
affine étale site of `S` is isomorphic to the presheaf `U ↦ Γ(U, (Rᵠf_* 𝒪_X)|_U)`, after
universe lift, linearly over `Γ(U, 𝒪)` (Leray and flat base change).

## Main statements

- `AlgebraicGeometry.Etale.exists_unitCohomology_etaleTensorSectionsSheaf_comparison`

## References

* Stacks Project, Tags 01XJ and 02KH
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

namespace Etale

open Scheme

set_option backward.isDefEq.respectTransparency.types false in
/-- **Zariski cohomology of `𝒪` on affine étale `S`-schemes and coherent higher direct
images.** For a quasi-compact quasi-separated `f : X ⟶ S`, the presheaf
`U ↦ Hᵠ(X ×_S U, 𝒪)` on the affine étale site of `S` is isomorphic to the presheaf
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
        (z : Modules.H (X := Limits.pullback f ((AffineEtale.Spec S).obj V).hom)
          (SheafOfModules.unit _) q),
        (χ.app (op V)
            (ULift.up
              ((Limits.pullback.snd f ((AffineEtale.Spec S).obj V).hom).appTop a • z))).down =
          (((Modules.tensorPullback ((AffineEtale.Spec S).obj V).hom).obj
            ((Modules.higherDirectImage f q).obj
              (SheafOfModules.unit X.ringCatSheaf))).smul a).asHom.hom
            (χ.app (op V) (ULift.up z)).down := by
  sorry

end Etale

end AlgebraicGeometry
