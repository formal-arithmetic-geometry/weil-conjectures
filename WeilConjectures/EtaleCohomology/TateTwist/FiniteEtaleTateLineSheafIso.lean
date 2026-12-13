/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineIso
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteP1Kummer

/-!
# The sheaf `Λ ⊗ μₙ` and the finite étale Tate line

For `Λ` of characteristic `n`, the sheaf `Λ ⊗_ℤ μₙ` underlying the Tate twist `Λ_X(1)` is the
finite étale Tate line `Scheme.finiteEtaleTateLine`
(`AlgebraicGeometry.Etale.extendScalarsRootsOfUnityIsoFiniteEtaleTateLine`), compatibly with the
identifications of `Λ_X(1)` with both sheaves in degree zero and with the canonical maps
`μₙ ⟶ Λ ⊗ μₙ` and `AlgebraicGeometry.Etale.ordinaryFiniteRootMap`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale
open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u})

/-- The identification `Λ ⊗_ℤ μₙ ≅ Scheme.finiteEtaleTateLine` of sheaves of `Λ`-modules, for
`n` the characteristic of `Λ`: through `Λ ⊗_ℤ μₙ ≅ Λ ⊗_{ℤ/n} μₙ`. -/
noncomputable def extendScalarsRootsOfUnityIsoFiniteEtaleTateLine :
    (extendScalars Λ X).obj (X.rootsOfUnitySheaf (ringChar Λ)) ≅
      X.finiteEtaleTateLine (ringChar Λ) Λ (ringChar.Nat.cast_ringChar) :=
  extendScalarsIsoExtendScalarsAlong Λ X (ringChar Λ) ≪≫
    extendScalarsAlongRootsOfUnityIsoFiniteEtaleTateLine Λ X (ringChar Λ) _

/-- The identification `Λ ⊗ μₙ ≅ Scheme.finiteEtaleTateLine` is compatible with the canonical
maps out of `μₙ`: the unit `μₙ ⟶ Λ ⊗ μₙ` of extension of scalars and
`AlgebraicGeometry.Etale.ordinaryFiniteRootMap`, `ζ ↦ 1 ⊗ ζ`. -/
theorem unit_comp_extendScalarsRootsOfUnityIsoFiniteEtaleTateLine_hom :
    (extendScalarsAdjunction Λ X).unit.app (X.rootsOfUnitySheaf (ringChar Λ)) ≫
        (moduleAbelianForget Λ X).map (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom =
      ordinaryFiniteRootMap Λ (ringChar Λ) (ringChar.Nat.cast_ringChar) X := by
  rw [extendScalarsRootsOfUnityIsoFiniteEtaleTateLine, Iso.trans_hom, Functor.map_comp]
  erw [reassoc_of% unit_comp_extendScalarsIsoExtendScalarsAlong_hom,
    ← rootsOfUnityModuleSheafHomEquiv_naturality]
  have h := toSheafify_naturality X.smallEtaleTopology (Functor.whiskerRight
    (rootsOfUnityModulePresheafIsoFiniteEtaleMuModulePresheaf X (ringChar Λ)).hom
    (ModuleCat.extendScalars (ZMod.castHom (dvd_refl (ringChar Λ)) Λ)))
  ext U x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h U)
    (((ModuleCat.extendRestrictScalarsAdj.{u + 1, 0, u + 1}
      (ZMod.castHom (dvd_refl (ringChar Λ)) Λ)).unit.app
      ((X.rootsOfUnityModuleSheaf (ringChar Λ)).obj.obj U)).hom x)).symm

variable {X} [HasInvertibleExponent Λ X] [NeZero (ringChar Λ)]

/-- The two identifications of the Tate object `Λ_X(1)` with a sheaf in degree zero,
`tateTwistObjectOneIso` (with `Λ ⊗ μₙ`) and `tateObjectOneIsoFiniteEtaleTateLine` (with
`Scheme.finiteEtaleTateLine`), differ by `extendScalarsRootsOfUnityIsoFiniteEtaleTateLine`. -/
theorem tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom :
    (tateTwistObjectOneIso X Λ).inv ≫
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).hom =
      (DerivedCategory.singleFunctor _ 0).map
        (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X).hom := by
  have : tateObjectOneIsoFiniteEtaleTateLine Λ (X := X) (ringChar Λ) =
      tateTwistObjectOneIso X Λ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
        (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ X) := by
    ext
    simp [tateObjectOneIsoFiniteEtaleTateLine, tateTwistObjectOneIsoExtendScalarsAlong,
      tateTwistObjectOneIso, extendScalarsRootsOfUnityIsoFiniteEtaleTateLine,
      tateTwistSheafOneIsoExtendScalarsAlong]
  rw [this]
  simp

end AlgebraicGeometry.Etale
