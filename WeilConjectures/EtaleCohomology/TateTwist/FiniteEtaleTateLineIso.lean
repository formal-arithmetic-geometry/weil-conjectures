/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.FiniteEtaleTateTwist
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteKummerLevel

/-!
# Two models of the finite étale Tate line

Let `Λ` be a commutative ring of characteristic `n ≠ 0`. The sheaf `μₙ ⊗_{ℤ/n} Λ` appears twice:
as `AlgebraicGeometry.Etale.extendScalarsAlong` applied to
`AlgebraicGeometry.Scheme.rootsOfUnityModuleSheaf`, and as
`AlgebraicGeometry.Scheme.finiteEtaleTateLine`. Both are the sheafification of the sectionwise
extension of scalars of `μₙ`, with its unique `ℤ/n`-module structure, along the unique ring map
`ℤ/n →+* Λ`; we identify them.

## Main definitions

- `AlgebraicGeometry.Etale.extendScalarsAlongRootsOfUnityIsoFiniteEtaleTateLine`: the two models
  of `μₙ ⊗_{ℤ/n} Λ` agree.
- `AlgebraicGeometry.Etale.tateObjectOneIsoFiniteEtaleTateLine`: the Tate object `Λ_X(1)` is
  `Scheme.finiteEtaleTateLine` placed in degree zero.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u}) (n : ℕ)

/-- The presheaf of `ℤ/n`-modules `μₙ` of `Scheme.rootsOfUnityModulePresheaf` is the one of
`Scheme.finiteEtaleMuModulePresheaf`: both carry the unique `ℤ/n`-module structure. -/
noncomputable def rootsOfUnityModulePresheafIsoFiniteEtaleMuModulePresheaf :
    X.rootsOfUnityModulePresheaf n ≅ X.finiteEtaleMuModulePresheaf n :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Extension of scalars of `μₙ` along any two ring maps `ℤ/n →+* Λ` agree, as there is only one
such ring map. -/
noncomputable def rootsOfUnityExtendScalarsIso (φ ψ : ZMod n →+* Λ) :
    X.rootsOfUnityModulePresheaf n ⋙ ModuleCat.extendScalars.{0, u + 1, u + 1} φ ≅
      X.finiteEtaleMuModulePresheaf n ⋙ ModuleCat.extendScalars.{0, u + 1, u + 1} ψ := by
  obtain rfl : φ = ψ := Subsingleton.elim _ _
  exact Functor.isoWhiskerRight
    (rootsOfUnityModulePresheafIsoFiniteEtaleMuModulePresheaf X n) _

variable [CharP Λ n]

/-- The two models of the finite étale Tate line `μₙ ⊗_{ℤ/n} Λ` agree:
`Etale.extendScalarsAlong` of `Scheme.rootsOfUnityModuleSheaf` is
`Scheme.finiteEtaleTateLine`. -/
noncomputable def extendScalarsAlongRootsOfUnityIsoFiniteEtaleTateLine (hΛ : (n : Λ) = 0) :
    (extendScalarsAlong Λ (ZMod.castHom (dvd_refl n) Λ) X).obj (X.rootsOfUnityModuleSheaf n) ≅
      X.finiteEtaleTateLine n Λ hΛ :=
  (presheafToSheaf _ _).mapIso (rootsOfUnityExtendScalarsIso Λ X n _ _)

variable [NeZero (ringChar Λ)] {X} [HasInvertibleExponent Λ X]

/-- The Tate object `Λ_X(1) ∈ D(X_ét, Λ)` of a ring `Λ` of characteristic `n` is the finite
étale Tate line `Scheme.finiteEtaleTateLine` placed in degree zero. -/
noncomputable def tateObjectOneIsoFiniteEtaleTateLine :
    tateObject Λ X 1 ≅ (DerivedCategory.singleFunctor _ 0).obj
      (X.finiteEtaleTateLine n Λ (CharP.cast_eq_zero Λ n)) :=
  tateTwistObjectOneIsoExtendScalarsAlong Λ n ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
    (extendScalarsAlongRootsOfUnityIsoFiniteEtaleTateLine Λ X n _)

end Etale

end AlgebraicGeometry
