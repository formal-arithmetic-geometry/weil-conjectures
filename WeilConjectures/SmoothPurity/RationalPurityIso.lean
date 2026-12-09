/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.IntegralPurityIso

/-!
# The smooth purity isomorphism with coefficients in `E`

Let `f : X ⟶ Y` be a morphism of separated `k`-schemes of finite type which is smooth of pure
relative dimension `d`, and `E ⊆ ℚ̄_ℓ` a finite extension of `ℚ_ℓ`. This file specifies the
purity isomorphism, natural in `K ∈ Dᵇc(Y)⟦E̲⟧`,
```
γ_{f,E}(K) : f_E^* K (d)[2d] ≅ f^!_E K
```
(`ProEtale.CondensedRing.ContinuousMapRingObj.smoothPurityIso`), obtained by inverting `ℓ` in
the integral purity isomorphism `γ_{f,𝒪_E}` (`PadicIntegersRingObj.smoothPurityIso`): the
extension of scalars `T : Dᵇc(-)⟦𝒪̲_E⟧ ⥤ Dᵇc(-)⟦E̲⟧` is a localization functor, and
`γ_{f,E}` is the unique isomorphism with `γ_{f,E}(T K) = T(γ_{f,𝒪_E}(K))` after the coefficient
comparisons for the twisted pullbacks and for `f^!`.

This last property is the compatibility of purity with the change of coefficients `𝒪_E ⟶ E`
(`ProEtale.CondensedRing.ContinuousMapRingObj.smoothPurityIso_hom_app_extendScalars`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.ContinuousMapRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

variable (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]

/-- The integral purity isomorphism `γ_{f,𝒪_E}` with `ℓ` inverted, as an isomorphism
`T_Y ⋙ f_E^*(-)(d)[2d] ≅ T_Y ⋙ f^!_E` of functors on `Dᵇc(Y)⟦𝒪̲_E⟧`. -/
noncomputable def smoothPurityIsoExtendScalars :
    boundedConstructibleExtendScalars Y.left ℓ E ⋙ twistedUpperStar ℓ E f d ≅
      boundedConstructibleExtendScalars Y.left ℓ E ⋙ boundedConstructibleUpperShriek ℓ E f :=
  (twistedUpperStarExtendScalarsIso ℓ E f d).symm ≪≫
    Functor.isoWhiskerRight (PadicIntegersRingObj.smoothPurityIso ℓ E f d) _ ≪≫
      boundedConstructibleUpperShriekExtendScalarsIso ℓ E f

/-- **Smooth purity with coefficients in `E`**: the isomorphism
`γ_{f,E}(K) : f_E^* K (d)[2d] ≅ f^!_E K`, natural in `K ∈ Dᵇc(Y)⟦E̲⟧`, obtained from the integral
purity isomorphism `γ_{f,𝒪_E}` by inverting `ℓ`. -/
noncomputable def smoothPurityIso :
    twistedUpperStar ℓ E f d ≅ boundedConstructibleUpperShriek ℓ E f :=
  haveI := noetherianSpace_left_of_over Y
  (Localization.whiskeringLeftFunctor' (boundedConstructibleExtendScalars Y.left ℓ E)
    (Rationalization.W (Submonoid.powers (ℓ : ℤ))
      (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)) _).preimageIso
    (smoothPurityIsoExtendScalars ℓ E f d)

lemma whiskerLeft_smoothPurityIso_hom :
    Functor.whiskerLeft (boundedConstructibleExtendScalars Y.left ℓ E)
        (smoothPurityIso ℓ E f d).hom =
      (smoothPurityIsoExtendScalars ℓ E f d).hom := by
  have := noetherianSpace_left_of_over Y
  exact (Localization.whiskeringLeftFunctor' (boundedConstructibleExtendScalars Y.left ℓ E)
    (Rationalization.W (Submonoid.powers (ℓ : ℤ))
      (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)) _).map_preimage
    (smoothPurityIsoExtendScalars ℓ E f d).hom

/-- **Compatibility of purity with inverting `ℓ`**: for `K ∈ Dᵇc(Y)⟦𝒪̲_E⟧`, the exceptional
coefficient comparison `(f^!_{𝒪_E} K)_E ≅ f^!_E (K_E)` carries `(γ_{f,𝒪_E}(K))_E` to
`γ_{f,E}(K_E)`, the sources being identified by the coefficient comparison for the twisted
pullbacks. -/
theorem smoothPurityIso_hom_app_extendScalars
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧) :
    (twistedUpperStarExtendScalarsIso ℓ E f d).inv.app K ≫
        (boundedConstructibleExtendScalars X.left ℓ E).map
          ((PadicIntegersRingObj.smoothPurityIso ℓ E f d).hom.app K) ≫
        (boundedConstructibleUpperShriekExtendScalarsIso ℓ E f).hom.app K =
      (smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleExtendScalars Y.left ℓ E).obj K) :=
  (congrArg (fun α ↦ α.app K) (whiskerLeft_smoothPurityIso_hom ℓ E f d)).symm

end AlgebraicGeometry.ProEtale.CondensedRing.ContinuousMapRingObj
