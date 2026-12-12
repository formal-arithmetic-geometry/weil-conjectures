/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.CounitCoefficientChange
public import WeilConjectures.SmoothPurity.RationalAdjunction

/-!
# The integral smooth trace under a finite extension of coefficients

Let `E ⊆ F ⊆ ℚ̄_ℓ` be finite extensions of `ℚ_ℓ` and `f : X ⟶ Y` a morphism of separated
`k`-schemes of finite type, smooth of pure relative dimension `d`. For
`K ∈ Dᵇc(Y)⟦𝒪̲_E⟧` and a purity isomorphism `γ_f(K) : f^* K(d)[2d] ≅ f^! K`, the *smooth trace*
is `Tr_f(K) = ε_K ∘ Rf_!(γ_f(K)) : Rf_! f^* K(d)[2d] ⟶ K`
(`AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj.smoothTrace`).

The change of coefficients `𝒪_E ⟶ 𝒪_F` carries the trace over `𝒪_E` to the trace over `𝒪_F`
as soon as it carries the purity map over `𝒪_E` to the one over `𝒪_F`
(`AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj.map_smoothTrace`).

## Implementation notes

There is no extension of scalars `Dᵇc(-)⟦𝒪̲_E⟧ ⥤ Dᵇc(-)⟦𝒪̲_F⟧` in the repository yet, so the
change of coefficients `Ψ` and its comparisons with `Rf_!` and `Rf^!` are arguments, as in
`AlgebraicGeometry.Etale.map_smoothPurityTrace` for finite coefficients.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The *smooth trace* `Tr_f(K) : Rf_! f^* K(d)[2d] ⟶ K` with coefficients in `𝒪_E` attached to
a purity isomorphism `γ_f(K) : f^* K(d)[2d] ≅ f^! K`: the composite of `Rf_!(γ_f(K))` and the
counit of `Rf_! ⊣ Rf^!`. -/
noncomputable def smoothTrace (f : X ⟶ Y) (d : ℕ)
    {K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧}
    (γ : (twistedUpperStar ℓ E f d).obj K ≅ (boundedConstructibleUpperShriek ℓ E.val f).obj K) :
    (boundedConstructibleLowerShriek ℓ E.val f).obj ((twistedUpperStar ℓ E f d).obj K) ⟶ K :=
  (boundedConstructibleLowerShriek ℓ E.val f).map γ.hom ≫
    (boundedConstructibleUpperShriekAdjunction ℓ E.val f).counit.app K

/-- **The integral smooth trace is compatible with a finite extension of coefficients.** Let
`F ⊇ E` be a finite extension and `Ψ_X`, `Ψ_Y` the change of coefficients `𝒪_E ⟶ 𝒪_F`, with
comparison `ψ : Rf_{!,𝒪_E} ⋙ Ψ_Y ≅ Ψ_X ⋙ Rf_{!,𝒪_F}` for `Rf_!` and `vS` for `f^!` carrying the
counit of `Rf_! ⊣ Rf^!` over `𝒪_E` to the one over `𝒪_F` (`hS`). If `vS` carries
`Ψ_X γ_{f,𝒪_E}(K)` to `γ_{f,𝒪_F}(Ψ_Y K)`, the sources being identified by `v₀` (`hγ`), then `ψ`
carries `Ψ_Y Tr_{f,𝒪_E}(K)` to `Tr_{f,𝒪_F}(Ψ_Y K)`. -/
theorem map_smoothTrace (F : PadicAlgCl.FiniteIntermediateField ℓ) (f : X ⟶ Y) (d : ℕ)
    (ΨX : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧ ⥤
      Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ F.val⟧)
    (ΨY : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧ ⥤
      Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ F.val⟧)
    (ψ : boundedConstructibleLowerShriek ℓ E.val f ⋙ ΨY ≅
      ΨX ⋙ boundedConstructibleLowerShriek ℓ F.val f)
    {K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧}
    (γ : (twistedUpperStar ℓ E f d).obj K ≅ (boundedConstructibleUpperShriek ℓ E.val f).obj K)
    (γ' : (twistedUpperStar ℓ F f d).obj (ΨY.obj K) ≅
      (boundedConstructibleUpperShriek ℓ F.val f).obj (ΨY.obj K))
    (v₀ : ΨX.obj ((twistedUpperStar ℓ E f d).obj K) ≅ (twistedUpperStar ℓ F f d).obj (ΨY.obj K))
    (vS : ΨX.obj ((boundedConstructibleUpperShriek ℓ E.val f).obj K) ≅
      (boundedConstructibleUpperShriek ℓ F.val f).obj (ΨY.obj K))
    (hS : (boundedConstructibleLowerShriek ℓ F.val f).map vS.hom ≫
        (boundedConstructibleUpperShriekAdjunction ℓ F.val f).counit.app (ΨY.obj K) =
      ψ.inv.app _ ≫ ΨY.map ((boundedConstructibleUpperShriekAdjunction ℓ E.val f).counit.app K))
    (hγ : ΨX.map γ.hom ≫ vS.hom = v₀.hom ≫ γ'.hom) :
    ΨY.map (smoothTrace ℓ E f d γ) =
      ψ.hom.app _ ≫ (boundedConstructibleLowerShriek ℓ F.val f).map v₀.hom ≫
        smoothTrace ℓ F f d γ' :=
  Adjunction.map_map_comp_counit_app _ _ ΨX ΨY ψ γ.hom γ'.hom v₀.hom vS.hom hS hγ

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
