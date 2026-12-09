/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.RationalAdjunction
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Trace
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperShriekCanonical
public import WeilConjectures.CategoryTheory.PurityCoefficientChangeTransposition

/-!
# Finite reductions of the integral smooth trace

Let `f : X ⟶ Y` be smooth of pure relative dimension `d` between separated `k`-schemes of
finite type, and let `γ_{f,𝒪_E} : f^* K(d)[2d] ≅ f^! K` be an integral purity isomorphism. Its
trace is `Tr_{f,𝒪_E}(K) = ε_f ∘ Rf_!(γ_{f,𝒪_E}(K))`. For a change of coefficients `Ψ` from
`𝒪_E` to a finite coefficient ring `A`, with comparison `ψ` for `Rf_!` and the exceptional
comparison for `f^!` its transpose, we show that if `Ψ` carries `γ_{f,𝒪_E}(K)` to the finite
purity map `γ_{f,A}(Ψ K)`, then it carries `Tr_{f,𝒪_E}(K)` to the finite smooth trace
`Tr_{f,A}(Ψ K)`.

## Main statements

- `AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj.map_trace_eq_smoothPurityTrace`:
  the statement for an arbitrary change of coefficients to a finite ring.
- `AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj.etaleReduction_map_trace`:
  the reduction `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`, read on the étale site, with its canonical comparisons.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] (f : X ⟶ Y) (d : ℕ)

/-- **The integral smooth trace reduces to the finite smooth trace.** Let
`Ψ : Dᵇc(-)⟦𝒪̲_E⟧ ⥤ D(-_ét, A)` be a change of coefficients to a finite ring `A`, with comparison
`ψ : Rf_! ⋙ Ψ_Y ≅ Ψ_X ⋙ Rf_!`, and let the exceptional comparison `β : (f^! K)_A ⟶ f^!(K_A)` be
its transpose under `Rf_! ⊣ f^!` (`hβ`). If `β` carries the scalar extension of the integral
purity map `γ(K)` to the finite purity map `γ'`, the sources being identified by `v₀`, then
`Ψ` carries the integral trace `ε_f ∘ Rf_!(γ(K))` to the finite smooth trace of `γ'`, read through
`ψ` and `v₀`. -/
theorem map_trace_eq_smoothPurityTrace {A : Type (u + 1)} [CommRing A] [Finite A]
    [Etale.HasTateTwist A] [HasCompactification f.left]
    (ΨX : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧ ⥤
      DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} A)))
    (ΨY : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧ ⥤
      DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u + 1} A)))
    (ψ : boundedConstructibleLowerShriek ℓ E.1 f ⋙ ΨY ≅
      ΨX ⋙ Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} A) f.left)
    (γ : twistedUpperStar ℓ E f d ≅ boundedConstructibleUpperShriek ℓ E.1 f)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (γ' : (Etale.twistShift A X.left d).obj
        (L(Etale.upperStar (ModuleCat.{u + 1} A) f.left).obj (ΨY.obj K)) ≅
      (Etale.rightDerivedUpperShriek A f.left).obj (ΨY.obj K))
    (v₀ : ΨX.obj ((twistedUpperStar ℓ E f d).obj K) ≅ (Etale.twistShift A X.left d).obj
      (L(Etale.upperStar (ModuleCat.{u + 1} A) f.left).obj (ΨY.obj K)))
    (β : boundedConstructibleUpperShriek ℓ E.1 f ⋙ ΨX ⟶
      ΨY ⋙ Etale.rightDerivedUpperShriek A f.left)
    (hβ : mateEquiv (boundedConstructibleUpperShriekAdjunction ℓ E.1 f)
      (Etale.rightDerivedUpperShriekAdjunction A f.left) (TwoSquare.mk _ _ _ _ ψ.inv) = β)
    (hγ : ΨX.map (γ.hom.app K) ≫ β.app K = v₀.hom ≫ γ'.hom) :
    ΨY.map ((boundedConstructibleLowerShriek ℓ E.1 f).map (γ.hom.app K) ≫
        (boundedConstructibleUpperShriekAdjunction ℓ E.1 f).counit.app K) =
      ψ.hom.app _ ≫ (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} A) f.left).map v₀.hom ≫
        Etale.smoothPurityTrace A d f.left γ' := by
  subst hβ
  exact purityCoefficientChange_trace (boundedConstructibleUpperShriekAdjunction ℓ E.1 f)
    (Etale.rightDerivedUpperShriekAdjunction A f.left) ψ γ K γ' v₀.hom hγ

/-- **The integral smooth trace reduces modulo `ℓⁿ`.** For the reduction
`𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ` read on the étale site, with its canonical comparison for `Rf_!` and the
exceptional comparison `etaleReductionUpperShriekIso`: if the reduction of the integral purity
map `γ(K)` is the finite purity map `γ'`, the sources being identified by `v₀`, then the
reduction of the integral trace `ε_f ∘ Rf_!(γ(K))` is the finite smooth trace of `γ'`. -/
theorem etaleReduction_map_trace (n : ℕ) [Etale.HasTateTwist (integersModPowCoeff.{u} ℓ E.1 n)]
    (γ : twistedUpperStar ℓ E f d ≅ boundedConstructibleUpperShriek ℓ E.1 f)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (γ' : have := HasCompactification.of_over f
      (Etale.twistShift (integersModPowCoeff.{u} ℓ E.1 n) X.left d).obj
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) f.left).obj
          ((etaleReduction ℓ E.1 n Y).obj K)) ≅
      (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.1 n) f.left).obj
        ((etaleReduction ℓ E.1 n Y).obj K))
    (v₀ : (etaleReduction ℓ E.1 n X).obj ((twistedUpperStar ℓ E f d).obj K) ≅
      (Etale.twistShift (integersModPowCoeff.{u} ℓ E.1 n) X.left d).obj
        (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) f.left).obj
          ((etaleReduction ℓ E.1 n Y).obj K)))
    (hγ : (etaleReduction ℓ E.1 n X).map (γ.hom.app K) ≫
        (etaleReductionUpperShriekIso ℓ E.1 n f).hom.app K = v₀.hom ≫ γ'.hom) :
    have := HasCompactification.of_over f
    (etaleReduction ℓ E.1 n Y).map ((boundedConstructibleLowerShriek ℓ E.1 f).map (γ.hom.app K) ≫
        (boundedConstructibleUpperShriekAdjunction ℓ E.1 f).counit.app K) =
      (etaleReductionLowerShriekIsoOfCompactification ℓ E.1 n
          (compactificationOverField f)).hom.app _ ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
          f.left).map v₀.hom ≫
        Etale.smoothPurityTrace (integersModPowCoeff.{u} ℓ E.1 n) d f.left γ' :=
  have := HasCompactification.of_over f
  map_trace_eq_smoothPurityTrace ℓ E f d (etaleReduction ℓ E.1 n X) (etaleReduction ℓ E.1 n Y)
    (etaleReductionLowerShriekIsoOfCompactification ℓ E.1 n (compactificationOverField f)) γ K γ' v₀
    (etaleReductionUpperShriekIso ℓ E.1 n f).hom (etaleReductionUpperShriekIso_hom ℓ E.1 n f).symm
    hγ

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
