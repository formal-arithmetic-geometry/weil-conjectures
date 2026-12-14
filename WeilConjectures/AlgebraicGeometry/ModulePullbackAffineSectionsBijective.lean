/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module
public import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.LinearAlgebra.TensorProduct.Map
import WeilConjectures.AlgebraicGeometry.Modules.PullbackTilde
import WeilConjectures.AlgebraicGeometry.ModulePullbackAffineChartUnit
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Bijectivity of the affine tensor-sections map

## References

* [Stacks, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks, Tag 01IA](https://stacks.math.columbia.edu/tag/01IA)
* [Stacks, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
* [Stacks, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
* [Stacks, Tag 00A0](https://stacks.math.columbia.edu/tag/00A0)
-/

@[expose] public section
universe u
open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme.Modules
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Elaboration compares native tensor products with ModuleCat extension of scalars.
/-- Bijectivity of an `A`-linear map with the canonical affine pure-tensor formula. -/
theorem tensorPullback_affine_sections_bijective
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.affineOpens) (U : X.affineOpens)
    (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    letI : Algebra Γ(Y, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
    letI : ∀ G : Y.Modules, Module Γ(Y, V.val) Γ((tensorPullback f).obj G, U.val) :=
      fun G ↦ Module.compHom Γ((tensorPullback f).obj G, U.val)
        (f.appLE V.val U.val hUV).hom
    ∀ (G : Y.Modules) (_ : G.IsQuasicoherent)
      (c : (Γ(G, V.val) ⊗[Γ(Y, V.val)] Γ(X, U.val)) →ₗ[Γ(Y, V.val)]
        Γ((tensorPullback f).obj G, U.val)),
      (∀ (s : Γ(G, V.val)) (b : Γ(X, U.val)),
        c (s ⊗ₜ[Γ(Y, V.val)] b) =
          b • ((tensorPullback f).obj G).presheaf.map (homOfLE hUV).op
            (((Classical.choose (exists_tensorPullbackAdjunction f)).unit.app G).val.app
              (op V.val) s)) → Function.Bijective c := by
  classical
  dsimp only
  intro G hG c hc
  let := hG
  let : Algebra Γ(Y, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
  let : ∀ G : Y.Modules, Module Γ(Y, V.val) Γ((tensorPullback f).obj G, U.val) :=
    fun G ↦ Module.compHom Γ((tensorPullback f).obj G, U.val)
        (f.appLE V.val U.val hUV).hom
  let jV := V.property.fromSpec
  let jU := U.property.fromSpec
  let ρ := f.appLE V.val U.val hUV
  let ψ := Spec.map ρ
  have hsq : ψ ≫ jV = jU ≫ f := V.property.SpecMap_appLE_fromSpec f U.property hUV
  let N := G.restrict jV
  let eV := sectionsRestrictFromSpecLinearEquiv G V.property
  let eU := sectionsRestrictFromSpecLinearEquiv ((pullback f).obj G) U.property
  let adj₁ := (restrictAdjunction jV).comp (pullbackPushforwardAdjunction ψ)
  let adj₂ := (pullbackPushforwardAdjunction f).comp (restrictAdjunction jU)
  let rightIso : pushforward ψ ⋙ pushforward jV ≅ pushforward jU ⋙ pushforward f :=
    pushforwardComp ψ jV ≪≫ pushforwardCongr hsq ≪≫ (pushforwardComp jU f).symm
  let k : (restrictFunctor jV ⋙ pullback ψ) ≅ (pullback f ⋙ restrictFunctor jU) :=
    adj₁.leftAdjointUniq (adj₂.ofNatIsoRight rightIso.symm)
  let e₁ := pullbackSpecΓEquiv ρ N
  let e₂ := LinearEquiv.ofBijective (Hom.appSpecₗ (k.hom.app G) ⊤)
    (ConcreteCategory.bijective_of_isIso ((k.hom.app G).app ⊤))
  have he : Function.Bijective (fun x ↦ eU (e₂ (e₁ x))) :=
    eU.bijective.comp (e₂.bijective.comp e₁.bijective)
  let e₀ := (TensorProduct.congr eV.symm (LinearEquiv.refl Γ(Y, V.val) Γ(X, U.val))) ≪≫ₗ
    TensorProduct.comm Γ(Y, V.val) _ Γ(X, U.val)
  let e₀' := ModuleCat.tensorEquivExtendScalars Γ(Y, V.val) Γ(X, U.val)
    (moduleSpecΓFunctor.obj N)
  let k₀ := (Classical.choose (exists_tensorPullbackAdjunction f)).leftAdjointUniq
    (pullbackPushforwardAdjunction f)
  have h₀ := ConcreteCategory.bijective_of_isIso ((k₀.hom.app G).app U.val)
  have eqc (t : Γ(G, V.val) ⊗[Γ(Y, V.val)] Γ(X, U.val)) :
      ((k₀.hom.app G).app U.val) (c t) = eU (e₂ (e₁ (e₀' (e₀ t)))) := by
    induction t using TensorProduct.inductionOn with
    | tmul s b =>
      rw [hc, Hom.app_smul]
      change b • ((k₀.hom.app G).app U.val) _ =
        eU (e₂ (e₁ (e₀' (b ⊗ₜ[Γ(Y, V.val)] eV.symm s))))
      rw [show b ⊗ₜ[Γ(Y, V.val)] eV.symm s =
          b • ((1 : Γ(X, U.val)) ⊗ₜ[Γ(Y, V.val)] eV.symm s) by
        rw [TensorProduct.smul_tmul']; simp only [smul_eq_mul, mul_one]]
      rw [e₀'.map_smul, e₁.map_smul, e₂.map_smul, eU.map_smul]
      congr 1
      have ht : e₁ (e₀' ((1 : Γ(X, U.val)) ⊗ₜ[Γ(Y, V.val)] eV.symm s)) =
          (pullbackUnit ψ N).app ⊤ (eV.symm s) := by
        exact pullbackSpecΓEquiv_one_tmul ρ N (eV.symm s)
      rw [ht]
      have hk := affineChart_pullback_unit f V U hUV G s
      change _ = eU (((k.hom.app G).app ⊤)
        ((pullbackUnit ψ N).app ⊤ (eV.symm s)))
      rw [hk]
      have hn := (k₀.hom.app G).val.naturality (homOfLE hUV).op
      have hv := Adjunction.unit_leftAdjointUniq_hom_app
        (Classical.choose (exists_tensorPullbackAdjunction f))
        (pullbackPushforwardAdjunction f) G
      exact (congrArg (fun q ↦ q
        (((Classical.choose (exists_tensorPullbackAdjunction f)).unit.app G).val.app
          (op V.val) s)) hn).trans
        (congrArg (fun z ↦ ((pullback f).obj G).presheaf.map (homOfLE hUV).op z)
          (congrArg (fun q ↦ q.val.app (op V.val) s) hv))
    | add t t' ht ht' =>
      rw [c.map_add, (((k₀.hom.app G).app U.val).hom).map_add,
        e₀.map_add, e₀'.map_add, e₁.map_add, e₂.map_add, eU.map_add, ht, ht']
  have H := he.comp (e₀'.bijective.comp e₀.bijective)
  constructor
  · intro t t' ht
    apply H.injective
    exact (eqc t).symm.trans
      ((congrArg (fun z ↦ ((k₀.hom.app G).app U.val) z) ht).trans (eqc t'))
  · intro y
    obtain ⟨t, ht⟩ := H.surjective (((k₀.hom.app G).app U.val) y)
    exact ⟨t, h₀.injective ((eqc t).trans ht)⟩
end AlgebraicGeometry.Scheme.Modules
