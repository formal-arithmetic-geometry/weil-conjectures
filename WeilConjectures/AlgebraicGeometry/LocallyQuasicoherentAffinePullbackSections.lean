/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.LinearAlgebra.TensorProduct.Map
import WeilConjectures.AlgebraicGeometry.Modules.PullbackTilde
import WeilConjectures.AlgebraicGeometry.ModulePullbackAffineChartUnit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-! # Affine pullback sections from local quasi-coherence

## References

* [Stacks, Tag 01I7](https://stacks.math.columbia.edu/tag/01I7)
* [Stacks, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
* [Stacks, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks, Tag 0097](https://stacks.math.columbia.edu/tag/0097)
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory Opposite
open scoped TensorProduct
namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

-- Affine chart tensors and module-category scalar extensions need elaboration fuel.
private theorem tensorPullback_affine_sections_bijective_of_chart
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.affineOpens) (U : X.affineOpens)
    (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    letI : Algebra Γ(Y, V.val) Γ(X, U.val) := (f.appLE V.val U.val hUV).hom.toAlgebra
    letI : ∀ G : Y.Modules, Module Γ(Y, V.val) Γ((tensorPullback f).obj G, U.val) :=
      fun G ↦ Module.compHom Γ((tensorPullback f).obj G, U.val)
        (f.appLE V.val U.val hUV).hom
    ∀ (G : Y.Modules) (_ : (G.restrict V.property.fromSpec).IsQuasicoherent)
      (c : (Γ(G, V.val) ⊗[Γ(Y, V.val)] Γ(X, U.val)) →ₗ[Γ(Y, V.val)]
        Γ((tensorPullback f).obj G, U.val)),
      (∀ (s : Γ(G, V.val)) (b : Γ(X, U.val)),
        c (s ⊗ₜ[Γ(Y, V.val)] b) =
          b • ((tensorPullback f).obj G).presheaf.map (homOfLE hUV).op
            (((Classical.choose (exists_tensorPullbackAdjunction f)).unit.app G).val.app
              (op V.val) s)) → Function.Bijective c := by
  classical
  dsimp only
  intro G hN c hc
  let := hN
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

end Scheme.Modules

/-- Tensor pullback sections need quasi-coherence only on the affine target open.
(Stacks, Tags 01I9, 0096, 0097) -/
theorem exists_locallyQuasicoherent_affine_pullback_sections
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsAffineHom i]
    (U : Y.affineOpens) (G : Y.Modules) (hG : (G.restrict U.val.ι).IsQuasicoherent) :
    letI : Algebra Γ(Y, U.val) Γ(Z, i ⁻¹ᵁ U.val) := (i.app U.val).hom.toAlgebra
    ∃ e : (Γ(Z, i ⁻¹ᵁ U.val) ⊗[Γ(Y, U.val)] G.val.obj (op U.val)) ≃ₗ[Γ(Z, i ⁻¹ᵁ U.val)]
        ((Scheme.Modules.tensorPullback i).obj G).val.obj (op (i ⁻¹ᵁ U.val)),
      ∀ (b : Γ(Z, i ⁻¹ᵁ U.val)) (s : G.val.obj (op U.val)),
        e (b ⊗ₜ[Γ(Y, U.val)] s) = b •
          (show ((Scheme.Modules.tensorPullback i).obj G).val.obj (op (i ⁻¹ᵁ U.val)) from
            ((Classical.choose (Scheme.Modules.exists_tensorPullbackAdjunction i)).unit.app
            G).val.app (op U.val) s) := by
  classical
  dsimp only
  let : Algebra Γ(Y, U.val) Γ(Z, i ⁻¹ᵁ U.val) := (i.app U.val).hom.toAlgebra
  let V : Z.affineOpens := ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩
  let hUV : V.val ≤ i ⁻¹ᵁ U.val := le_rfl
  have happ : i.appLE U.val V.val hUV = i.app U.val := by
    simp [Scheme.Hom.appLE, V]
  have : (G.restrict U.val.ι).IsQuasicoherent := hG
  have hN : (G.restrict U.property.fromSpec).IsQuasicoherent := by
    let H := G.restrict U.val.ι
    have : H.IsQuasicoherent := hG
    have : (H.restrict U.property.isoSpec.inv).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_restrictFunctor U.property.isoSpec.inv H
    exact (SheafOfModules.isQuasicoherent (Spec Γ(Y, U.val)).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorComp U.property.isoSpec.inv U.val.ι).app G).symm
      (show (H.restrict U.property.isoSpec.inv).IsQuasicoherent from inferInstance)
  let : Module Γ(Y, U.val)
      (((Scheme.Modules.tensorPullback i).obj G).val.obj (op V.val)) :=
    Module.compHom _ (i.app U.val).hom
  let η := (Classical.choose (Scheme.Modules.exists_tensorPullbackAdjunction i)).unit.app G
  let unit : G.val.obj (op U.val) →ₗ[Γ(Y, U.val)]
      ((Scheme.Modules.tensorPullback i).obj G).val.obj (op V.val) :=
    { toFun := fun s ↦ η.val.app (op U.val) s
      map_add' := by intro s t; exact (η.val.app (op U.val)).hom.map_add s t
      map_smul' := by intro a s; exact (η.val.app (op U.val)).hom.map_smul a s }
  let c : (G.val.obj (op U.val) ⊗[Γ(Y, U.val)] Γ(Z, V.val)) →ₗ[Γ(Y, U.val)]
      ((Scheme.Modules.tensorPullback i).obj G).val.obj (op V.val) :=
    TensorProduct.lift (LinearMap.mk₂ Γ(Y, U.val)
    (fun s b ↦ b • unit s)
    (by intros; simp [smul_add])
    (by
      intro a s b
      rw [unit.map_smul]
      change b • ((i.app U.val).hom a • unit s) =
        (i.app U.val).hom a • (b • unit s)
      exact smul_comm _ _ _)
    (by intros; simp [add_smul])
    (by intro a s b; exact mul_smul _ _ _))
  have hc (s : G.val.obj (op U.val)) (b : Γ(Z, V.val)) :
      c (s ⊗ₜ[Γ(Y, U.val)] b) = b • unit s := TensorProduct.lift.tmul _ _
  have hbij : Function.Bijective c := by
    have H := Scheme.Modules.tensorPullback_affine_sections_bijective_of_chart i U V hUV
    dsimp only at H
    rw [happ] at H
    apply H G hN c
    intro s b
    change c (s ⊗ₜ[Γ(Y, U.val)] b) = b •
      ((Scheme.Modules.tensorPullback i).obj G).presheaf.map (𝟙 _) (unit s)
    rw [((Scheme.Modules.tensorPullback i).obj G).presheaf.map_id]
    exact hc s b
  let q : (Γ(Z, V.val) ⊗[Γ(Y, U.val)] G.val.obj (op U.val)) →ₗ[Γ(Z, V.val)]
      ((Scheme.Modules.tensorPullback i).obj G).val.obj (op V.val) :=
    { toFun := fun x ↦ c (TensorProduct.comm Γ(Y, U.val) _ _ x)
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro b x
        induction x using TensorProduct.inductionOn with
        | tmul d s =>
          simp only [TensorProduct.smul_tmul', TensorProduct.comm_tmul, hc,
            smul_eq_mul, mul_smul, RingHom.id_apply]
        | add x y hx hy => simp_all only [map_add, smul_add] }
  refine ⟨LinearEquiv.ofBijective q
    (hbij.comp (TensorProduct.comm Γ(Y, U.val) _ _).bijective), ?_⟩
  intro b s
  exact hc s b

end AlgebraicGeometry
