/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.IdealModuleProductStalk
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import WeilConjectures.AlgebraicGeometry.QuasiCoherentTensorProductAffineSections
import WeilConjectures.AlgebraicGeometry.Modules.QuasiCoherentCokernelImage
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.Cech
import WeilConjectures.AlgebraicGeometry.Modules.QuasicoherentCokernel

/-! # Image of multiplication restricted to an ideal multiple of a tensor product

## References

* Stacks Project, Tag 01YB
-/

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace AlgebraicGeometry.Scheme.Modules

open MonoidalCategory in
open scoped TensorProduct in
set_option backward.isDefEq.respectTransparency false in
open Opposite in
/-- Affine ranges of ideal products after an arbitrary module morphism. -/
private theorem restricted_product_affine {X : Scheme.{u}} {K N : X.Modules}
    (i : K ⟶ SheafOfModules.unit X.ringCatSheaf) (M : X.Modules) (φ : M ⟶ N)
    [K.IsQuasicoherent] [M.IsQuasicoherent] :
    (idealModuleProduct i M).IsQuasicoherent ∧ ∀ U : X.affineOpens,
      LinearMap.range ((idealModuleProductι i M ≫ φ).val.app (op U.val)).hom =
        (LinearMap.range (i.val.app (op U.val)).hom : Ideal Γ(X, U.val)) •
          (LinearMap.range (φ.val.app (op U.val)).hom :
            Submodule Γ(X, U.val) Γ(N, U.val)) := by
  constructor
  · let : MonoidalCategory X.Modules := SheafOfModules.monoidalCategory X.sheaf
    have := (quasiCoherent_tensor_product_affine_sections K M).1
    let a := i ▷ M ≫ (λ_ M).hom
    have := isQuasicoherent_cokernel a
    have := isQuasicoherent_kernel (cokernel.π a)
    exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Abelian.imageIsoImage a) inferInstance
  · intro U
    have hm : Set.range ((idealModuleProductι i M).app U.val) =
        {s | s ∈ (LinearMap.range (i.val.app (op U.val)).hom : Ideal Γ(X, U.val)) •
          (⊤ : Submodule Γ(X, U.val) Γ(M, U.val))} := by
      let : MonoidalCategory X.Modules := SheafOfModules.monoidalCategory X.sheaf
      let a := i ▷ M ≫ (λ_ M).hom
      have := (quasiCoherent_tensor_product_affine_sections K M).1
      have ht := (quasiCoherent_tensor_product_affine_sections K M).2 U.val U.property
      let I : Ideal Γ(X, U.val) := LinearMap.range (i.val.app (op U.val)).hom
      have hp (s : Γ(K, U.val)) (t : Γ(M, U.val)) :
          a.app U.val (tensorSectionsMap K M U.val (s ⊗ₜ t)) =
            (show Γ(X, U.val) from i.app U.val s) • t := by
        rw [tensorSectionsMap_tmul]
        change (λ_ M).hom.app U.val ((i ▷ M).app U.val (tmulSection s t)) = _
        rw [whiskerRight_app_tmulSection, leftUnitor_hom_app_tmulSection']
        rfl
      have ha : LinearMap.range (a.val.app (op U.val)).hom =
          I • (⊤ : Submodule Γ(X, U.val) Γ(M, U.val)) := by
        apply le_antisymm
        · rintro _ ⟨z, rfl⟩
          obtain ⟨w, rfl⟩ := ht.2 z
          induction w using TensorProduct.inductionOn with
          | tmul s t =>
            change a.app U.val (tensorSectionsMap K M U.val (s ⊗ₜ t)) ∈ I • ⊤
            rw [hp]
            exact Submodule.smul_mem_smul ⟨s, rfl⟩ (Submodule.mem_top)
          | add x y hx hy =>
            simp only [map_add]
            exact Submodule.add_mem _ hx hy
        · apply Submodule.smul_le.mpr
          intro r hr t _
          obtain ⟨s, rfl⟩ := hr
          exact ⟨tensorSectionsMap K M U.val (s ⊗ₜ t), hp s t⟩
      have hb := (quasiCoherent_cokernel_image a).2.2.2.2.2.2.2.2 U
      have hi : Set.range ((idealModuleProductι i M).app U.val) =
          Set.range ((Abelian.image.ι a).app U.val) := by
        let e := Abelian.imageIsoImage a
        ext s
        constructor
        · rintro ⟨t, rfl⟩
          refine ⟨e.inv.app U.val t, ?_⟩
          have h : e.inv ≫ Abelian.image.ι a = image.ι a := by
            calc
              _ = e.inv ≫ e.hom ≫ image.ι a :=
                congrArg (fun f ↦ e.inv ≫ f)
                  (Abelian.imageIsoImage_hom_comp_image_ι a).symm
              _ = _ := by simp
          exact congrArg (fun f ↦ f.app U.val t) h
        · rintro ⟨t, rfl⟩
          refine ⟨e.hom.app U.val t, ?_⟩
          exact congrArg (fun f ↦ f.app U.val t)
            (Abelian.imageIsoImage_hom_comp_image_ι a)
      rw [hi, hb.1]
      exact congrArg (fun P : Submodule Γ(X, U.val) Γ(M, U.val) ↦ (P : Set Γ(M, U.val))) ha
    have hm' : LinearMap.range ((idealModuleProductι i M).val.app (op U.val)).hom =
        (LinearMap.range (i.val.app (op U.val)).hom : Ideal Γ(X, U.val)) •
          (⊤ : Submodule Γ(X, U.val) Γ(M, U.val)) := SetLike.coe_injective hm
    change LinearMap.range ((φ.val.app (op U.val)).hom.comp
      ((idealModuleProductι i M).val.app (op U.val)).hom) = _
    rw [LinearMap.range_comp, hm', Submodule.map_smul'', Submodule.map_top]


set_option backward.isDefEq.respectTransparency false in
open Opposite in
/-- All powers of an arbitrary quasi-coherent ideal inclusion, including power zero. -/
private theorem restricted_powers_affine {X : Scheme.{u}} {K : X.Modules}
    (i : K ⟶ SheafOfModules.unit X.ringCatSheaf) [K.IsQuasicoherent] (n : ℕ) :
    (idealSheafPower i n).1.IsQuasicoherent ∧ ∀ U : X.affineOpens,
      (LinearMap.range ((idealSheafPower i n).2.val.app (op U.val)).hom :
        Ideal Γ(X, U.val)) = (LinearMap.range (i.val.app (op U.val)).hom : Ideal Γ(X, U.val)) ^ n
        := by
  have hqc (n : ℕ) : (idealSheafPower i n).1.IsQuasicoherent := by
    induction n using Nat.twoStepInduction with
    | zero => exact SheafOfModules.isQuasicoherent_unit (R := X.ringCatSheaf)
    | one => assumption
    | more n _ ih => exact (restricted_product_affine i _ (𝟙 _)).1
  refine ⟨hqc n, ?_⟩
  intro U
  induction n with
  | zero =>
    change LinearMap.range (LinearMap.id : Γ(X, U.val) →ₗ[Γ(X, U.val)] Γ(X, U.val)) = _
    simp
  | succ n ih =>
    cases n with
    | zero => simp [idealSheafPower]
    | succ n =>
      have := hqc (n + 1)
      change LinearMap.range
        (((idealSheafPower i (n + 1)).2.val.app (op U.val)).hom.comp
          ((idealModuleProductι i
            (idealSheafPower i (n + 1)).1).val.app (op U.val)).hom) = _
      have hp := (restricted_product_affine i (idealSheafPower i (n + 1)).1 (𝟙 _)).2 U
      change LinearMap.range
        ((idealModuleProductι i (idealSheafPower i (n + 1)).1).val.app (op U.val)).hom =
        (LinearMap.range (i.val.app (op U.val)).hom : Ideal Γ(X, U.val)) •
          LinearMap.range (LinearMap.id : Γ((idealSheafPower i (n + 1)).1, U.val) →ₗ[Γ(X, U.val)]
            Γ((idealSheafPower i (n + 1)).1, U.val)) at hp
      rw [LinearMap.range_id] at hp
      rw [LinearMap.range_comp, hp, Submodule.map_smul'', Submodule.map_top, ih,
        Ideal.smul_eq_mul]
      exact (pow_succ'
        (LinearMap.range (i.val.app (op U.val)).hom : Ideal Γ(X, U.val)) (n + 1)).symm

open Opposite in
/-- Transfer the affine range formula to any isomorphic image presentation. -/
private theorem restricted_image_range_affine {X : Scheme.{u}} {M N P : X.Modules}
    (φ : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (j : P ⟶ N) (e₀ : P ≅ image φ) (hj : e₀.hom ≫ image.ι φ = j)
    (U : X.affineOpens) :
    Set.range (j.app U.val) = Set.range (φ.app U.val) := by
  have h₀ : Set.range (j.app U.val) = Set.range ((image.ι φ).app U.val) := by
    rw [← hj, Modules.Hom.comp_app]
    exact (Modules.appLinearEquivOfIso e₀ U.val).surjective.range_comp _
  rw [h₀]
  let e := Abelian.imageIsoImage φ
  have he : Function.Surjective (e.hom.app U.val) :=
    (Modules.appLinearEquivOfIso e U.val).surjective
  have hf : e.hom ≫ image.ι φ = Abelian.image.ι φ :=
    Abelian.imageIsoImage_hom_comp_image_ι φ
  have hr : Set.range ((image.ι φ).app U.val) =
      Set.range ((Abelian.image.ι φ).app U.val) := by
    rw [← hf, Modules.Hom.comp_app]
    ext s
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨a, rfl⟩ := he t
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.hom.app U.val a, rfl⟩
  exact hr.trans ((Modules.quasiCoherent_cokernel_image φ).2.2.2.2.2.2.2.2 U).1

open Opposite in
/-- Sheaf separatedness detects a zero morphism on any topological basis. -/
private theorem restricted_hom_zero_of_basis {X : Scheme.{u}} {M N : X.Modules}
    (B : Set X.Opens) (hB : TopologicalSpace.IsTopologicalBasis
      ((fun V : X.Opens ↦ (V : Set X)) '' B))
    (φ : M ⟶ N) (h : ∀ V : B, ∀ s : Γ(M, V.val), φ.app V.val s = 0) :
    φ = 0 := by
  apply Modules.hom_ext
  intro W
  ext s
  change φ.app W s = 0
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩
    (fun i : {V : B // V.val ≤ W} ↦ i.val.val) W
    (fun i ↦ homOfLE i.property) ?_ _ _ ?_
  · intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      hB.exists_subset_of_mem_open hx W.is_open'
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩
  · intro i
    rw [← Modules.Hom.app_presheaf_map, map_zero]
    exact h i.val _

open Opposite in
/-- Factor an inclusion through a monomorphism by vanishing of its cokernel projection. -/
private theorem restricted_subobject_le_of_basis_range {X : Scheme.{u}} {M N P : X.Modules}
    (B : Set X.Opens) (hB : TopologicalSpace.IsTopologicalBasis
      ((fun V : X.Opens ↦ (V : Set X)) '' B))
    (i : M ⟶ P) (j : N ⟶ P) [Mono i] [Mono j]
    (h : ∀ V : B, Set.range (i.app V.val) ⊆ Set.range (j.app V.val)) :
    Subobject.mk i ≤ Subobject.mk j := by
  have hz : i ≫ cokernel.π j = 0 := by
    apply restricted_hom_zero_of_basis B hB
    intro V s
    obtain ⟨t, ht⟩ := h V ⟨s, rfl⟩
    change (cokernel.π j).app V.val (i.app V.val s) = 0
    rw [← ht]
    exact congrArg (fun q ↦ q.app V.val t) (cokernel.condition j)
  let k : M ⟶ Abelian.image j := kernel.lift (cokernel.π j) i hz
  let l : M ⟶ N := k ≫ inv (Abelian.factorThruImage j)
  apply Subobject.mk_le_mk_of_comm l
  change k ≫ inv (Abelian.factorThruImage j) ≫ j = i
  calc
    k ≫ inv (Abelian.factorThruImage j) ≫ j =
        k ≫ inv (Abelian.factorThruImage j) ≫
          Abelian.factorThruImage j ≫ Abelian.image.ι j :=
      congrArg (fun q ↦ k ≫ inv (Abelian.factorThruImage j) ≫ q)
        (Abelian.image.fac j).symm
    _ = k ≫ Abelian.image.ι j := by rw [IsIso.inv_hom_id_assoc]
    _ = i := kernel.lift_ι _ _ hz

set_option backward.isDefEq.respectTransparency false in
/-- The image of `I^m` times tensor multiplication is the higher ideal product.
(Stacks, Tags 01YB, 01I8 and 01AH) -/
theorem ideal_tensor_restricted_multiplication_image
    {X : Scheme.{u}} (I : X.IdealSheafData) (H : X.Modules)
    [H.IsQuasicoherent] (n m : ℕ) :
    letI : MonoidalCategory X.Modules := SheafOfModules.monoidalCategory X.sheaf
    let T := (I ^ n).toModules ⊗ H
    let μ := (I ^ n).toModulesι ▷ H ≫ (λ_ H).hom
    let j := idealModuleProductι (idealSheafPower I.toModulesι m).2 T
    ∃ e : idealModuleProduct (I ^ (n + m)).toModulesι H ≅ image (j ≫ μ),
      e.hom ≫ image.ι (j ≫ μ) = idealModuleProductι (I ^ (n + m)).toModulesι H := by
  let : MonoidalCategory X.Modules := SheafOfModules.monoidalCategory X.sheaf
  let T := (I ^ n).toModules ⊗ H
  let μ : T ⟶ H := (I ^ n).toModulesι ▷ H ≫ (λ_ H).hom
  let j := idealModuleProductι (idealSheafPower I.toModulesι m).2 T
  let k := idealModuleProductι (I ^ (n + m)).toModulesι H
  have hIq (J : X.IdealSheafData) : J.toModules.IsQuasicoherent := by
    have := SheafOfModules.isQuasicoherent_unit (R := J.subscheme.ringCatSheaf)
    have := SheafOfModules.isQuasicoherent_unit (R := X.ringCatSheaf)
    have : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf)
        ((SheafOfModules.pushforward J.subschemeι.toRingCatSheafHom).obj
          (SheafOfModules.unit J.subscheme.ringCatSheaf)) :=
      by
        let f := J.subschemeι
        let F := SheafOfModules.unit J.subscheme.ringCatSheaf
        refine isQuasicoherent_of_forall_isAffineOpen _ (fun W hW g s ↦ ?_) (fun W hW g t ht ↦ ?_)
        · obtain ⟨n, t, ht⟩ := exists_map_eq_pow_smul_of_basicOpen_eq F
            (IsAffineOpen.preimage (U := W) hW f) (f.app W g)
            (f.preimage_basicOpen g).symm (f.preimage_mono (X.basicOpen_le g)) s
          refine ⟨n, t, ht.trans ?_⟩
          have h : f.app (X.basicOpen g) (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g) =
              J.subscheme.presheaf.map (homOfLE (f.preimage_mono (X.basicOpen_le g))).op
                (f.app W g) := by
            rw [← ConcreteCategory.comp_apply, f.naturality]
            rfl
          rw [← h, ← map_pow]
          rfl
        · obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_basicOpen_eq F
            (IsAffineOpen.preimage (U := W) hW f) (f.app W g)
            (f.preimage_basicOpen g).symm (f.preimage_mono (X.basicOpen_le g)) t ht
          rw [← map_pow] at hn
          exact ⟨n, hn⟩
    exact isQuasicoherent_kernel J.toPushforwardSubscheme
  have := hIq (I ^ n)
  have := (quasiCoherent_tensor_product_affine_sections (I ^ n).toModules H).1
  have := hIq I
  have := (restricted_powers_affine I.toModulesι m).1
  have := (restricted_product_affine (idealSheafPower I.toModulesι m).2 T (𝟙 _)).1
  have : Mono k := by dsimp [k, idealModuleProductι]; infer_instance
  have hr (U : X.affineOpens) :
      Set.range ((image.ι (j ≫ μ)).app U.val) = Set.range (k.app U.val) := by
    rw [restricted_image_range_affine (j ≫ μ) _ (Iso.refl _) (by simp) U]
    have hpow : (LinearMap.range
        ((idealSheafPower I.toModulesι m).2.val.app (Opposite.op U.val)).hom :
          Ideal Γ(X, U.val)) = I.ideal U ^ m := by
      have hI : (LinearMap.range (I.toModulesι.val.app (Opposite.op U.val)).hom :
          Ideal Γ(X, U.val)) = I.ideal U :=
        SetLike.coe_injective (I.range_toModulesι_app U)
      exact hI ▸ (restricted_powers_affine I.toModulesι m).2 U
    have hcomp : LinearMap.range ((j ≫ μ).val.app (Opposite.op U.val)).hom =
        I.ideal U ^ m • (LinearMap.range (μ.val.app (Opposite.op U.val)).hom :
          Submodule Γ(X, U.val) Γ(H, U.val)) := by
      have hp := (restricted_product_affine (idealSheafPower I.toModulesι m).2 T μ).2 U
      simpa only [hpow] using hp
    have hprod (J : X.IdealSheafData) :
        LinearMap.range ((idealModuleProductι J.toModulesι H).val.app
          (Opposite.op U.val)).hom =
          J.ideal U • (⊤ : Submodule Γ(X, U.val) Γ(H, U.val)) := by
      have := hIq J
      have hI : (LinearMap.range (J.toModulesι.val.app (Opposite.op U.val)).hom :
          Ideal Γ(X, U.val)) = J.ideal U :=
        SetLike.coe_injective (J.range_toModulesι_app U)
      have hp := (restricted_product_affine J.toModulesι H (𝟙 _)).2 U
      change LinearMap.range ((idealModuleProductι J.toModulesι H).val.app
          (Opposite.op U.val)).hom =
        (LinearMap.range (J.toModulesι.val.app (Opposite.op U.val)).hom : Ideal Γ(X, U.val)) •
          LinearMap.range (LinearMap.id : Γ(H, U.val) →ₗ[Γ(X, U.val)] Γ(H, U.val)) at hp
      simpa only [LinearMap.range_id, hI] using hp
    have hμ : LinearMap.range (μ.val.app (Opposite.op U.val)).hom =
        I.ideal U ^ n • (⊤ : Submodule Γ(X, U.val) Γ(H, U.val)) := by
      apply SetLike.coe_injective
      exact (restricted_image_range_affine μ _ (Iso.refl _) (by rfl) U).symm.trans
        (congrArg (fun P : Submodule Γ(X, U.val) Γ(H, U.val) ↦ (P : Set Γ(H, U.val)))
          (hprod (I ^ n)))
    have hk : LinearMap.range (k.val.app (Opposite.op U.val)).hom =
        I.ideal U ^ (n + m) • (⊤ : Submodule Γ(X, U.val) Γ(H, U.val)) := by
      exact hprod (I ^ (n + m))
    have hh : LinearMap.range ((j ≫ μ).val.app (Opposite.op U.val)).hom =
        LinearMap.range (k.val.app (Opposite.op U.val)).hom := by
      rw [hcomp, hμ, hk, ← Submodule.mul_smul, ← pow_add, Nat.add_comm m n]
    exact congrArg (fun P : Submodule Γ(X, U.val) Γ(H, U.val) ↦ (P : Set Γ(H, U.val))) hh
  have hs : Subobject.mk k = Subobject.mk (image.ι (j ≫ μ)) :=
    le_antisymm
      (restricted_subobject_le_of_basis_range _ X.isBasis_affineOpens k _ (fun U ↦ (hr U).ge))
      (restricted_subobject_le_of_basis_range _ X.isBasis_affineOpens _ k (fun U ↦ (hr U).le))
  refine ⟨Subobject.isoOfMkEqMk _ _ hs, ?_⟩
  exact Subobject.ofMkLEMk_comp hs.le

end AlgebraicGeometry.Scheme.Modules
