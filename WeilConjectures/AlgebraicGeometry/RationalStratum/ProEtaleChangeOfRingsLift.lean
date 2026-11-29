/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalStratum.RationalStratumIntegralModelBasic

/-! # The universal property of change of rings on the pro-étale site

For a morphism `α : R₁ ⟶ R₂` of sheaves of commutative rings on a pro-étale site, the change of
rings `SheafOfModules.changeOfRings α M` is the sheafification of the sectionwise extension of
scalars. This file records its universal property, computed on pure tensors.

## Main definitions

* `changeOfRingsUnit`: the unit `m ↦ 1 ⊗ m`.
* `changeOfRingsLift`: the extension `s ⊗ m ↦ s • e m` of a morphism `e` into a restriction
  of scalars.

## Main statements

* `changeOfRingsLift_apply`, `changeOfRingsHom_apply`: the formulas on pure tensors.
* `changeOfRings_hom_ext`: morphisms out of a change of rings are determined on `1 ⊗ m`.
* `isIso_of_isIso_restrictScalars`: restriction of scalars reflects isomorphisms.
* `CategoryTheory.Limits.isIso_of_sequential_colimit_legs`: a morphism between two
  presentations of the colimit of a sequence of iterates, compatible with the legs, is an
  isomorphism.

## References

* Stacks Project, Tags 03EK and 03CY
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings

namespace AlgebraicGeometry.ProEtale

variable {T : Scheme.{u}} {R₁ R₂ : Sheaf (Scheme.ProEt.topology T) CommRingCat.{u + 1}}

/-- Two morphisms out of a sheafified presheaf of modules agree once they agree on the image
of the sheafification unit. -/
theorem sheafification_hom_ext {R : Sheaf (Scheme.ProEt.topology T) RingCat.{u + 1}}
    {P : PresheafOfModules.{u + 1} R.obj} {F : SheafOfModules.{u + 1} R}
    {f g : (PresheafOfModules.sheafification (𝟙 R.obj)).obj P ⟶ F}
    (h : ∀ (W : T.ProEt) (x : P.obj (op W)),
      f.val.app (op W) (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        P).app (op W) x) =
      g.val.app (op W) (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        P).app (op W) x)) :
    f = g := by
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext W x
  exact h W.unop x

set_option hygiene false in
local notation "𝓡" R => (sheafCompose (Scheme.ProEt.topology T)
  (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj R

set_option hygiene false in
local notation "𝓡map" α => (sheafCompose (Scheme.ProEt.topology T)
  (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α

/-- The restriction of the sectionwise change of rings on a pure tensor. -/
theorem changeOfRingsPresheaf_map_tmul (α : R₁ ⟶ R₂) (M : SheafOfModules.{u + 1} (𝓡 R₁))
    {W W' : T.ProEtᵒᵖ} (f : W ⟶ W') (s : R₂.obj.obj W) (m : M.val.obj W)
    (m' : M.val.obj W') (hm : M.val.map f m = m') :
    (SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} α M).map f
        (s ⊗ₜ[R₁.obj.obj W, (α.hom.app W).hom] m) =
      R₂.obj.map f s ⊗ₜ[R₁.obj.obj W', (α.hom.app W').hom] m' := by
  subst hm
  exact Classical.choose_spec (SheafOfModules.exists_changeOfRingsMap.{u, u + 1, u + 1} α M f) s m

/-- The sheafification unit of the sectionwise change of rings. -/
abbrev changeOfRingsSheafificationUnit (α : R₁ ⟶ R₂)
    (M : SheafOfModules.{u + 1} (𝓡 R₁)) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (𝓡 R₂).obj)).unit.app
    (SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} α M)

/-- The unit `m ↦ 1 ⊗ m` of change of rings, followed by sheafification. -/
def changeOfRingsUnit (α : R₁ ⟶ R₂) (M : SheafOfModules.{u + 1} (𝓡 R₁)) :
    M ⟶ (SheafOfModules.restrictScalars (𝓡map α)).obj
      (SheafOfModules.changeOfRings.{u, u + 1, u + 1} α M) where
  val :=
    { app := fun W ↦
        ModuleCat.ExtendRestrictScalarsAdj.Unit.map.{u + 1, u + 1, u + 1} (α.hom.app W).hom ≫
          (ModuleCat.restrictScalars (α.hom.app W).hom).map
            ((changeOfRingsSheafificationUnit α M).app W)
      naturality := fun {W W'} f ↦ by
        ext m
        have h := PresheafOfModules.naturality_apply (changeOfRingsSheafificationUnit α M) f
          ((1 : R₂.obj.obj W) ⊗ₜ[R₁.obj.obj W, (α.hom.app W).hom] m)
        erw [changeOfRingsPresheaf_map_tmul α M f 1 m _ rfl, map_one] at h
        exact h }

/-- The change of rings unit sends `m` to the class of `1 ⊗ m`. -/
theorem changeOfRingsUnit_apply (α : R₁ ⟶ R₂) (M : SheafOfModules.{u + 1} (𝓡 R₁))
    (W : T.ProEtᵒᵖ) (m : M.val.obj W) :
    (changeOfRingsUnit α M).val.app W m =
      (changeOfRingsSheafificationUnit α M).app W
        ((1 : R₂.obj.obj W) ⊗ₜ[R₁.obj.obj W, (α.hom.app W).hom] m) :=
  rfl

/-- Extension of scalars of a map into a restriction of scalars acts on pure tensors by
`s ⊗ m ↦ s • e m`. -/
theorem fromExtendScalars_tmul {A B : Type (u + 1)} [CommRing A] [CommRing B] (f : A →+* B)
    {M : ModuleCat.{u + 1} A} {N : ModuleCat.{u + 1} B}
    (e : M ⟶ (ModuleCat.restrictScalars f).obj N) (s : B) (m : M) :
    ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars.{u + 1, u + 1, u + 1} f e
        (s ⊗ₜ[A, f] m) = @HSMul.hSMul B N N instHSMul s (e m) := by
  let : Module A B := Module.compHom B f
  let : Module A N := Module.compHom N f
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

/-- The sectionwise extension `s ⊗ m ↦ s • e m` of a morphism into a restriction of
scalars. -/
def changeOfRingsLiftPresheaf (α : R₁ ⟶ R₂) {M : SheafOfModules.{u + 1} (𝓡 R₁)}
    {N : SheafOfModules.{u + 1} (𝓡 R₂)}
    (e : M ⟶ (SheafOfModules.restrictScalars (𝓡map α)).obj N) :
    SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} α M ⟶ N.val where
  app W := ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars.{u + 1, u + 1, u + 1}
    (α.hom.app W).hom (e.val.app W)
  naturality {W W'} f := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      changeOfRingsPresheaf_map_tmul α M f 1 m _ rfl, map_one,
      fromExtendScalars_tmul (α.hom.app W').hom,
      fromExtendScalars_tmul (α.hom.app W).hom, one_smul, one_smul]
    exact PresheafOfModules.naturality_apply e.val f m

/-- The universal property of change of rings: a morphism into a restriction of scalars
extends uniquely to the change of rings. -/
def changeOfRingsLift (α : R₁ ⟶ R₂) {M : SheafOfModules.{u + 1} (𝓡 R₁)}
    {N : SheafOfModules.{u + 1} (𝓡 R₂)}
    (e : M ⟶ (SheafOfModules.restrictScalars (𝓡map α)).obj N) :
    SheafOfModules.changeOfRings.{u, u + 1, u + 1} α M ⟶ N :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (𝓡 R₂).obj)
    (P := SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} α M) (F := N)).symm
    (changeOfRingsLiftPresheaf α e)

/-- The lift of `e` sends the class of `s ⊗ m` to `s • e m`. -/
theorem changeOfRingsLift_apply (α : R₁ ⟶ R₂) {M : SheafOfModules.{u + 1} (𝓡 R₁)}
    {N : SheafOfModules.{u + 1} (𝓡 R₂)}
    (e : M ⟶ (SheafOfModules.restrictScalars (𝓡map α)).obj N)
    (W : T.ProEtᵒᵖ) (s : R₂.obj.obj W) (m : M.val.obj W) :
    (changeOfRingsLift α e).val.app W ((changeOfRingsSheafificationUnit α M).app W
        (s ⊗ₜ[R₁.obj.obj W, (α.hom.app W).hom] m)) =
      @HSMul.hSMul (R₂.obj.obj W) (N.val.obj W) (N.val.obj W) instHSMul s (e.val.app W m) := by
  have h := congrArg (fun g ↦ g.app W (s ⊗ₜ[R₁.obj.obj W, (α.hom.app W).hom] m))
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 (𝓡 R₂).obj)
      (P := SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} α M) (F := N)).apply_symm_apply
        (changeOfRingsLiftPresheaf α e))
  exact h.trans (fromExtendScalars_tmul (α.hom.app W).hom _ _ _)

/-- The lift of `e` restricts along the change of rings unit to `e`. -/
theorem changeOfRingsUnit_comp_lift (α : R₁ ⟶ R₂) {M : SheafOfModules.{u + 1} (𝓡 R₁)}
    {N : SheafOfModules.{u + 1} (𝓡 R₂)}
    (e : M ⟶ (SheafOfModules.restrictScalars (𝓡map α)).obj N) :
    changeOfRingsUnit α M ≫ (SheafOfModules.restrictScalars (𝓡map α)).map
      (changeOfRingsLift α e) = e := by
  ext W m
  exact (changeOfRingsLift_apply α e W 1 m).trans (one_smul _ _)

/-- Two morphisms out of a change of rings agree once they agree on all pure tensors. -/
theorem changeOfRings_hom_ext (α : R₁ ⟶ R₂) {M : SheafOfModules.{u + 1} (𝓡 R₁)}
    {N : SheafOfModules.{u + 1} (𝓡 R₂)}
    {f g : SheafOfModules.changeOfRings.{u, u + 1, u + 1} α M ⟶ N}
    (h : ∀ (W : T.ProEtᵒᵖ) (m : M.val.obj W),
      f.val.app W ((changeOfRingsSheafificationUnit α M).app W
        ((1 : R₂.obj.obj W) ⊗ₜ[R₁.obj.obj W,(α.hom.app W).hom] m)) =
      g.val.app W ((changeOfRingsSheafificationUnit α M).app W
        ((1 : R₂.obj.obj W) ⊗ₜ[R₁.obj.obj W,(α.hom.app W).hom] m))) :
    f = g := by
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 (𝓡 R₂).obj)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine PresheafOfModules.hom_ext (fun W ↦ ?_)
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  exact h W m

/-- Change of rings of a morphism acts on pure tensors by `s ⊗ m ↦ s ⊗ a m`. -/
theorem changeOfRingsHom_apply (α : R₁ ⟶ R₂) {M M' : SheafOfModules.{u + 1} (𝓡 R₁)}
    (a : M ⟶ M') (W : T.ProEtᵒᵖ) (s : R₂.obj.obj W) (m : M.val.obj W) :
    (SheafOfModules.changeOfRingsHom.{u, u + 1, u + 1} α M a).val.app W
        ((changeOfRingsSheafificationUnit α M).app W
          (s ⊗ₜ[R₁.obj.obj W, (α.hom.app W).hom] m)) =
      (changeOfRingsSheafificationUnit α M').app W
        (s ⊗ₜ[R₁.obj.obj W, (α.hom.app W).hom] a.val.app W m) := by
  let p : SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} α M ⟶
      SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} α M' :=
    { app := fun U ↦ (ModuleCat.extendScalars (α.hom.app U).hom).map (a.val.app U)
      naturality := SheafOfModules.changeOfRingsHom_naturality.{u, u + 1, u + 1} α M a }
  have h := congrArg (fun q : SheafOfModules.changeOfRingsPresheaf.{u, u + 1, u + 1} α M ⟶ _ ↦
    q.app W (s ⊗ₜ[R₁.obj.obj W, (α.hom.app W).hom] m))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (𝓡 R₂).obj)).unit.naturality p)
  exact h.symm

/-- Restriction of scalars reflects isomorphisms, since it does not change the underlying
sheaf of abelian groups. -/
theorem isIso_of_isIso_restrictScalars {R R' : Sheaf (Scheme.ProEt.topology T) RingCat.{u + 1}}
    (α : R ⟶ R') {M N : SheafOfModules.{u + 1} R'} (f : M ⟶ N)
    [IsIso ((SheafOfModules.restrictScalars α).map f)] : IsIso f := by
  rw [← isIso_iff_of_reflects_iso f (SheafOfModules.toSheaf R')]
  exact (inferInstance :
    IsIso ((SheafOfModules.toSheaf R).map ((SheafOfModules.restrictScalars α).map f)))

/-- Restriction of scalars along an isomorphism of ring sheaves is an equivalence. -/
theorem restrictScalars_isEquivalence {R S : Sheaf (Scheme.ProEt.topology T) RingCat.{u + 1}}
    (c : S ≅ R) : (SheafOfModules.restrictScalars.{u + 1} c.hom).IsEquivalence := by
  let e : T.ProEt ≌ T.ProEt := CategoryTheory.Equivalence.refl
  let : e.functor.IsContinuous (Scheme.ProEt.topology T) (Scheme.ProEt.topology T) :=
    inferInstanceAs ((𝟭 T.ProEt).IsContinuous _ _)
  let : e.inverse.IsContinuous (Scheme.ProEt.topology T) (Scheme.ProEt.topology T) :=
    inferInstanceAs ((𝟭 T.ProEt).IsContinuous _ _)
  let E := SheafOfModules.pushforwardPushforwardEquivalence.{u + 1}
    (S := S) (R := R) e c.hom c.inv
    (by
      ext V x
      dsimp [e, CategoryTheory.Equivalence.refl]
      rw [R.obj.map_id]
      exact congrArg (fun f ↦ f.hom.app V x) c.inv_hom_id.symm)
    (by
      ext V x
      dsimp [e, CategoryTheory.Equivalence.refl]
      rw [S.obj.map_id]
      exact congrArg (fun f ↦ f.hom.app V x) c.hom_inv_id)
  exact E.isEquivalence_functor

end AlgebraicGeometry.ProEtale

namespace CategoryTheory.Limits

/-- Let `F` preserve the colimit `c` of the sequence of iterates of `s`. A morphism out of a
colimit of the sequence of iterates of `F.map s` which is compatible with the legs of
`F.mapCocone c`
up to an isomorphism `ρ` is an isomorphism. -/
theorem isIso_of_sequential_colimit_legs {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {N : C} {s : N ⟶ N} {c : Cocone (Functor.ofSequence (X := fun _ : ℕ ↦ N) (fun _ ↦ s))}
    (hc : IsColimit c)
    [PreservesColimit (Functor.ofSequence (X := fun _ : ℕ ↦ N) (fun _ ↦ s)) F]
    {c' : Cocone (Functor.ofSequence (X := fun _ : ℕ ↦ F.obj N) (fun _ ↦ F.map s))}
    (hc' : IsColimit c') {Y : D} (f : c'.pt ⟶ Y) (ρ : F.obj c.pt ≅ Y)
    (h : ∀ n, c'.ι.app n ≫ f = F.map (c.ι.app n) ≫ ρ.hom) : IsIso f := by
  let e : Functor.ofSequence (X := fun _ : ℕ ↦ F.obj N) (fun _ ↦ F.map s) ⟶
      Functor.ofSequence (X := fun _ : ℕ ↦ N) (fun _ ↦ s) ⋙ F :=
    NatTrans.ofSequence (fun _ ↦ 𝟙 _) (fun n ↦ by simp)
  have : ∀ n, IsIso (e.app n) := fun _ ↦ inferInstanceAs (IsIso (𝟙 _))
  have : IsIso e := NatIso.isIso_of_isIso_app _
  let hFc : IsColimit ((Cocone.precompose e).obj (F.mapCocone c)) :=
    (IsColimit.precomposeHomEquiv (asIso e) _).symm (isColimitOfPreserves F hc)
  have hf : f = (IsColimit.coconePointUniqueUpToIso hc' hFc).hom ≫ ρ.hom := by
    refine hc'.hom_ext (fun n ↦ ?_)
    rw [h, IsColimit.comp_coconePointUniqueUpToIso_hom_assoc]
    simp [e]
  rw [hf]
  infer_instance

end CategoryTheory.Limits
