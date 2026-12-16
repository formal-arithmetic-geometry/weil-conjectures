/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.DerivedHomMayerVietoris
public import WeilConjectures.AlgebraicGeometry.KoszulComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
import WeilConjectures.AlgebraicGeometry.AffineQuotientRestrictedIso
import WeilConjectures.AlgebraicGeometry.TildePreservesFiniteLimits
import WeilConjectures.AlgebraicGeometry.Modules.QuasicoherentKernel
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Finite free sheafification of an augmented Koszul complex

## References

* Stacks Project, Tags 068C and 0BQZ
-/

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
private theorem quotient_presentation {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] (U : Y.affineOpens) :
    ∃ e : (i ⁻¹ᵁ U.val).toScheme ≅
      Spec (CommRingCat.of ((Γ(Y, U.val) : Type u) ⧸ i.ker.ideal U)),
    i ∣_ U.val ≫ U.val.toSpecΓ =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U))) := by
  let g := i ∣_ U.val ≫ U.property.isoSpec.hom
  let φ := (Scheme.ΓSpecIso Γ(Y, U.val)).inv ≫ g.appTop
  have hφ : φ = i.app U.val ≫ (i ⁻¹ᵁ U.val).topIso.inv := by
    change (Scheme.ΓSpecIso Γ(Y, U.val)).inv ≫
      (i ∣_ U.val ≫ U.property.isoSpec.hom).appTop = _
    rw [Scheme.Hom.comp_appTop, U.property.isoSpec_hom_appTop]
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop,
      Scheme.Hom.resLE_app_top]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [Scheme.Hom.appLE_eq_app]
  have hker : RingHom.ker φ.hom = i.ker.ideal U := by
    rw [hφ, CommRingCat.hom_comp, RingHom.ker_comp_of_injective _
      (ConcreteCategory.bijective_of_isIso (i ⁻¹ᵁ U.val).topIso.inv).1,
      Scheme.Hom.ker_apply]
  have hsurj : Function.Surjective φ := by
    rw [hφ]
    exact (ConcreteCategory.bijective_of_isIso (i ⁻¹ᵁ U.val).topIso.inv).2.comp
      (i.app_surjective U.val U.property)
  have : IsAffine (i ⁻¹ᵁ U.val).toScheme := U.property.preimage i
  let er := RingEquiv.ofBijective φ.hom.kerLift
    ⟨φ.hom.kerLift_injective, Ideal.Quotient.lift_surjective_of_surjective _ _ hsurj⟩
  let e := Scheme.isoSpec (i ⁻¹ᵁ U.val).toScheme ≪≫ Scheme.Spec.mapIso
    er.toCommRingCatIso.op
  have he : g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (RingHom.ker φ.hom))) := by
    dsimp [e, er]
    simp only [Iso.op_hom,
      Quiver.Hom.unop_op, Category.assoc, ← Spec.map_comp]
    change g = (i ⁻¹ᵁ U.val).toScheme.isoSpec.hom ≫ Spec.map φ
    simp only [Scheme.isoSpec, asIso_hom, Spec.map_comp,
      ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom, φ]
    simp
  have hex : ∃ e : (i ⁻¹ᵁ U.val).toScheme ≅
      Spec (CommRingCat.of ((Γ(Y, U.val) : Type u) ⧸ RingHom.ker φ.hom)),
      g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom))) :=
    ⟨e, he⟩
  rw [hker] at hex
  exact hex

/-- Sheafification of an already augmented algebraic Koszul resolution is a
bounded-above finite free resolution of the restricted closed pushforward
(Stacks, Tags 068C and 0BQZ). -/
theorem affine_koszul_finite_free_resolution
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (U : Y.affineOpens) (n : ℕ) (f : Fin n → Γ(Y, U.val))
    (ε : (ExteriorAlgebra.koszulComplex (Γ(Y, U.val) : Type u) n f).extend
        ComplexShape.embeddingDownNat ⟶
      (CochainComplex.singleFunctor (ModuleCat (Γ(Y, U.val) : Type u)) 0).obj
        (ModuleCat.of (Γ(Y, U.val) : Type u)
          ((Γ(Y, U.val) : Type u) ⧸ i.ker.ideal U))) [QuasiIso ε] :
    let E := ((tilde.functor Γ(Y, U.val) ⋙
      Scheme.Modules.restrictFunctor U.property.isoSpec.hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          ((ExteriorAlgebra.koszulComplex (Γ(Y, U.val) : Type u) n f).extend
            ComplexShape.embeddingDownNat)
    (∃ N : ℤ, ∀ p : ℤ, N < p → IsZero (E.X p)) ∧
    (∀ p : ℤ, ∃ r : ℕ, Nonempty (E.X p ≅
      SheafOfModules.free (R := moduleRings U.val.toScheme.toRingedSpace)
        (ULift.{u} (Fin r)))) ∧
    ∃ a : E ⟶ (CochainComplex.singleFunctor U.val.toScheme.Modules 0).obj
      ((Scheme.Modules.restrictFunctor U.val.ι).obj
        ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))),
      QuasiIso a := by
  classical
  let A := (Γ(Y, U.val) : Type u)
  let L := ExteriorAlgebra.koszulComplex A n f
  let T := tilde.functor Γ(Y, U.val)
  let R := Scheme.Modules.restrictFunctor U.property.isoSpec.hom
  let : R.IsLeftAdjoint := (Scheme.Modules.restrictAdjunction U.property.isoSpec.hom).isLeftAdjoint
  let F := T ⋙ R
  let E := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (L.extend ComplexShape.embeddingDownNat)
  have hpos (p : ℤ) (hp : 0 < p) : IsZero (E.X p) := by
    apply F.map_isZero
    apply L.isZero_extend_X
    intro k
    change -(k : ℤ) ≠ p
    omega
  refine ⟨⟨0, hpos⟩, ?_, ?_⟩
  · intro p
    by_cases hp : p ≤ 0
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hp
      let J := Set.powersetCard (Fin n) k
      let b := (Finsupp.basisSingleOne : Module.Basis (Fin n) A
        (Fin n →₀ A)).exteriorPower k
      let v : J ≃ ULift.{u} (Fin (Fintype.card J)) :=
        (Fintype.equivFin J).trans Equiv.ulift.symm
      let c := (b.reindex v).repr.toModuleIso
      let t := T.mapIso c ≪≫ tildeFinsupp (ULift.{u} (Fin (Fintype.card J)))
      let r := (SheafOfModules.mapFreeIso R (ULift.{u} (Fin (Fintype.card J)))
        (Scheme.Modules.restrictUnitIso U.property.isoSpec.hom).symm).symm
      exact ⟨Fintype.card J, ⟨F.mapIso
        (L.extendXIso ComplexShape.embeddingDownNat rfl) ≪≫ R.mapIso t ≪≫ r⟩⟩
    · have hz : IsZero (SheafOfModules.free
          (R := moduleRings U.val.toScheme.toRingedSpace) (ULift.{u} (Fin 0))) := by
        apply (IsZero.iff_id_eq_zero _).2
        apply Sigma.hom_ext
        intro j
        exact Fin.elim0 j.down
      exact ⟨0, ⟨(hpos p (by omega)).iso hz⟩⟩
  · obtain ⟨e, he⟩ := quotient_presentation i U
    obtain ⟨c⟩ := affine_quotient_restricted_iso i U.val U.property (i.ker.ideal U) e he
    let : PreservesFiniteLimits T := tilde_preserves_finite_limits A
    let : PreservesFiniteLimits R := by dsimp [R]; infer_instance
    let : PreservesFiniteColimits R := by dsimp [R]; infer_instance
    let : PreservesFiniteLimits F := comp_preservesFiniteLimits _ _
    let : PreservesFiniteColimits F := comp_preservesFiniteColimits _ _
    let a := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map ε ≫
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app
        (ModuleCat.of A (A ⧸ i.ker.ideal U)) ≫
      (CochainComplex.singleFunctor U.val.toScheme.Modules 0).map c.hom
    exact ⟨a, by dsimp [a]; infer_instance⟩

end AlgebraicGeometry
