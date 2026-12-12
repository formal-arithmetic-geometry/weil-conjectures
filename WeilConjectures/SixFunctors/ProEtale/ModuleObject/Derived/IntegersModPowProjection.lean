/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegersModPowDualizable
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapDualizable

/-! # Finite quotient direct-image comparison -/

@[expose] public section
open CategoryTheory Limits MonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry Scheme
namespace AlgebraicGeometry.ProEtale.CondensedRing.IntegersModPowProjection
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Profinite QuotientChange
universe u
attribute [local instance high] GrothendieckTopology.W.monoidal
variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (n : ℕ)
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
/-- The integral coefficient as a monoid object. -/
@[instance_reducible]
noncomputable def monR5 : MonObj (Profinite.padicIntegersRingObj.{u} ℓ E) :=
  Sheaf.monObj_sheafCompose_obj _ (Profinite.padicIntegersCondensedRing ℓ E)
/-- The finite quotient coefficient as a monoid object. -/
@[instance_reducible]
noncomputable def monA5 : MonObj (Profinite.integersModPowRingObj.{u} ℓ E n) :=
  Sheaf.monObj_sheafCompose_obj _
    (Profinite.continuousMapRingSheaf (PadicAlgCl.integersModPow ℓ E n))
attribute [local instance] monR5 monA5
/-- The integral coefficient is commutative. -/
noncomputable local instance commR5 : IsCommMonObj
    (Profinite.padicIntegersRingObj.{u} ℓ E) :=
  Profinite.isCommMonObj_padicIntegersRingObj ℓ E
/-- The finite quotient coefficient is commutative. -/
noncomputable local instance commA5 : IsCommMonObj
    (Profinite.integersModPowRingObj.{u} ℓ E n) :=
  Profinite.isCommMonObj_integersModPowRingObj ℓ E n
/-- Reduction modulo a power is multiplicative. -/
noncomputable local instance mapMonHom5 :
    IsMonHom (Profinite.padicIntegersRingObjToIntegersModPow.{u} ℓ E n) := by
  change IsMonHom ((sheafCompose (coherentTopology Profinite.{u})
    (forget₂ RingCat.{u + 1} Ab.{u + 1})).map
      (Profinite.padicIntegersCondensedRingToIntegersModPow.{u} ℓ E n))
  exact Sheaf.isMonHom_sheafCompose_map (coherentTopology Profinite.{u})
    (Profinite.padicIntegersCondensedRingToIntegersModPow ℓ E n)

/-- The ambient category of modules has its derived localization. -/
@[instance_reducible]
noncomputable def sectionDerived
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (T : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (ModuleRingedComparison.modules Λ T) :=
  @HasDerivedCategory.ofIsGrothendieckAbelian _ _ _
    (SheafOfModules.isGrothendieckAbelianOfUniverses.{u + 1, u, u + 1, 0}
      (Scheme.ProEt.topology T) _)

attribute [local instance] sectionDerived

/-- The scalar projection is invertible for a dualizable coefficient module. -/
theorem scalarProjection_isIso
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a] {U T : Scheme.{u}} (j : U ⟶ T)
    (K : DerivedCategory (QuotientChange.Modules Λ U))
    (hB : IsDualizable (QuotientChange.B a T)) :
    IsIso (QuotientChange.scalarProjection a j K) := by
  obtain ⟨br⟩ := DerivedCategory.nonempty_braidedCategory (QuotientChange.Modules Λ T)
  let := br
  have hp := Adjunction.isIso_rightAdjointProjectionMap_app_app_of_isDualizable
    (CondensedRing.derivedUpperStarLowerStarAdjunction Λ j)
    (CondensedRing.leftDerivedUpperStarTensor Λ j) (fun _ _ ↦ rfl) K hB
  unfold QuotientChange.scalarProjection CondensedRing.moduleObjectProjectionMap
    CondensedRing.moduleObjectProjectionData
  dsimp only
  unfold QuotientChange.F CondensedRing.moduleObjectDerivedPushforward
  apply IsIso.comp_isIso'
  · exact hp
  · have : IsIso (((CondensedRing.derivedTensor Λ U).obj K).map
        (QuotientChange.scalarCoefficientPull a j).hom) := Functor.map_isIso _ _
    unfold QuotientChange.L at this
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ this

/-- Finite quotient reduction commutes with derived direct image. -/
noncomputable def ambientComparison :
  QuotientChange.F (Profinite.padicIntegersRingObj ℓ E) f ⋙
      QuotientChange.D (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) Y ≅
    QuotientChange.D (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) X ⋙
      QuotientChange.F (Profinite.integersModPowRingObj ℓ E n) f := by
  let normalization :=
    @QuotientChange.internal_scalar_pullback_normalization.{u}
      (Profinite.padicIntegersRingObj ℓ E)
      (Profinite.integersModPowRingObj ℓ E n)
      (monR5 ℓ E) (commR5 ℓ E) (monA5 ℓ E n) (commA5 ℓ E n)
      (fun T ↦ sectionDerived (Profinite.padicIntegersRingObj ℓ E) T)
      (fun T ↦ sectionDerived (Profinite.integersModPowRingObj ℓ E n) T)
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)
      (inferInstance : IsMonHom (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n))
      X Y f
  let tX := Classical.choose normalization
  let rem1 := Classical.choose_spec normalization
  let tY := Classical.choose rem1
  let rem2 := Classical.choose_spec rem1
  let b := Classical.choose rem2
  let rem3 := Classical.choose_spec rem2
  let sX := Classical.choose rem3
  let rem4 := Classical.choose_spec rem3
  let sY := Classical.choose rem4
  have hnorm := Classical.choose_spec rem4
  have htX := hnorm.left
  have htY := hnorm.right.left
  have hb := hnorm.right.right.left
  refine NatIso.ofComponents (fun K => ?_) (fun {K L} q => ?_)
  · have hp : IsIso (QuotientChange.scalarProjection
        (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n) f K) :=
      scalarProjection_isIso _ _ _
        (isDualizable_integersModPowReduction ℓ E n Y)
    have hr := ((@QuotientChange.internal_scalar_mate_projection.{u}
      (Profinite.padicIntegersRingObj ℓ E)
      (Profinite.integersModPowRingObj ℓ E n)
      (monR5 ℓ E) (commR5 ℓ E) (monA5 ℓ E n) (commA5 ℓ E n)
      (fun T ↦ sectionDerived (Profinite.padicIntegersRingObj ℓ E) T)
      (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n)
      (inferInstance : IsMonHom (Profinite.padicIntegersRingObjToIntegersModPow ℓ E n))
      X Y f tX tY b
      htX htY hb).right.right.right.right.left K).mpr hp
    exact @asIso _ _ _ _ ((QuotientChange.rho _ f b).app K) hr
  · exact (QuotientChange.rho _ f b).naturality q
end AlgebraicGeometry.ProEtale.CondensedRing.IntegersModPowProjection
