/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralKernelUnitCounit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralNormalizedFamily
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralKernelSecondAmbientFormula
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralKernelUnitCounit
/-! # Ambient transport step for the second integral contraction

## Implementation details

The restricted unit at `q^*K(1)[2]` is transported along the canonical twist comparison
`q^*K(1)[2] ≅ q^*K ⊗ 𝒪_E(1)[2]` by naturality of the ambient unit, which reduces the
statement to `integralKernel_second_ambient_formula`.

The transport itself is proved for abstract functors, so that the identification of
`(q^* ⋙ twist).obj K` with `twist.obj (q^* K)` is free. The recorded unit normalization contains
its own elaboration of the shifted-line comparison; as in `integralKernel_first_transport`, the
literal terms of that normalization are read off by a short tactic and the two elaborations of
the comparison are identified through the underlying isomorphism of their casts.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.CondensedRing.IntegralRestriction
open DiagonalCoefficients
variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- Transport of a contraction formula along a natural comparison `τ : S ⟶ W`, using the
naturality of the unit components along `τ`. -/
private theorem second_transport_core {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] (S W : D ⥤ C) (R : C ⥤ D) (τ : S ⟶ W) (K : D)
    (AP : S.obj K ⟶ S.obj (R.obj (S.obj K))) (AT : W.obj K ⟶ S.obj (R.obj (W.obj K)))
    (B : R.obj (S.obj K) ⟶ K) (UT : W.obj K ⟶ W.obj (R.obj (W.obj K)))
    (CK : R.obj (W.obj K) ⟶ K) (c : 𝟙_ C ⟶ 𝟙_ C)
    (hnat : AP ≫ S.map (R.map (τ.app K)) = τ.app K ≫ AT)
    (hu : AT ≫ τ.app (R.obj (W.obj K)) = UT)
    (hv : B = R.map (τ.app K) ≫ CK)
    (hamb : UT ≫ W.map CK = (ρ_ (W.obj K)).inv ≫ (W.obj K ◁ c) ≫ (ρ_ (W.obj K)).hom) :
    (AP ≫ S.map B) ≫ τ.app K =
      (ρ_ (S.obj K)).inv ≫ (S.obj K ◁ c) ≫ (ρ_ (S.obj K)).hom ≫ τ.app K := by
  rw [hv, S.map_comp, Category.assoc, Category.assoc, ← Category.assoc AP, hnat,
    Category.assoc, τ.naturality CK, ← Category.assoc AT, hu, hamb]
  symm
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The transport calculation with the pullback and the twist kept abstract, consuming the unit
and counit normalizations through predicates `Un` and `Co`. -/
private theorem second_transport_abstract {C D D' : Type*} [Category C] [Category D]
    [Category D'] [MonoidalCategory C] (Pu : D ⥤ D') (Tw : D' ⥤ C) (R : C ⥤ D) (S : D ⥤ C)
    (τ : S ⟶ Pu ⋙ Tw) (K : D)
    (AP : S.obj K ⟶ S.obj (R.obj (S.obj K)))
    (AT : (Pu ⋙ Tw).obj K ⟶ S.obj (R.obj ((Pu ⋙ Tw).obj K)))
    (B : R.obj (S.obj K) ⟶ K) (c : 𝟙_ C ⟶ 𝟙_ C)
    (Un : C → ∀ {X Y : C}, (X ⟶ Y) → Prop) (Co : (R.obj (Tw.obj (Pu.obj K)) ⟶ K) → Prop)
    (hnat : AP ≫ S.map (R.map (τ.app K)) = τ.app K ≫ AT)
    (hu : Un ((Pu ⋙ Tw).obj K) (AT ≫ τ.app (R.obj ((Pu ⋙ Tw).obj K))))
    (hv : ∃ CK, B = R.map (τ.app K) ≫ CK ∧ Co CK)
    (hamb : ∀ (η : Tw.obj (Pu.obj K) ⟶ Tw.obj (Pu.obj (R.obj (Tw.obj (Pu.obj K)))))
        (ε : R.obj (Tw.obj (Pu.obj K)) ⟶ K), Un (Tw.obj (Pu.obj K)) η → Co ε →
      η ≫ Tw.map (Pu.map ε) =
        (ρ_ (Tw.obj (Pu.obj K))).inv ≫ (Tw.obj (Pu.obj K) ◁ c) ≫ (ρ_ (Tw.obj (Pu.obj K))).hom) :
    (AP ≫ S.map B) ≫ τ.app K =
      (ρ_ (S.obj K)).inv ≫ (S.obj K ◁ c) ≫ (ρ_ (S.obj K)).hom ≫ τ.app K := by
  obtain ⟨CK, hv, hc⟩ := hv
  exact second_transport_core S (Pu ⋙ Tw) R τ K AP AT B _ CK c hnat rfl hv (hamb _ _ hu hc)

/-- A comparison cast preserves its underlying isomorphism heterogeneously. -/
private theorem cast_heq_base {α β : Sort u} (h : α = β) (x : α) : HEq (h.mp x) x := by
  cases h
  rfl

/-- The transport calculation for arbitrary condensed coefficients. The unit normalization is
taken in its recorded form, and the ambient formula may use a different presentation `e'` of
the shifted-line comparison. -/
private theorem second_transport_generic
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (Y : Scheme.{u}) (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    (e e' : (moduleObjectDerivedPullback Λ (RationalP1.secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (he : e = e')
    (S : IntegralCompactSupport.Ambient Λ Y ⥤ IntegralCompactSupport.Ambient Λ (ProjectiveLine Y))
    (τ : S ⟶ moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
      RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y)))
    (K : DerivedCategory (Modules Λ Y))
    (AP : S.obj K ⟶ S.obj ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
      (S.obj K)))
    (AT : (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
        RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj K ⟶
      S.obj ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
          RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj K)))
    (B : (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj (S.obj K) ⟶ K)
    (c : 𝟙_ (DerivedCategory (Modules Λ (ProjectiveLine Y))) ⟶ 𝟙_ _)
    (hnat : AP ≫ S.map ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).map
      (τ.app K)) = τ.app K ≫ AT)
    (hu : RationalP1.UnitComponentNormalized Λ Y L d e
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
        RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj K)
      (AT ≫ τ.app ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
          RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj K))))
    (hv : ∃ hc, HEq B ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).map
      (τ.app K) ≫ RationalP1.counitComponent Λ Y L d K hc))
    (hamb : ∀ (η : (RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) ⟶
        (RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj
            ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
              ((RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
                ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)))))
        (ε : (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
          ((RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
            ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ⟶ K),
      RationalP1.UnitComponentNormalized Λ Y L d e'
        ((RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) η →
      RationalP1.CounitComponentNormalized Λ Y L d K ε →
      η ≫ (RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map ε) =
      (ρ_ ((RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))).inv ≫
        (((RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ◁ c) ≫
        (ρ_ ((RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))).hom) :
    (AP ≫ S.map B) ≫ τ.app K =
      (ρ_ (S.obj K)).inv ≫ (S.obj K ◁ c) ≫ (ρ_ (S.obj K)).hom ≫ τ.app K := by
  subst e'
  exact second_transport_abstract (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
    (RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y)))
    (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)) S τ K AP AT B c
    (fun M {_ _} f ↦ RationalP1.UnitComponentNormalized Λ Y L d e M f)
    (RationalP1.CounitComponentNormalized Λ Y L d K) hnat hu
    ⟨_, eq_of_heq hv.choose_spec, hv.choose, HEq.rfl⟩ hamb

/-- A recorded unit normalization, with its comparison `e` replaced by an equal comparison. -/
private theorem unit_normalized_transport
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (Y : Scheme.{u}) (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    (e e' : (moduleObjectDerivedPullback Λ (RationalP1.secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (he : e = e')
    (S : IntegralCompactSupport.Ambient Λ Y ⥤ IntegralCompactSupport.Ambient Λ (ProjectiveLine Y))
    (comparison : S ≅ moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
      RationalP1.twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y)))
    (M : IntegralCompactSupport.Ambient Λ (ProjectiveLine Y))
    (η : M ⟶ S.obj ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M))
    (hu : ∃ hb hp,
      HEq (η ≫ comparison.hom.app
          ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M))
        (RationalP1.unitComponent Λ Y L d e M hb hp)) :
    RationalP1.UnitComponentNormalized Λ Y L d e' M
      (η ≫ comparison.hom.app
        ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M)) := by
  subst he
  exact hu

open Lean Meta Elab Tactic in
/-- The recorded unit normalization at a restricted object, with the shifted-line comparison
elaborated afresh. -/
private theorem unit_normalized_of
    (Y : Scheme.{u})
    [∀ x : ProjectiveLine Y, Invertible (ℓ : (ProjectiveLine Y).residueField x)]
    [∀ x : diagonalSurface Y, Invertible (ℓ : (diagonalSurface Y).residueField x)]
    (hq : ∀ K, IntegralCompactSupport.localizing
        (Profinite.padicIntegersRingObj ℓ E.val) Y K →
      IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val)
        (ProjectiveSpace (ULift.{u} (Fin 2)) Y)
        ((pullTwistShift ℓ E (ProjectiveSpace (ULift.{u} (Fin 2)) Y ↘ Y) 1).obj K))
    (hr : ∀ K, IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val)
        (ProjectiveSpace (ULift.{u} (Fin 2)) Y) K →
      IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val) Y
        ((IntegralCompactSupport.push (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveSpace (ULift.{u} (Fin 2)) Y ↘ Y)).obj K))
    (family : Family ℓ Y) (a : IntegralUnitCounitType ℓ E Y hq hr)
    (hnorm : IntegralUnitCounitNormalized ℓ E Y hq hr family a)
    (M : (IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val)
      (ProjectiveLine Y)).FullSubcategory) :
    RationalP1.UnitComponentNormalized (Profinite.padicIntegersRingObj ℓ E.val) Y
      (fun X ↦ spIntegralTwist X ℓ E) (family.integral E)
      (by simpa only [traceTate] using
        (integralShiftedLinePullIso ℓ E (RationalP1.secondProjection Y))) M.obj
      ((a.1.app M).hom ≫ (integralAmbientTwistIso ℓ E (ProjectiveLine Y ↘ Y)).hom.app
        ((moduleObjectDerivedPushforward (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveLine Y ↘ Y)).obj M.obj)) := by
  run_tac withMainContext do
    let hnorm ← getLocalDeclFromUserName `hnorm
    let m ← getLocalDeclFromUserName `M
    let unit ← mkAppM ``And.left #[hnorm.toExpr]
    let unitType ← whnf (← inferType (mkApp unit m.toExpr))
    let .lam _ _ inner _ := unitType.getAppArgs[1]!
      | throwError "expected the base-change witness"
    let .lam _ _ heq _ := inner.getAppArgs[1]!
      | throwError "expected the projection witness"
    let unitFormula := heq.getAppArgs.back!
    let unitArgs := unitFormula.getAppArgs
    let source := unitArgs[6]!
    let destination := (← getMainTarget).getAppArgs[6]!
    unless source.isAppOfArity ``Eq.mp 4 && destination.isAppOfArity ``Eq.mp 4 do
      throwError "expected the explicit Tate comparison casts"
    let srcArgs := source.getAppArgs
    let dstArgs := destination.getAppArgs
    let hs ← mkAppM ``cast_heq_base #[srcArgs[2]!, srcArgs[3]!]
    let ht ← mkAppM ``cast_heq_base #[dstArgs[2]!, dstArgs[3]!]
    let he ← mkAppM ``eq_of_heq #[← mkAppM ``HEq.trans #[hs, ← mkAppM ``HEq.symm #[ht]]]
    let lhs := heq.getAppArgs[1]!
    let lhsArgs := lhs.getAppArgs
    let η := lhsArgs[lhsArgs.size - 2]!
    -- `comparison.hom.app X` is `NatTrans.app (Iso.hom comparison) X`.
    let app := lhsArgs.back!
    let hom := app.getAppArgs[app.getAppArgs.size - 2]!
    let comparison := hom.getAppArgs.back!
    unless comparison.isAppOfArity ``integralAmbientTwistIso 6 do
      throwError "expected the canonical comparison isomorphism"
    let comparisonArgs := (← inferType comparison).getAppArgs
    let s := comparisonArgs[comparisonArgs.size - 2]!
    let .const _ levels := unitFormula.getAppFn
      | throwError "expected the named ambient unit formula"
    let proof := mkAppN (mkConst ``unit_normalized_transport levels)
      #[unitArgs[0]!, unitArgs[1]!, unitArgs[2]!, unitArgs[3]!, unitArgs[4]!,
        unitArgs[5]!, source, destination, he, s, comparison, unitArgs[7]!, η,
        mkApp unit m.toExpr]
    (← getMainGoal).assign proof
    replaceMainGoal []

/-- The second contraction equation after transport along the canonical ambient twist
comparison. This is the transport substep of the integral kernel calculation. -/
theorem integralKernel_second_contraction_postcomp
    (k : Type u) [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    [IsSeparated (Y ↘ Spec (.of k))]
    [∀ x : ProjectiveLine Y, Invertible (ℓ : (ProjectiveLine Y).residueField x)]
    [∀ x : diagonalSurface Y, Invertible (ℓ : (diagonalSurface Y).residueField x)]
    (hq : ∀ K, IntegralCompactSupport.localizing
        (Profinite.padicIntegersRingObj ℓ E.val) Y K →
      IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val)
        (ProjectiveSpace (ULift.{u} (Fin 2)) Y)
        ((pullTwistShift ℓ E (ProjectiveSpace (ULift.{u} (Fin 2)) Y ↘ Y) 1).obj K))
    (hr : ∀ K, IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val)
        (ProjectiveSpace (ULift.{u} (Fin 2)) Y) K →
      IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val) Y
        ((IntegralCompactSupport.push (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveSpace (ULift.{u} (Fin 2)) Y ↘ Y)).obj K))
    (family : Family ℓ Y) (_href : IntegralFamilyReference ℓ Y family)
    (a : IntegralUnitCounitType ℓ E Y hq hr)
    (_hnorm : IntegralUnitCounitNormalized ℓ E Y hq hr family a) :
       (∀ K,
            (a.1.app ((restrictedPull ℓ E (ProjectiveLine Y ↘ Y) 1 hq).obj K) ≫
        (restrictedPull ℓ E (ProjectiveLine Y ↘ Y) 1 hq).map (a.2.app K)).hom ≫
        ((integralAmbientTwistIso ℓ E (ProjectiveLine Y ↘ Y)).app K.obj).hom =
           (ρ_ (((restrictedPull ℓ E (ProjectiveLine Y ↘ Y) 1 hq).obj K).obj)).inv ≫
        ((((restrictedPull ℓ E (ProjectiveLine Y ↘ Y) 1 hq).obj K).obj) ◁
          ((RationalP1.singleUnitIso (Profinite.padicIntegersRingObj ℓ E.val)
            (ProjectiveLine Y)).inv ≫ (family.integral E).support₂.hom ≫
            (family.integral E).R₂.R.map (family.integral E).delta ≫
            (family.integral E).trace₂ ≫
            (RationalP1.singleUnitIso (Profinite.padicIntegersRingObj ℓ E.val)
              (ProjectiveLine Y)).hom)) ≫
        (ρ_ (((restrictedPull ℓ E (ProjectiveLine Y ↘ Y) 1 hq).obj K).obj)).hom ≫
        ((integralAmbientTwistIso ℓ E (ProjectiveLine Y ↘ Y)).app K.obj).hom) := by
  intro K
  let q : ProjectiveLine Y ⟶ Y := ProjectiveLine Y ↘ Y
  let L := fun X : Scheme.{u} ↦ spIntegralTwist X ℓ E
  let P := (restrictedPull ℓ E q 1 hq).obj K
  have hT : IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val)
      (ProjectiveLine Y)
      ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val) q ⋙
        RationalP1.twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
          (L (ProjectiveLine Y))).obj K.obj) :=
    localizing_preservation_of_iso (Profinite.padicIntegersRingObj ℓ E.val) _ _
      (integralAmbientTwistIso ℓ E q) hq K
  let T : (IntegralCompactSupport.localizing (Profinite.padicIntegersRingObj ℓ E.val)
      (ProjectiveLine Y)).FullSubcategory := ⟨_, hT⟩
  let τK : P ⟶ T := ObjectProperty.homMk ((integralAmbientTwistIso ℓ E q).hom.app K.obj)
  have hnat := congrArg (fun f ↦ f.hom) (a.1.naturality τK)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of k))
  have hG := localizing_preservation_of_iso (Profinite.padicIntegersRingObj ℓ E.val) _ _
    (integralAmbientTwistIso ℓ E q) hq
  have hline := RationalP1.line_localizing_of_preservation
    (Profinite.padicIntegersRingObj ℓ E.val) q (L (ProjectiveLine Y)) (fun K hK ↦ hG ⟨K, hK⟩)
  have hx := RationalP1.integralKernelSecondTraceExchange_isIso
    (Profinite.padicIntegersRingObj ℓ E.val) Y L
    (integralShiftedTwistPullIso ℓ E (RationalP1.firstProjection Y)) _
    ((integral_inversion_conditions ℓ E k Y hq).1 ⟨_, hline⟩)
  exact second_transport_generic _ Y L (family.integral E) _ _
    (eq_of_heq ((cast_heq_base _ _).trans (cast_heq_base _ _).symm)) (pullTwistShift ℓ E q 1)
    (integralAmbientTwistIso ℓ E q).hom K.obj (a.1.app P).hom (a.1.app T).hom (a.2.app K).hom _
    hnat.symm (unit_normalized_of ℓ E Y hq hr family a _hnorm T) (_hnorm.2 K)
    (integralKernel_second_ambient_formula ℓ E k Y family _href hx K.obj)
end AlgebraicGeometry.ProEtale.CondensedRing.IntegralRestriction
