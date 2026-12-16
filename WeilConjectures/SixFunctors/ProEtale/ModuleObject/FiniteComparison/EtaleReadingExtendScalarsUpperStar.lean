/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionPullbackComparison
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRingsPullback

/-!
# The étale reading, extension of scalars and pullback

Let `ρ : T →+* T'` be a surjective homomorphism of finite discrete commutative rings with
principal kernel and `f : X ⟶ Y` a morphism of schemes. The étale reading `Rν_* Φ` of condensed
module objects over `T` commutes with the derived extensions of scalars `Ψ` along `ρ`, through the
base change map of `Rν_*` and the commutation of `Φ` with `Ψ`, and with the derived pullbacks,
through the base change map of `Rν_*` and the commutation of `Φ` with `Lf^*`. This file shows
that these comparisons are compatible with the commutations of `Ψ` with the derived pullbacks
(`ProEtale.derivedExtendScalarsPullbackMap_app_comp_finiteEtaleReading`): it pastes the cube of
`Rν_*` (`ProEtale.derivedExtendScalarsPullbackMap_app_comp_rightDerivedComparisonBaseChange_app`)
and the cube of `Φ`
(`ProEtale.map_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_comp`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] {ρ : T →+* T'} (hρ : Function.Surjective ρ)
  {a : ULift.{u + 1} T} (ha : RingHom.ker ρ.ulift = Ideal.span {a}) {X Y : Scheme.{u}}
  (f : X ⟶ Y)

/-- **The étale reading carries the commutation of `Ψ` with pullback of condensed module objects
to the étale one**: for a condensed module object `P` over `T` on `Y`, the two composites
`Ψ(Lf^*(Rν_* Φ P)) ⟶ Rν_* Φ (Lf^* (Ψ P))` agree. The first one is the étale commutation `θ` of
`Ψ` with `Lf^*`, followed by the comparisons of the étale reading with `Ψ` and with `Lf^*`; the
second one is the comparisons of the étale reading with `Lf^*` and with `Ψ`, followed by the
condensed commutation of `Ψ` with `Lf^*`. -/
theorem derivedExtendScalarsPullbackMap_app_comp_finiteEtaleReading
    (P : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y))) :
    (Etale.derivedExtendScalarsPullbackMap (ρ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
        ULift.ext (hρ y.down).choose_spec⟩) ha f).app
        (R(ν_*(Y)[ModuleCat.{u + 1} (ULift.{u + 1} T)]).obj
          ((finiteCoefficientDerivedEquivalence Y T).functor.obj P)) ≫
      (L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T')) f)).map
        ((derivedExtendScalarsComparisonLowerStarMap (φ := ρ.ulift) (fun y ↦
            ⟨⟨(hρ y.down).choose⟩, ULift.ext (hρ y.down).choose_spec⟩) ha Y).app
            ((finiteCoefficientDerivedEquivalence Y T).functor.obj P) ≫
          R(ν_*(Y)[ModuleCat.{u + 1} (ULift.{u + 1} T')]).map
            ((finiteCoefficientDerivedEquivalenceExtendScalarsIso Y hρ ha).hom.app P)) ≫
      (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (ULift.{u + 1} T')) f).app
        ((finiteCoefficientDerivedEquivalence Y T').functor.obj
          ((Mod.extendScalars (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) Y)).leftDerivedFunctor.obj P)) ≫
      R(ν_*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T')]).map
        ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T').inv.app
          ((Mod.extendScalars (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) Y)).leftDerivedFunctor.obj P)) =
    (Etale.derivedExtendScalars (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
        ULift.ext (hρ y.down).choose_spec⟩) ha X).map
        ((rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).app
            ((finiteCoefficientDerivedEquivalence Y T).functor.obj P) ≫
          R(ν_*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T)]).map
            ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).inv.app P)) ≫
      (derivedExtendScalarsComparisonLowerStarMap (φ := ρ.ulift) (fun y ↦
          ⟨⟨(hρ y.down).choose⟩, ULift.ext (hρ y.down).choose_spec⟩) ha X).app
          ((finiteCoefficientDerivedEquivalence X T).functor.obj
            ((L(CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)).obj P)) ≫
      R(ν_*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T')]).map
        ((finiteCoefficientDerivedEquivalenceExtendScalarsIso X hρ ha).hom.app
          ((L(CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)).obj P)) ≫
      R(ν_*(X)[ModuleCat.{u + 1} (ULift.{u + 1} T')]).map
        ((finiteCoefficientDerivedEquivalence X T').functor.map
          ((CondensedRing.derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u}
            ρ continuous_of_discreteTopology) f).hom.app P)) := by
  have hν := derivedExtendScalarsPullbackMap_app_comp_rightDerivedComparisonBaseChange_app
    (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩, ULift.ext (hρ y.down).choose_spec⟩) ha f
    ((finiteCoefficientDerivedEquivalence Y T).functor.obj P)
  have hΦ := map_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_comp f hρ ha P
  have hb := (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (ULift.{u + 1} T')) f).naturality
    ((finiteCoefficientDerivedEquivalenceExtendScalarsIso Y hρ ha).hom.app P)
  have hc := (derivedExtendScalarsComparisonLowerStarMap (φ := ρ.ulift) (fun y ↦
    ⟨⟨(hρ y.down).choose⟩, ULift.ext (hρ y.down).choose_spec⟩) ha X).naturality
    ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).inv.app P)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hb hc
  -- `θ_p ≫ Lf^*(Φψ) ≫ (Φf)⁻¹ = Ψ((Φf)⁻¹) ≫ Φψ ≫ Φ(θ_c)`, the cube of `Φ` with inverted `Φf`
  have hΦ' : (derivedExtendScalarsPullbackMap (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
        ULift.ext (hρ y.down).choose_spec⟩) ha f).app
        ((finiteCoefficientDerivedEquivalence Y T).functor.obj P) ≫
      (L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T')) f)).map
        ((finiteCoefficientDerivedEquivalenceExtendScalarsIso Y hρ ha).hom.app P) ≫
      (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T').inv.app
        ((Mod.extendScalars (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) Y)).leftDerivedFunctor.obj P) =
      (derivedExtendScalars (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
          ULift.ext (hρ y.down).choose_spec⟩) ha X).map
          ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).inv.app P) ≫
        (finiteCoefficientDerivedEquivalenceExtendScalarsIso X hρ ha).hom.app
          ((L(CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)).obj P) ≫
        (finiteCoefficientDerivedEquivalence X T').functor.map
          ((CondensedRing.derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u}
            ρ continuous_of_discreteTopology) f).hom.app P) := by
    rw [← cancel_epi ((derivedExtendScalars (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
      ULift.ext (hρ y.down).choose_spec⟩) ha X).map
        ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).hom.app P)),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [reassoc_of% hΦ, Iso.hom_inv_id_app]
    exact congrArg _ (Category.comp_id _)
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hb, reassoc_of% hν, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  rw [← Functor.map_comp, Category.assoc, hΦ', Functor.map_comp, Functor.map_comp,
    ← reassoc_of% hc, Functor.map_comp, Category.assoc]

end AlgebraicGeometry.ProEtale
