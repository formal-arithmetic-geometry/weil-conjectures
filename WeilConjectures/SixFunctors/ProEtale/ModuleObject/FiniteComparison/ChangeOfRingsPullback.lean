/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateCube
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientPullback
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRings
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarDerived
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.RestrictScalarsMate

/-!
# The finite-coefficient comparison, extension of scalars and pullback

Let `ρ : T →+* T'` be a surjective homomorphism of finite discrete commutative rings with
principal kernel and `f : X ⟶ Y` a morphism of schemes. The derived comparison
`Φ = ProEtale.finiteCoefficientDerivedEquivalence` of the two models of finite coefficients
commutes with the derived extensions of scalars `Ψ` along `ρ`
(`ProEtale.finiteCoefficientDerivedEquivalenceExtendScalarsIso`) and with the derived pullbacks
(`ProEtale.leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso`). This file shows that
these commutations are compatible with the commutations of `Ψ` with the derived pullbacks, of
condensed module objects (`ProEtale.CondensedRing.derivedUpperStarExtendScalarsIso`) and of
pro-étale sheaves (`ProEtale.derivedExtendScalarsPullbackMap`).

All the commutations of `Ψ` are mates, under the adjunctions `Ψ ⊣ Res`, of commutations of the
restrictions of scalars (for the first one, this is
`ProEtale.mateEquiv_finiteCoefficientDerivedEquivalenceExtendScalarsIso_hom`), so this is a cube
of mates (`CategoryTheory.mateEquiv_app_cube_converse`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace CategoryTheory

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  {L₁ : C ⥤ C'} {R₁ : C' ⥤ C} {L₂ : D ⥤ D'} {R₂ : D' ⥤ D}

/-- Let `E : C ≌ D` and `E' : C' ≌ D'` be equivalences and `L₁ ⊣ R₁`, `L₂ ⊣ R₂` adjunctions. The
commutation `E ⋙ L₂ ≅ L₁ ⋙ E'` conjugate, along the composite adjunctions, to an isomorphism
`R₁ ⋙ E ≅ E' ⋙ R₂` transported to `E'⁻¹ ⋙ R₁ ≅ R₂ ⋙ E⁻¹` is the mate of this isomorphism. -/
lemma mateEquiv_conjugateIsoEquiv_symm_isoCompInverse (E : C ≌ D) (E' : C' ≌ D')
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (i : R₁ ⋙ E.functor ≅ E'.functor ⋙ R₂) :
    mateEquiv adj₁ adj₂ ((conjugateIsoEquiv (adj₁.comp E'.toAdjunction)
      (E.toAdjunction.comp adj₂)).symm (Iso.isoCompInverse (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft E'.inverse i ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight E'.counitIso _ ≪≫ Functor.leftUnitor _))).hom = i.hom := by
  apply (mateEquiv E'.toAdjunction E.toAdjunction).injective
  rw [iterated_mateEquiv_conjugateEquiv]
  erw [Equiv.apply_symm_apply]
  ext K
  simp [mateEquiv_apply, Iso.isoCompInverse]

end CategoryTheory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] {ρ : T →+* T'} (hρ : Function.Surjective ρ)
  {a : ULift.{u + 1} T} (ha : RingHom.ker ρ.ulift = Ideal.span {a})

/-- **The commutation of `Φ` with the derived extensions of scalars is a mate**: under the
adjunctions `Ψ ⊣ Res`, it corresponds to the commutation of `Φ` with the restrictions of scalars
(`finiteCoefficientDerivedEquivalenceComapIso`). -/
lemma mateEquiv_finiteCoefficientDerivedEquivalenceExtendScalarsIso_hom (X : Scheme.{u}) :
    mateEquiv (Mod.derivedExtendMapDerivedCategoryAdjunction
        (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) X))
      (derivedExtendScalarsAdjunction (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
          ULift.ext (hρ y.down).choose_spec⟩) ha X)
      (finiteCoefficientDerivedEquivalenceExtendScalarsIso X hρ ha).hom =
    (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom :=
  mateEquiv_conjugateIsoEquiv_symm_isoCompInverse _ _ _ _ _

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **`Φ` carries the condensed commutation of `Ψ` with pullback to the pro-étale one**, given
the cube of the commutations of `Φ`, the restrictions of scalars `Res` and the derived pullbacks
(`h`): the two composites `Ψ(Φ(Lf^* N)) ⟶ Lf^*(Φ(Ψ N))` agree. -/
theorem map_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_comp_of_cube
    (h : ∀ K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T') Y)),
      (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).hom.app
          (D(Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) Y)).obj K) ≫
        (L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)).map
          ((finiteCoefficientDerivedEquivalenceComapIso Y ρ).hom.app K) ≫
        (leftDerivedUpperStarRestrictScalarsIso ρ.ulift f).hom.app
          ((finiteCoefficientDerivedEquivalence Y T').functor.obj K) =
      (finiteCoefficientDerivedEquivalence X T).functor.map
          ((CondensedRing.derivedComapLeftDerivedUpperStarIso (Profinite.continuousMapRingObjMap.{u}
            ρ continuous_of_discreteTopology) f).hom.app K) ≫
        (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom.app
          ((L(CondensedRing.upperStar (Profinite.continuousMapRingObj T') f)).obj K) ≫
        (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
          ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T').hom.app K))
    (N : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y))) :
    (derivedExtendScalars (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
        ULift.ext (hρ y.down).choose_spec⟩) ha X).map
        ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).hom.app N) ≫
      (derivedExtendScalarsPullbackMap (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
        ULift.ext (hρ y.down).choose_spec⟩) ha f).app
        ((finiteCoefficientDerivedEquivalence Y T).functor.obj N) ≫
      (L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T')) f)).map
        ((finiteCoefficientDerivedEquivalenceExtendScalarsIso Y hρ ha).hom.app N) =
    (finiteCoefficientDerivedEquivalenceExtendScalarsIso X hρ ha).hom.app
        ((L(CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)).obj N) ≫
      (finiteCoefficientDerivedEquivalence X T').functor.map
        ((CondensedRing.derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u}
          ρ continuous_of_discreteTopology) f).hom.app N) ≫
      (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T').hom.app
        ((Mod.extendScalars (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) Y)).leftDerivedFunctor.obj N) :=
  mateEquiv_app_cube_converse
    (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) Y))
    (derivedExtendScalarsAdjunction (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
      ULift.ext (hρ y.down).choose_spec⟩) ha Y)
    (Mod.derivedExtendMapDerivedCategoryAdjunction
      (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) X))
    (derivedExtendScalarsAdjunction (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
      ULift.ext (hρ y.down).choose_spec⟩) ha X)
    (finiteCoefficientDerivedEquivalenceExtendScalarsIso Y hρ ha).hom
    (finiteCoefficientDerivedEquivalenceExtendScalarsIso X hρ ha).hom
    (CondensedRing.derivedUpperStarExtendScalarsIso (Profinite.continuousMapRingObjMap.{u}
      ρ continuous_of_discreteTopology) f).hom
    (derivedExtendScalarsPullbackMap (φ := ρ.ulift) (fun y ↦ ⟨⟨(hρ y.down).choose⟩,
      ULift.ext (hρ y.down).choose_spec⟩) ha f)
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).hom
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T').hom
    (fun K ↦ by
      rw [mateEquiv_finiteCoefficientDerivedEquivalenceExtendScalarsIso_hom,
        mateEquiv_finiteCoefficientDerivedEquivalenceExtendScalarsIso_hom,
        CondensedRing.mateEquiv_derivedUpperStarExtendScalarsIso_hom,
        derivedExtendScalarsPullbackMap, Equiv.apply_symm_apply]
      exact h K) N

end AlgebraicGeometry.ProEtale
