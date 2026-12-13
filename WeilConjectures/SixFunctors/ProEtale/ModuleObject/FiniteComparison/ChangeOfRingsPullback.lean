/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateCube
public import WeilConjectures.CategoryTheory.Adjunction.MateConjugateEquivalence
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareCube
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoSymm
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientPullback
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRings
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarDerived
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.RestrictScalarsMate
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsMate
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.RestrictScalarsUnit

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

/-- **The cube of the commutations of `Φ`, `Res` and `Lf^*`**, given the cube of the underived
commutations of the comparison of the two models of finite coefficients, the restrictions of
scalars and the pullbacks (`h`): all functors involved are exact, and the derived commutations
are induced by the underived ones (`CategoryTheory.Functor.mapDerivedCategorySquareIso_cube`). -/
theorem leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_comp_of_cube
    (h : ∀ M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T') Y),
      (upperStarFiniteCoefficientModEquivalenceIso f T).hom.app
          ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) Y)).obj M) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
          ((finiteCoefficientModEquivalenceComapIso Y ρ).hom.app M) ≫
        (upperStarRestrictScalarsIso ρ.ulift f).hom.app
          ((finiteCoefficientModEquivalence Y T').functor.obj M) =
      (finiteCoefficientModEquivalence X T).functor.map
          ((CondensedRing.comapUpperStarIso (Profinite.continuousMapRingObjMap.{u}
            ρ continuous_of_discreteTopology) f).inv.app M) ≫
        (finiteCoefficientModEquivalenceComapIso X ρ).hom.app
          ((CondensedRing.upperStar (Profinite.continuousMapRingObj T') f).obj M) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
          ((upperStarFiniteCoefficientModEquivalenceIso f T').hom.app M))
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T') Y))) :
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
        ((leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T').hom.app K) := by
  have key := Functor.mapDerivedCategorySquareIso_cube
    (upperStarFiniteCoefficientModEquivalenceIso f T)
    (finiteCoefficientModEquivalenceComapIso Y ρ) (finiteCoefficientModEquivalenceComapIso X ρ)
    (upperStarFiniteCoefficientModEquivalenceIso f T')
    (CondensedRing.comapUpperStarIso (Profinite.continuousMapRingObjMap.{u}
      ρ continuous_of_discreteTopology) f).symm
    (upperStarRestrictScalarsIso ρ.ulift f)
    (Iso.ext (NatTrans.ext (funext fun M ↦ by simpa using h M))) K
  simp only [Functor.mapDerivedCategorySquareIso_symm, Iso.symm_inv, Iso.symm_hom] at key
  rw [show Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso Y ρ) =
      finiteCoefficientDerivedEquivalenceComapIso Y ρ from rfl,
    show Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso X ρ) =
      finiteCoefficientDerivedEquivalenceComapIso X ρ from rfl] at key
  have hι := (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1} T))
    f).inv.naturality ((finiteCoefficientDerivedEquivalenceComapIso Y ρ).hom.app K)
  have hε' : (finiteCoefficientDerivedEquivalence X T).functor.map
        (D(Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) X)).map
          ((CondensedRing.upperStar (Profinite.continuousMapRingObj T')
            f).leftDerivedFunctorIsoMapDerivedCategory.inv.app K)) ≫
      (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom.app
          ((L(CondensedRing.upperStar (Profinite.continuousMapRingObj T') f)).obj K) ≫
        (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
          ((finiteCoefficientDerivedEquivalence X T').functor.map
            ((CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
              (Profinite.continuousMapRingObj T') f).hom.app K)) =
      (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom.app
        (D(CondensedRing.upperStar (Profinite.continuousMapRingObj T') f).obj K) := by
    have hn := (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom.naturality
      ((CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
        (Profinite.continuousMapRingObj T') f).hom.app K)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn
    rw [← hn, ← Functor.map_comp_assoc, ← Functor.map_comp]
    erw [Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  dsimp only [Functor.comp_obj, Functor.comp_map] at hι
  simp only [leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso,
    leftDerivedUpperStarRestrictScalarsIso_hom_app,
    CondensedRing.derivedComapLeftDerivedUpperStarIso_hom_app, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc, Functor.map_comp]
  erw [← reassoc_of% hι, Iso.inv_hom_id_app_assoc, reassoc_of% hε']
  congr 1
  simp only [Functor.mapDerivedCategorySquareIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, NatTrans.comp_app, Category.assoc, Functor.map_comp] at key
  simp only [Functor.mapDerivedCategoryNatIso_symm]
  have key' := key =≫ (Sheaf.derivedRestrictScalars _ ρ.ulift).map
    ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1} T')) f).inv.app
      ((finiteCoefficientDerivedEquivalence Y T').functor.obj K))
  simp only [Category.assoc] at key'
  convert key' using 2
  all_goals rfl

variable (T) in
/-- The commutation `f^* ⋙ Φ_X ≅ Φ_Y ⋙ f^*` of the comparison of the two models of finite
coefficients with the pullbacks is the mate, under the adjunctions `f^* ⊣ f_*`, of its
commutation `f_* ⋙ Φ_Y ≅ Φ_X ⋙ f_*` with the pushforwards. -/
lemma mateEquiv_upperStarFiniteCoefficientModEquivalenceIso_inv :
    mateEquiv (CondensedRing.upperStarLowerStarAdjunction (Profinite.continuousMapRingObj T) f)
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)
      (upperStarFiniteCoefficientModEquivalenceIso f T).inv =
    (lowerStarFiniteCoefficientModEquivalenceIso f T).hom :=
  mateEquiv_conjugateIsoEquiv_symm_inverseCompIso _ _ _ _ _

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The commutation `Res ⋙ f^* ≅ f^* ⋙ Res` of the restriction of scalars of module objects with
the pullbacks is the mate, under the adjunctions `f^* ⊣ f_*`, of its commutation
`f_* ⋙ Res ≅ Res ⋙ f_*` with the pushforwards. -/
lemma mateEquiv_comapUpperStarIso_inv :
    mateEquiv (upperStarLowerStarAdjunction Λ' f) (upperStarLowerStarAdjunction Λ f)
      (comapUpperStarIso a f).inv = (comapLowerStarIso a f).hom := by
  rw [← Equiv.eq_symm_apply]
  refine NatTrans.ext (funext fun N ↦ ?_)
  apply ((upperStarLowerStarAdjunction Λ f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hs := unit_mateEquiv_symm (upperStarLowerStarAdjunction Λ' f)
    (upperStarLowerStarAdjunction Λ f) (comapLowerStarIso a f).hom N
  have h := squareCompatible_upperStarLowerStarAdjunction_unit a f N
  simp only [Functor.id_obj, Functor.comp_obj, Functor.pasteSquareIso_hom_app,
    Functor.idSquareIso_hom_app, Category.id_comp] at h
  dsimp only [Functor.id_obj, Functor.comp_obj] at hs ⊢
  rw [← hs, ← h, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  simp

end AlgebraicGeometry.ProEtale.CondensedRing

namespace AlgebraicGeometry.ProEtale

variable {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T') {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The cube of the underived commutations of `Φ`, `Res` and `f^*`**, given the cube of the
commutations of `Φ`, `Res` and the pushforwards `f_*` (`h`): the commutations with the
pullbacks are mates of those with the pushforwards
(`mateEquiv_upperStarFiniteCoefficientModEquivalenceIso_inv`,
`CondensedRing.mateEquiv_comapUpperStarIso_inv`, `mateEquiv_upperStarRestrictScalarsIso_hom_app`),
so this is a cube of mates (`CategoryTheory.mateEquiv_app_cube_converse`). -/
theorem upperStarFiniteCoefficientModEquivalenceIso_hom_app_comp_of_lowerStar
    (h : ∀ K : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T') X),
      (finiteCoefficientModEquivalenceComapIso Y ρ).hom.app
          ((CondensedRing.lowerStar (Profinite.continuousMapRingObj T') f).obj K) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology Y) ρ.ulift).map
          ((lowerStarFiniteCoefficientModEquivalenceIso f T').hom.app K) =
      (finiteCoefficientModEquivalence Y T).functor.map
          ((CondensedRing.comapLowerStarIso (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) f).hom.app K) ≫
        (lowerStarFiniteCoefficientModEquivalenceIso f T).hom.app
          ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) X)).obj K) ≫
        (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
          ((finiteCoefficientModEquivalenceComapIso X ρ).hom.app K))
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T') Y)) :
    (upperStarFiniteCoefficientModEquivalenceIso f T).hom.app
        ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) Y)).obj M) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
        ((finiteCoefficientModEquivalenceComapIso Y ρ).hom.app M) ≫
      (upperStarRestrictScalarsIso ρ.ulift f).hom.app
        ((finiteCoefficientModEquivalence Y T').functor.obj M) =
    (finiteCoefficientModEquivalence X T).functor.map
        ((CondensedRing.comapUpperStarIso (Profinite.continuousMapRingObjMap.{u}
          ρ continuous_of_discreteTopology) f).inv.app M) ≫
      (finiteCoefficientModEquivalenceComapIso X ρ).hom.app
        ((CondensedRing.upperStar (Profinite.continuousMapRingObj T') f).obj M) ≫
      (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
        ((upperStarFiniteCoefficientModEquivalenceIso f T').hom.app M) := by
  have hc := mateEquiv_app_cube_converse
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.continuousMapRingObj T') f)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T')) f)
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.continuousMapRingObj T) f)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)
    (upperStarFiniteCoefficientModEquivalenceIso f T').inv
    (upperStarFiniteCoefficientModEquivalenceIso f T).inv
    (CondensedRing.comapUpperStarIso (Profinite.continuousMapRingObjMap.{u}
      ρ continuous_of_discreteTopology) f).inv
    (upperStarRestrictScalarsIso ρ.ulift f).hom
    (finiteCoefficientModEquivalenceComapIso Y ρ).hom
    (finiteCoefficientModEquivalenceComapIso X ρ).hom (fun K ↦ by
      rw [mateEquiv_upperStarFiniteCoefficientModEquivalenceIso_inv,
        mateEquiv_upperStarFiniteCoefficientModEquivalenceIso_inv,
        CondensedRing.mateEquiv_comapUpperStarIso_inv,
        mateEquiv_upperStarRestrictScalarsIso_hom_app]
      simpa using h K) M
  rw [← cancel_mono ((Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
    ((upperStarFiniteCoefficientModEquivalenceIso f T').inv.app M))]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.comp_obj]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hc, Iso.hom_inv_id_app_assoc]

/-- **The cube of the commutations of `Φ`, `Res` and the pushforwards**: the two composites
`Φ_Y (Res (f_* K)) ⟶ f_* (Res (Φ_X K))` agree. All functors keep the underlying abelian sheaves
and all four commutations are identities on them. -/
theorem finiteCoefficientModEquivalenceComapIso_hom_app_comp_lowerStar
    (K : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T') X)) :
    (finiteCoefficientModEquivalenceComapIso Y ρ).hom.app
        ((CondensedRing.lowerStar (Profinite.continuousMapRingObj T') f).obj K) ≫
      (Sheaf.restrictScalars (Scheme.ProEt.topology Y) ρ.ulift).map
        ((lowerStarFiniteCoefficientModEquivalenceIso f T').hom.app K) =
    (finiteCoefficientModEquivalence Y T).functor.map
        ((CondensedRing.comapLowerStarIso (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) f).hom.app K) ≫
      (lowerStarFiniteCoefficientModEquivalenceIso f T).hom.app
        ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) X)).obj K) ≫
      (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
        ((finiteCoefficientModEquivalenceComapIso X ρ).hom.app K) := by
  apply (sheafCompose (Scheme.ProEt.topology Y)
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map_injective
  ext U x
  rfl

variable {ρ} (hρ : Function.Surjective ρ) {a : ULift.{u + 1} T}
  (ha : RingHom.ker ρ.ulift = Ideal.span {a})

/-- **`Φ` carries the condensed commutation of `Ψ` with pullback to the pro-étale one**: the two
composites `Ψ(Φ(Lf^* N)) ⟶ Lf^*(Φ(Ψ N))`, built from the commutations of `Φ` with `Ψ` and with
`Lf^*` and the commutations of `Ψ` with `Lf^*` of condensed module objects
(`CondensedRing.derivedUpperStarExtendScalarsIso`) and of pro-étale sheaves
(`derivedExtendScalarsPullbackMap`), agree. -/
theorem map_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_comp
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
  map_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_comp_of_cube hρ ha f
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_comp_of_cube f
      (upperStarFiniteCoefficientModEquivalenceIso_hom_app_comp_of_lowerStar ρ f
        (finiteCoefficientModEquivalenceComapIso_hom_app_comp_lowerStar ρ f))) N

end AlgebraicGeometry.ProEtale
