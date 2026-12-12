/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ComapUpperStarIsoMate
public import WeilConjectures.CategoryTheory.Adjunction.MateCube
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareCube
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoSymm
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.RestrictScalarsUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsMate
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRings
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.DerivedBaseChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EquivalenceCompCoherence

/-!
# Restriction of scalars, derived pullbacks and the two models of finite coefficients

Let `ρ : T →+* T'` be a homomorphism of finite discrete commutative rings and `h : X ⟶ Y` a
morphism of schemes. In both models of finite coefficients, the restriction of scalars along `ρ`
commutes with the derived pullback `Lh^*` (`ProEtale.CondensedRing.derivedComapLeftDerivedUpperStarIso`
for module objects over `T̲`, `ProEtale.leftDerivedUpperStarRestrictScalarsIso` for pro-étale
sheaves of modules). These commutations are compatible with the identifications
`Φ = ProEtale.finiteCoefficientDerivedEquivalence`, which commute with the restrictions of scalars
(`ProEtale.finiteCoefficientDerivedEquivalenceComapIso`) and with the derived pullbacks
(`ProEtale.finiteCoefficientDerivedUpperStarIso`):
`ProEtale.finiteCoefficientDerivedUpperStarIso_comap_cube`.

The proof goes down to the underived functors, all of which are exact:

* on pushforwards all the comparisons are identities of the underlying abelian sheaves;
* the comparisons for the pullbacks are their mates along the adjunctions `h^* ⊣ h_*`
  (`ProEtale.mateEquiv_upperStarFiniteCoefficientModEquivalenceIso_inv`,
  `ProEtale.CondensedRing.comapUpperStarIso_mate`,
  `ProEtale.mateEquiv_upperStarRestrictScalarsIso_hom_app`), so the underived cube for the
  pullbacks follows by the converse cube law of mates
  (`ProEtale.upperStarFiniteCoefficientModEquivalenceIso_comap_cube`);
* exact derivation preserves commutative cubes
  (`CategoryTheory.Functor.mapDerivedCategorySquareIso_cube`), and the derived pullbacks are
  identified with the functors induced by the exact pullbacks.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace CategoryTheory

/-- The mate of an isomorphism `λ : L ⋙ e_Y ≅ e_X ⋙ M` along the adjunctions of equivalences
`e_X` and `e_Y` is the isomorphism `e_X⁻¹ ⋙ L ≅ M ⋙ e_Y⁻¹` obtained by conjugating `λ` with the
equivalences. -/
lemma mateEquiv_toAdjunction_hom {A_X A_Y B_X B_Y : Type*} [Category* A_X] [Category* A_Y]
    [Category* B_X] [Category* B_Y] (eX : A_X ≌ B_X) (eY : A_Y ≌ B_Y) {L : A_X ⥤ A_Y}
    {M : B_X ⥤ B_Y} (lam : L ⋙ eY.functor ≅ eX.functor ⋙ M) :
    mateEquiv eX.toAdjunction eY.toAdjunction lam.hom =
      (Iso.inverseCompIso (Iso.isoCompInverse lam ≪≫ Functor.associator _ _ _)).hom := by
  ext N
  apply eY.functor.map_injective
  rw [Adjunction.functor_map_inverseCompIso_isoCompInverse_hom_app]
  simp [mateEquiv_apply, Equivalence.fun_inv_map]

end CategoryTheory

namespace AlgebraicGeometry.ProEtale

open Scheme

private lemma map_inv_app_hom_app_assoc {C D E : Type*} [Category* C] [Category* D]
    [Category* E] (F : D ⥤ E) {G H : C ⥤ D} (e : G ≅ H) (x : C) {Z : E}
    (k : F.obj (H.obj x) ⟶ Z) :
    F.map (e.inv.app x) ≫ F.map (e.hom.app x) ≫ k = k := by
  simp [← F.map_comp_assoc]

section UpperStar

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (T : Type) [TopologicalSpace T] [CommRing T]
  [IsTopologicalRing T] [DiscreteTopology T] [Finite T]

/-- The commutation `upperStarFiniteCoefficientModEquivalenceIso` of the finite-coefficient
comparison `Φ` with the pullbacks is the mate, along the adjunctions `f^* ⊣ f_*`, of its
commutation `lowerStarFiniteCoefficientModEquivalenceIso` with the pushforwards. -/
lemma mateEquiv_upperStarFiniteCoefficientModEquivalenceIso_inv :
    mateEquiv (CondensedRing.upperStarLowerStarAdjunction (Profinite.continuousMapRingObj T) f)
      (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)
      (upperStarFiniteCoefficientModEquivalenceIso f T).inv =
    (lowerStarFiniteCoefficientModEquivalenceIso f T).hom := by
  apply (mateEquiv (finiteCoefficientModEquivalence X T).toAdjunction
    (finiteCoefficientModEquivalence Y T).toAdjunction).injective
  refine (iterated_mateEquiv_conjugateEquiv _ _ (finiteCoefficientModEquivalence Y T).toAdjunction
    (finiteCoefficientModEquivalence X T).toAdjunction _).trans ?_
  rw [mateEquiv_toAdjunction_hom]
  exact congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _)

end UpperStar

variable {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T') {X Y : Scheme.{u}} (h : X ⟶ Y)

/-- On pushforwards, all the comparisons between the two models of finite coefficients, the
restrictions of scalars and the pushforwards are identities of the underlying abelian sheaves. -/
private lemma lowerStar_comap_cube (K : Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T') X)) :
    (finiteCoefficientModEquivalence Y T).functor.map
        ((CondensedRing.comapLowerStarIso (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) h).hom.app K) ≫
      (lowerStarFiniteCoefficientModEquivalenceIso h T).hom.app
        ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) X)).obj K) ≫
      (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).map
        ((finiteCoefficientModEquivalenceComapIso X ρ).hom.app K) =
    (finiteCoefficientModEquivalenceComapIso Y ρ).hom.app
        ((CondensedRing.lowerStar (Profinite.continuousMapRingObj.{u} T') h).obj K) ≫
    (Sheaf.restrictScalars (ProEt.topology Y) ρ.ulift).map
        ((lowerStarFiniteCoefficientModEquivalenceIso h T').hom.app K) := by
  apply (sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map_injective
  ext U x
  rfl

/-- The form of `lowerStar_comap_cube` with the inverses of `finiteCoefficientModEquivalenceComapIso`. -/
private lemma lowerStar_comap_cube' (K : Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T') X)) :
    (finiteCoefficientModEquivalenceComapIso Y ρ).inv.app
        ((CondensedRing.lowerStar (Profinite.continuousMapRingObj.{u} T') h).obj K) ≫
      (finiteCoefficientModEquivalence Y T).functor.map
        ((CondensedRing.comapLowerStarIso (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) h).hom.app K) ≫
      (lowerStarFiniteCoefficientModEquivalenceIso h T).hom.app
        ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) X)).obj K) =
    (Sheaf.restrictScalars (ProEt.topology Y) ρ.ulift).map
        ((lowerStarFiniteCoefficientModEquivalenceIso h T').hom.app K) ≫
      (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).map
        ((finiteCoefficientModEquivalenceComapIso X ρ).inv.app K) := by
  rw [← cancel_epi ((finiteCoefficientModEquivalenceComapIso Y ρ).hom.app _),
    Iso.hom_inv_id_app_assoc, ← reassoc_of% (lowerStar_comap_cube ρ h K), ← Functor.map_comp,
    Iso.hom_inv_id_app]
  simp

/-- **The underived cube for the pullbacks.** The commutations of `Φ` with the restrictions of
scalars (`finiteCoefficientModEquivalenceComapIso`) and with the pullbacks
(`upperStarFiniteCoefficientModEquivalenceIso`) are compatible with the commutations of the
restrictions of scalars with the pullbacks in the two models of finite coefficients
(`CondensedRing.comapUpperStarIso`, `upperStarRestrictScalarsIso`). By the converse cube law of
mates along the adjunctions `h^* ⊣ h_*`, this follows from the same compatibility on
pushforwards, where all the comparisons are identities. -/
theorem upperStarFiniteCoefficientModEquivalenceIso_comap_cube (M : Mod (Sheaf (ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T') Y)) :
    letI := ρ.ulift.toAlgebra
    (upperStarFiniteCoefficientModEquivalenceIso h T).inv.app
        ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) Y)).obj M) ≫
      (finiteCoefficientModEquivalence X T).functor.map
        ((CondensedRing.comapUpperStarIso (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) h).inv.app M) ≫
      (finiteCoefficientModEquivalenceComapIso X ρ).hom.app
        ((CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} T') h).obj M) =
    (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).map
        ((finiteCoefficientModEquivalenceComapIso Y ρ).hom.app M) ≫
      (upperStarRestrictScalarsIso (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')) h).hom.app
        ((finiteCoefficientModEquivalence Y T').functor.obj M) ≫
      (Sheaf.restrictScalars (ProEt.topology X) ρ.ulift).map
        ((upperStarFiniteCoefficientModEquivalenceIso h T').inv.app M) := by
  let := ρ.ulift.toAlgebra
  have key := mateEquiv_app_cube_converse
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.continuousMapRingObj.{u} T') h)
    (CondensedRing.upperStarLowerStarAdjunction (Profinite.continuousMapRingObj.{u} T) h)
    (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T')) h)
    (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T)) h)
    (CondensedRing.comapUpperStarIso (Profinite.continuousMapRingObjMap.{u} ρ
      continuous_of_discreteTopology) h).inv
    (upperStarRestrictScalarsIso (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')) h).hom
    (upperStarFiniteCoefficientModEquivalenceIso h T').inv
    (upperStarFiniteCoefficientModEquivalenceIso h T).inv
    (finiteCoefficientModEquivalenceComapIso Y ρ).inv
    (finiteCoefficientModEquivalenceComapIso X ρ).inv (fun K ↦ by
      rw [CondensedRing.comapUpperStarIso_mate, mateEquiv_upperStarFiniteCoefficientModEquivalenceIso_inv,
        mateEquiv_upperStarFiniteCoefficientModEquivalenceIso_inv,
        mateEquiv_upperStarRestrictScalarsIso_hom_app]
      erw [Category.id_comp]
      exact lowerStar_comap_cube' ρ h K) M
  rw [← cancel_epi ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).map
    ((finiteCoefficientModEquivalenceComapIso Y ρ).inv.app M)), reassoc_of% key]
  simp [← Functor.map_comp_assoc]
  rfl

/-- The cube of `upperStarFiniteCoefficientModEquivalenceIso_comap_cube` on derived categories, for
the functors induced by the exact functors involved. -/
private lemma mapDerivedCategory_comap_cube (K : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T') Y))) :
    letI := ρ.ulift.toAlgebra
    (Functor.mapDerivedCategorySquareIso (upperStarFiniteCoefficientModEquivalenceIso h T).symm).hom.app
        ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) Y)).mapDerivedCategory.obj K) ≫
      (finiteCoefficientModEquivalence X T).functor.mapDerivedCategory.map
        ((Functor.mapDerivedCategorySquareIso (CondensedRing.comapUpperStarIso
          (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) h).symm).hom.app K) ≫
      (Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso X ρ)).hom.app
        ((CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} T') h).mapDerivedCategory.obj K) =
    (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).mapDerivedCategory.map
        ((Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso Y ρ)).hom.app K) ≫
      (Functor.mapDerivedCategorySquareIso
        (upperStarRestrictScalarsIso (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')) h)).hom.app
          ((finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory.obj K) ≫
      (Sheaf.restrictScalars (ProEt.topology X) ρ.ulift).mapDerivedCategory.map
        ((Functor.mapDerivedCategorySquareIso (upperStarFiniteCoefficientModEquivalenceIso h T').symm).hom.app K) := by
  let : Algebra (ULift.{u + 1} T) (ULift.{u + 1} T') := ρ.ulift.toAlgebra
  exact Functor.mapDerivedCategorySquareIso_cube _ _ _ _ _ _ (by
    refine Iso.ext (NatTrans.ext (funext fun M ↦ ?_))
    simpa using upperStarFiniteCoefficientModEquivalenceIso_comap_cube ρ h M) K


/-- `mapDerivedCategory_comap_cube` transported along the identifications of the derived pullbacks
with the functors induced by the exact pullbacks. -/
private lemma comap_cube_aux (K : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T') Y))) :
    letI := ρ.ulift.toAlgebra
    (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).hom.app
        ((finiteCoefficientModEquivalence Y T).functor.mapDerivedCategory.obj
          ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) Y)).mapDerivedCategory.obj K)) ≫
      (Functor.mapDerivedCategorySquareIso (upperStarFiniteCoefficientModEquivalenceIso h T)).inv.app
        ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) Y)).mapDerivedCategory.obj K) ≫
      (finiteCoefficientModEquivalence X T).functor.mapDerivedCategory.map
        ((CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
          (Profinite.continuousMapRingObj.{u} T) h).inv.app
          ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) Y)).mapDerivedCategory.obj K)) ≫
      (finiteCoefficientModEquivalence X T).functor.mapDerivedCategory.map
        ((CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
          (Profinite.continuousMapRingObj.{u} T) h).hom.app
          ((Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) Y)).mapDerivedCategory.obj K) ≫
        (Functor.mapDerivedCategorySquareIso (CondensedRing.comapUpperStarIso
          (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) h).symm).hom.app K ≫
        (Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) X)).mapDerivedCategory.map
          ((CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
            (Profinite.continuousMapRingObj.{u} T') h).inv.app K)) ≫
      (Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso X ρ)).hom.app
        (L(CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} T') h).obj K) =
    L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).map
        ((Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso Y ρ)).hom.app K) ≫
      ((ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).hom.app
          ((Sheaf.restrictScalars (ProEt.topology Y) ρ.ulift).mapDerivedCategory.obj
            ((finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory.obj K)) ≫
        (Functor.mapDerivedCategorySquareIso
          (upperStarRestrictScalarsIso (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')) h)).hom.app
            ((finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory.obj K) ≫
        (Sheaf.restrictScalars (ProEt.topology X) ρ.ulift).mapDerivedCategory.map
          ((ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1} T')) h).inv.app
            ((finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory.obj K))) ≫
      (Sheaf.restrictScalars (ProEt.topology X) ρ.ulift).mapDerivedCategory.map
        ((ProEtale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1} T')) h).hom.app
            ((finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory.obj K) ≫
          (Functor.mapDerivedCategorySquareIso (upperStarFiniteCoefficientModEquivalenceIso h T')).inv.app K ≫
          (finiteCoefficientModEquivalence X T').functor.mapDerivedCategory.map
            ((CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
              (Profinite.continuousMapRingObj.{u} T') h).inv.app K)) := by
  let : Algebra (ULift.{u + 1} T) (ULift.{u + 1} T') := ρ.ulift.toAlgebra
  have hD := mapDerivedCategory_comap_cube ρ h K
  simp only [Functor.mapDerivedCategorySquareIso_symm, Iso.symm_hom] at hD
  simp only [Functor.map_comp, Category.assoc, map_inv_app_hom_app_assoc,
    Functor.mapDerivedCategorySquareIso_symm, Iso.symm_hom]
  have n1 := (Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso X ρ)).hom.naturality
    ((CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
      (Profinite.continuousMapRingObj.{u} T') h).inv.app K)
  have n2 := (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory
    (ModuleCat.{u + 1} (ULift.{u + 1} T)) h).hom.naturality
    ((Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso Y ρ)).hom.app K)
  dsimp only [Functor.comp_obj, Functor.comp_map] at n1 n2
  rw [n1, reassoc_of% n2, reassoc_of% hD]


/-- **Restriction of scalars and derived pullbacks in the two models of finite coefficients.**
For every module object `K` over `T̲'_Y`, the two composites `Lh^* Φ_T (Res K) ⟶ Res Φ_{T'} (Lh^* K)`
built from the commutations of the identifications `Φ = finiteCoefficientDerivedEquivalence` with
the derived pullbacks (`finiteCoefficientDerivedUpperStarIso`) and with the restrictions of scalars
(`finiteCoefficientDerivedEquivalenceComapIso`), and from the commutations of the restrictions of
scalars with the derived pullbacks (`CondensedRing.derivedComapLeftDerivedUpperStarIso`,
`leftDerivedUpperStarRestrictScalarsIso`), agree. -/
theorem finiteCoefficientDerivedUpperStarIso_comap_cube
    (K : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj.{u} T') Y))) :
    letI := ρ.ulift.toAlgebra
    (finiteCoefficientDerivedUpperStarIso T h).inv.app
        (D(Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) Y)).obj K) ≫
      (finiteCoefficientModEquivalence X T).functor.mapDerivedCategory.map
        ((CondensedRing.derivedComapLeftDerivedUpperStarIso (Profinite.continuousMapRingObjMap.{u} ρ
          continuous_of_discreteTopology) h).hom.app K) ≫
      (finiteCoefficientDerivedEquivalenceComapIso X ρ).hom.app
        (L(CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} T') h).obj K) =
    L((h)^*[ModuleCat.{u + 1} (ULift.{u + 1} T)]).map
        ((finiteCoefficientDerivedEquivalenceComapIso Y ρ).hom.app K) ≫
      (leftDerivedUpperStarRestrictScalarsIso
        (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')) h).hom.app
          ((finiteCoefficientModEquivalence Y T').functor.mapDerivedCategory.obj K) ≫
      D(sheafCompose (ProEt.topology X)
        (ModuleCat.restrictScalars.{u + 1} (algebraMap (ULift.{u + 1} T) (ULift.{u + 1} T')))).map
        ((finiteCoefficientDerivedUpperStarIso T' h).inv.app K) := by
  have := comap_cube_aux ρ h K
  simp only [finiteCoefficientDerivedUpperStarIso, CondensedRing.derivedComapLeftDerivedUpperStarIso,
    leftDerivedUpperStarRestrictScalarsIso, finiteCoefficientDerivedEquivalenceComapIso,
    CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory, Functor.mapDerivedCategorySquareIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, Category.assoc] at this ⊢
  exact this


end AlgebraicGeometry.ProEtale
