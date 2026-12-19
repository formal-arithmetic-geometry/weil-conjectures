/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChangeShift
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionUpperStarCoherence
public import WeilConjectures.SmoothPurity.OrientationTransitionShift
public import WeilConjectures.WeilSheaf.SmoothPurityCoefficientPullShift

/-!
# The reduction comparison of the pullbacks commutes with the shifts

For a morphism `g : Z ⟶ Y` of schemes of finite type over a field, the isomorphism
`(g^* K)_{𝒪_E ⧸ ℓⁿ} ≅ g^* (K_{𝒪_E ⧸ ℓⁿ})` of the étale readings of the reductions modulo `ℓⁿ`
(`ProEtale.CondensedRing.etaleReductionUpperStarIso`) commutes with the shifts
(`ProEtale.CondensedRing.etaleReductionUpperStarIso_hom_app_shift`), for the commutations of the
pullbacks, of the reductions (`boundedConstructibleIntegersModPowReductionShiftIso`) and of the
étale readings with the shifts.

## Implementation details

`ProEtale.CondensedRing.finiteEtaleReadingUpperStarHom'` and
`ProEtale.CondensedRing.etaleReductionUpperStarMap'` restate the comparisons with the associators
made explicit, so that the shift structures of the composite functors match those of their
constituents.

The proofs equip the derived pullback of pro-étale sheaves with the shift structure transported
from the functor induced by the exact pullback
(`ProEtale.commShiftLeftDerivedUpperStarOfIso`), for which
`ProEtale.leftDerivedUpperStarIsoMapDerivedCategory` commutes with the shifts. This is not
definitionally the global instance `ProEtale.commShiftLeftDerivedUpperStar`, so it and the
compatibilities depending on it are only local instances of this file; the statements of the
file do not involve them.
-/


@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (T : Type) [TopologicalSpace T] [CommRing T]
  [IsTopologicalRing T] [DiscreteTopology T] [Finite T]

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

/-- The shift structure on the derived pullback of pro-étale sheaves transported from the functor
induced by the exact pullback, to which it is isomorphic. It is only used locally in this file
(see the implementation details). -/
@[instance_reducible]
noncomputable def commShiftLeftDerivedUpperStarOfIso : L(ProEtale.upperStar A f).CommShift ℤ :=
  Functor.CommShift.ofIso (leftDerivedUpperStarIsoMapDerivedCategory A f).symm ℤ

attribute [local instance] commShiftLeftDerivedUpperStarOfIso

lemma commShift_leftDerivedUpperStarIsoMapDerivedCategory_hom :
    NatTrans.CommShift (leftDerivedUpperStarIsoMapDerivedCategory A f).hom ℤ := by
  have : NatTrans.CommShift (leftDerivedUpperStarIsoMapDerivedCategory A f).symm.hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ ℤ
  exact NatTrans.CommShift.of_iso_inv (leftDerivedUpperStarIsoMapDerivedCategory A f).symm ℤ

attribute [local instance] commShift_leftDerivedUpperStarIsoMapDerivedCategory_hom

lemma commShift_derivedComparisonUpperStarUpperStarIso_hom :
    NatTrans.CommShift (derivedComparisonUpperStarUpperStarIso A f).hom ℤ := by
  dsimp only [derivedComparisonUpperStarUpperStarIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

attribute [local instance] commShift_derivedComparisonUpperStarUpperStarIso_hom

lemma commShift_rightDerivedComparisonBaseChange :
    NatTrans.CommShift (rightDerivedComparisonBaseChange A f) ℤ :=
  NatTrans.CommShift.mateEquiv _ _ _

attribute [local instance] commShift_rightDerivedComparisonBaseChange

lemma commShift_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom :
    NatTrans.CommShift (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).hom ℤ := by
  dsimp only [leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso, Iso.trans_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

attribute [local instance] commShift_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom

namespace CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {Z Y : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (g : Z ⟶ Y)

/-- `finiteEtaleReadingUpperStarIso` with the associators made explicit. -/
noncomputable def finiteEtaleReadingUpperStarHom' :
    boundedConstructibleUpperStar (Profinite.integersModPowRingObj ℓ E n) ℓ g ⋙
        finiteEtaleReading ℓ E n Z ⟶
      finiteEtaleReading ℓ E n Y ⋙
        L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left) :=
  (Functor.associator (boundedConstructibleUpperStar (Profinite.integersModPowRingObj ℓ E n) ℓ g)
      (boundedConstructible
        (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) Z.left)).ι
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor ⋙
        R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]))).inv ≫
    Functor.whiskerRight (boundedConstructibleUpperStarCompatibility
      (Profinite.integersModPowRingObj ℓ E n) ℓ g).hom
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor ⋙
        R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])) ≫
    (Functor.associator (boundedConstructible _).ι
      L((g.left)^*⟦Profinite.integersModPowRingObj ℓ E n⟧)
      ((finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor ⋙
        R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]))).hom ≫
    Functor.whiskerLeft (boundedConstructible (condensedRingObj
        (Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)) Y.left)).ι
      (Functor.associator
        L((g.left)^*⟦Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)⟧)
        (finiteCoefficientDerivedEquivalence Z.left (PadicAlgCl.integersModPow ℓ E n)).functor
        R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).inv ≫
    Functor.whiskerLeft (boundedConstructible _).ι (Functor.whiskerRight
      (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso g.left
        (PadicAlgCl.integersModPow ℓ E n)).hom
      R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])) ≫
    Functor.whiskerLeft (boundedConstructible _).ι (Functor.associator
      (finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor
      L(ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left)
      R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).hom ≫
    (Functor.associator (boundedConstructible _).ι
      (finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor
      (L(ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left) ⋙
        R(ν_*(Z.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]))).inv ≫
    (asIso (Functor.whiskerLeft ((boundedConstructible _).ι ⋙
        (finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor)
      (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        g.left))).inv ≫
    (Functor.associator ((boundedConstructible _).ι ⋙
        (finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor)
      R(ν_*(Y.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left)).inv ≫
    Functor.whiskerRight (Functor.associator (boundedConstructible _).ι
        (finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor
        R(ν_*(Y.left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)])).hom
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left)

lemma finiteEtaleReadingUpperStarHom'_eq :
    finiteEtaleReadingUpperStarHom' ℓ E n g = (finiteEtaleReadingUpperStarIso ℓ E n g).hom := by
  ext M
  simp only [finiteEtaleReadingUpperStarHom', finiteEtaleReadingUpperStarIso, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Category.id_comp, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]

instance commShift_finiteEtaleReadingUpperStarHom' :
    NatTrans.CommShift (finiteEtaleReadingUpperStarHom' ℓ E n g) ℤ := by
  dsimp only [finiteEtaleReadingUpperStarHom']
  have := NatTrans.CommShift.of_iso_inv (asIso (Functor.whiskerLeft ((boundedConstructible _).ι ⋙
      (finiteCoefficientDerivedEquivalence Y.left (PadicAlgCl.integersModPow ℓ E n)).functor)
    (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
      g.left))) ℤ
  -- split the composite: the spellings of the pullbacks meet at the junctions
  repeat' refine @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ ?_ ?_
  all_goals infer_instance

instance commShift_finiteEtaleReadingUpperStarIso_hom :
    NatTrans.CommShift (finiteEtaleReadingUpperStarIso ℓ E n g).hom ℤ := by
  rw [← finiteEtaleReadingUpperStarHom'_eq]
  infer_instance

instance commShift_boundedConstructibleUpperStarIntegersModPowReductionIso_hom :
    NatTrans.CommShift (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n g).hom ℤ := by
  dsimp only [boundedConstructibleUpperStarIntegersModPowReductionIso,
    integersModPowReductionUpperStarIso]
  refine @NatTrans.CommShift.preimageIso_whiskeringRight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  have := NatTrans.CommShift.of_iso_inv (boundedConstructibleIntegersModPowReductionCompatibility
    Y.left ℓ E n) ℤ
  have := NatTrans.CommShift.of_iso_inv (boundedConstructibleUpperStarCompatibility
    (Profinite.integersModPowRingObj ℓ E n) ℓ g) ℤ
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  repeat' refine @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ ℤ _ _ _ _ _ _ ?_ ?_
  all_goals infer_instance

/-- `etaleReductionUpperStarIso`, as a natural transformation between the composites
`f^* ⋙ red ⋙ ρ` and `(red ⋙ ρ) ⋙ Lf^*`, with the associators made explicit. -/
noncomputable def etaleReductionUpperStarMap' :
    boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g ⋙
        (boundedConstructibleIntegersModPowReduction Z.left ℓ E n ⋙ finiteEtaleReading ℓ E n Z) ⟶
      (boundedConstructibleIntegersModPowReduction Y.left ℓ E n ⋙ finiteEtaleReading ℓ E n Y) ⋙
        L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (boundedConstructibleUpperStarIntegersModPowReductionIso ℓ E n g).hom
      (finiteEtaleReading ℓ E n Z) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (boundedConstructibleIntegersModPowReduction Y.left ℓ E n)
      (finiteEtaleReadingUpperStarIso ℓ E n g).hom ≫
    (Functor.associator _ _ _).inv

instance commShift_etaleReductionUpperStarMap' :
    NatTrans.CommShift (etaleReductionUpperStarMap' ℓ E n g) ℤ := by
  dsimp only [etaleReductionUpperStarMap']
  infer_instance

lemma etaleReductionUpperStarMap'_app (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (etaleReductionUpperStarMap' ℓ E n g).app K =
      (etaleReductionUpperStarIso ℓ E n g).hom.app K := by
  rw [etaleReductionUpperStarIso_eq]
  simp [etaleReductionUpperStarMap']

/-- **The reduction comparison of the pullbacks commutes with the shifts**: through the
commutations of the pullbacks, of the reductions
(`boundedConstructibleIntegersModPowReductionShiftIso`) and of the étale readings with the shifts,
the isomorphism `(f^* K)_{𝒪_E ⧸ ℓⁿ} ≅ f^* (K_{𝒪_E ⧸ ℓⁿ})` at `K⟦q⟧` is the one at `K` shifted
by `q`. -/
theorem etaleReductionUpperStarIso_hom_app_shift
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (q : ℤ) :
    (finiteEtaleReading ℓ E n Z).map
        ((boundedConstructibleIntegersModPowReduction Z.left ℓ E n).map
          (((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).commShiftIso
            q).hom.app K) ≫
        (boundedConstructibleIntegersModPowReductionShiftIso ℓ E n Z.left
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).obj K) q).hom) ≫
      ((finiteEtaleReading ℓ E n Z).commShiftIso q).hom.app
        ((boundedConstructibleIntegersModPowReduction Z.left ℓ E n).obj
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g).obj K)) ≫
      (etaleReductionUpperStarIso ℓ E n g).hom.app K⟦q⟧' =
    (etaleReductionUpperStarIso ℓ E n g).hom.app (K⟦q⟧) ≫
      L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g.left).map
        ((finiteEtaleReading ℓ E n Y).map
            (boundedConstructibleIntegersModPowReductionShiftIso ℓ E n Y.left K q).hom ≫
          ((finiteEtaleReading ℓ E n Y).commShiftIso q).hom.app
            ((boundedConstructibleIntegersModPowReduction Y.left ℓ E n).obj K)) ≫
      (L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        g.left).commShiftIso q).hom.app
          ((finiteEtaleReading ℓ E n Y).obj ((boundedConstructibleIntegersModPowReduction Y.left
            ℓ E n).obj K)) := by
  have h := NatTrans.shift_app_comm (etaleReductionUpperStarMap' ℓ E n g) q K
  simp only [Functor.commShiftIso_comp_hom_app,
    boundedConstructibleIntegersModPowReduction_commShiftIso_hom_app,
    etaleReductionUpperStarMap'_app, Functor.map_comp, Category.assoc] at h
  rw [Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc]
  convert h using 3
  on_goal 8 => congr 1
  all_goals rfl

end CondensedRing

end AlgebraicGeometry.ProEtale
