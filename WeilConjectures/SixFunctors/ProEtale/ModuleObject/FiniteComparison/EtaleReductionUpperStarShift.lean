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
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (T : Type) [TopologicalSpace T] [CommRing T]
  [IsTopologicalRing T] [DiscreteTopology T] [Finite T]

section Generic

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

/-- The derived pullback of pro-étale sheaves commutes with the shifts, being isomorphic to the
functor induced by the exact pullback. -/
noncomputable instance commShift_leftDerivedUpperStar : L(ProEtale.upperStar A f).CommShift ℤ :=
  Functor.CommShift.ofIso (leftDerivedUpperStarIsoMapDerivedCategory A f).symm ℤ

instance commShift_leftDerivedUpperStarIsoMapDerivedCategory_hom :
    NatTrans.CommShift (leftDerivedUpperStarIsoMapDerivedCategory A f).hom ℤ := by
  have : NatTrans.CommShift (leftDerivedUpperStarIsoMapDerivedCategory A f).symm.hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ ℤ
  exact NatTrans.CommShift.of_iso_inv (leftDerivedUpperStarIsoMapDerivedCategory A f).symm ℤ

instance commShift_derivedComparisonUpperStarUpperStarIso_hom :
    NatTrans.CommShift (derivedComparisonUpperStarUpperStarIso A f).hom ℤ := by
  dsimp only [derivedComparisonUpperStarUpperStarIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

instance commShift_rightDerivedComparisonBaseChange :
    NatTrans.CommShift (rightDerivedComparisonBaseChange A f) ℤ :=
  NatTrans.CommShift.mateEquiv _ _ _

end Generic

instance commShift_leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom :
    NatTrans.CommShift (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).hom ℤ := by
  dsimp only [leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso, Iso.trans_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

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

end CondensedRing

end AlgebraicGeometry.ProEtale
