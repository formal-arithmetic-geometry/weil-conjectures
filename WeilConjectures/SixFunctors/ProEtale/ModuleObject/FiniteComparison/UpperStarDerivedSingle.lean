/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFunctor
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarDerived

/-!
# The derived finite-coefficient comparison and pullback on objects in degree zero

On a module object `M` placed in degree zero, the commutation
`Lf^* ⋙ D(Φ_X) ≅ D(Φ_Y) ⋙ Lf^*` of the derived finite-coefficient comparison with the derived
pullbacks (`ProEtale.leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso`) is the underived
commutation `Φ_X ∘ f^* ≅ f^* ∘ Φ_Y` (`ProEtale.upperStarFiniteCoefficientModEquivalenceIso`),
through the identifications of the derived functors on objects in degree zero.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (T : Type) [TopologicalSpace T] [CommRing T]
  [IsTopologicalRing T] [DiscreteTopology T] [Finite T]

/-- On objects placed in degree zero, the commutation `Lf^* ⋙ D(Φ_X) ≅ D(Φ_Y) ⋙ Lf^*` is the
underived commutation `Φ_X ∘ f^* ≅ f^* ∘ Φ_Y`. -/
lemma leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_singleFunctor
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) Y)) :
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso f T).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
        (((finiteCoefficientModEquivalence Y T).functor.mapDerivedCategorySingleFunctor 0).hom.app
          M) ≫
      (ProEtale.singleFunctorCompLeftDerivedUpperStarIso _ f).hom.app
        ((finiteCoefficientModEquivalence Y T).functor.obj M) =
    (finiteCoefficientDerivedEquivalence X T).functor.map
        ((CondensedRing.upperStar (Profinite.continuousMapRingObj T)
          f).singleFunctorCompLeftDerivedFunctorIso.hom.app M) ≫
      ((finiteCoefficientModEquivalence X T).functor.mapDerivedCategorySingleFunctor 0).hom.app
        _ ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((upperStarFiniteCoefficientModEquivalenceIso f T).hom.app M) := by
  have h₁ := Functor.mapDerivedCategoryCompIso_hom_app_singleFunctor
    (finiteCoefficientModEquivalence Y T).functor
    (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f) M
  have h₂ := Functor.mapDerivedCategoryNatIso_hom_app_singleFunctor
    (upperStarFiniteCoefficientModEquivalenceIso f T) M
  have h₃ := Functor.mapDerivedCategoryCompIso_hom_app_singleFunctor
    (CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)
    (finiteCoefficientModEquivalence X T).functor M
  have hn := (ProEtale.leftDerivedUpperStarIsoMapDerivedCategory
    (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).inv.naturality
    (((finiteCoefficientModEquivalence Y T).functor.mapDerivedCategorySingleFunctor 0).hom.app M)
  simp only [leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso,
    ProEtale.singleFunctorCompLeftDerivedUpperStarIso,
    Functor.singleFunctorCompLeftDerivedFunctorIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, Category.assoc, Functor.map_comp] at hn ⊢
  rw [← reassoc_of% hn]
  erw [Iso.inv_hom_id_app_assoc]
  rw [h₁, h₂, ← h₃]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rfl

end AlgebraicGeometry.ProEtale
