/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarDerivedSingle
public import WeilConjectures.WeilSheaf.SmoothPurityFiniteTateDerived
public import WeilConjectures.WeilSheaf.SmoothPurityFiniteTatePowerReading
import WeilConjectures.Tactic.FirstOrderApply
import WeilConjectures.Tactic.TransportExact

/-!
# Reading the derived finite Tate datum through the finite-coefficient comparison

The derived finite Tate datum `purityFiniteTateDerivedPullbackIso` (the pullback of the finite
Tate power `Λ(1)^{⊗ d}[0]` of module objects), read through the derived finite-coefficient
comparison `D(Φ)` and its commutation with the derived pullbacks
(`leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso`), is the pullback map of the tensor
powers of the étale Tate sheaves placed in degree zero:
`ProEtale.purityFiniteTateDerivedPullbackIso_reading`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {k : Type u} [Field k] [NeZero (ℓ : k)] {X X' : Scheme.{u}}

/-- `leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_singleFunctor` for
`purityFinitePullback`. -/
lemma leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_purityFinite
    (g : X' ⟶ X) (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X)) :
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso g
        (PadicAlgCl.integersModPow ℓ E n)).hom.app ((DerivedCategory.singleFunctor _ 0).obj M) ≫
      L(ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
        (((finiteCoefficientModEquivalence X
          (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.app
          M) ≫
      (ProEtale.singleFunctorCompLeftDerivedUpperStarIso _ g).hom.app
        ((finiteCoefficientModEquivalence X (PadicAlgCl.integersModPow ℓ E n)).functor.obj M) =
    (finiteCoefficientDerivedEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((purityFinitePullback ℓ E n g).singleFunctorCompLeftDerivedFunctorIso.hom.app M) ≫
      ((finiteCoefficientModEquivalence X'
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.app
        _ ≫
      (DerivedCategory.singleFunctor _ 0).map ((purityFiniteUpperStarIso ℓ E n g).hom.app M) := by
  transport_exact
    leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_singleFunctor g _ M

/-- If `a ≫ p = q₁ ≫ q₂ ≫ q₃ ≫ q₄` and `b ≫ p' = p ≫ c`, then
`q₁ ≫ q₂ ≫ q₃ ≫ q₄ ≫ c ≫ r = a ≫ b ≫ p' ≫ r`. -/
private lemma comp_comp_comp_comp_comp_eq_of_eq {C : Type*} [Category C]
    {x₀ x₁ x₂ x₃ x₄ x₅ y z w : C} {a : x₀ ⟶ y} {p : y ⟶ x₄} {q₁ : x₀ ⟶ x₁} {q₂ : x₁ ⟶ x₂}
    {q₃ : x₂ ⟶ x₃} {q₄ : x₃ ⟶ x₄} {b : y ⟶ z} {p' : z ⟶ x₅} {c : x₄ ⟶ x₅} {r : x₅ ⟶ w}
    (h₁ : a ≫ p = q₁ ≫ q₂ ≫ q₃ ≫ q₄) (h₂ : b ≫ p' = p ≫ c) :
    q₁ ≫ q₂ ≫ q₃ ≫ q₄ ≫ c ≫ r = a ≫ b ≫ p' ≫ r := by
  simp only [← reassoc_of% h₁, reassoc_of% h₂]

/-- **The derived finite Tate datum, read through the finite-coefficient comparison**: the
pullback datum `purityFiniteTateDerivedPullbackIso` of the finite Tate power placed in degree
zero, read through the derived finite-coefficient comparison and its commutation with the derived
pullbacks, is the pullback map of the tensor powers of the étale Tate sheaves placed in degree
zero. -/
lemma purityFiniteTateDerivedPullbackIso_reading (g : X' ⟶ X) (f : X ⟶ Spec (.of k)) (d : ℕ) :
    (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso g
        (PadicAlgCl.integersModPow ℓ E n)).inv.app
        ((DerivedCategory.singleFunctor _ 0).obj (purityFiniteTatePower ℓ E n X d)) ≫
      (finiteCoefficientDerivedEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor.map
        (purityFiniteTateDerivedPullbackIso ℓ E n g f d).hom ≫
      ((finiteCoefficientModEquivalence X'
        (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map
        (purityFiniteTatePowerReadingIso ℓ E n (g ≫ f) d).hom =
    L(ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
        (((finiteCoefficientModEquivalence X
          (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.app
          (purityFiniteTatePower ℓ E n X d) ≫
        (DerivedCategory.singleFunctor _ 0).map (purityFiniteTatePowerReadingIso ℓ E n f d).hom) ≫
      (ProEtale.singleFunctorCompLeftDerivedUpperStarIso _ g).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          g).hom.app _ ≫
        ν^*(X')[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)].map
          (Etale.upperStarTateSheafPowMap (integersModPowCoeff.{u} ℓ E n) g d)) := by
  have hA1 := leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso_hom_app_purityFinite ℓ E n
    g (purityFiniteTatePower ℓ E n X d)
  have hA2 := purityFiniteTatePowerReadingIso_pullback ℓ E n g f d
  have hbr := purityFiniteTatePowerPullbackIso_hom_eq ℓ E n g f d
  have hsc := Iso.hom_app_eq_eqToHom_comp_of_heq
    ((g)^*⟦Profinite.integersModPowRingObj ℓ E n⟧.singleFunctorCompLeftDerivedFunctorIso)
    ((purityFinitePullback ℓ E n g).singleFunctorCompLeftDerivedFunctorIso) rfl rfl HEq.rfl
    (purityFiniteTatePower ℓ E n X d)
  simp only [purityFiniteTateDerivedPullbackIso, purityPullbackSingleIso, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom, id_eq]
  rw [show (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
      (Profinite.integersModPowRingObj ℓ E n) g).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj (purityFiniteTatePower ℓ E n X d)) ≫
      ((g)^*⟦Profinite.integersModPowRingObj ℓ E n⟧.mapDerivedCategorySingleFunctor 0).hom.app
        (purityFiniteTatePower ℓ E n X d) =
      (g)^*⟦Profinite.integersModPowRingObj ℓ E n⟧.singleFunctorCompLeftDerivedFunctorIso.hom.app
        (purityFiniteTatePower ℓ E n X d) from rfl, hsc, hbr]
  rw [Functor.map_comp (DerivedCategory.singleFunctor _ 0), eqToHom_map, Category.assoc,
    Category.assoc, eqToHom_trans_assoc]
  simp only [Functor.comp_obj, eqToHom_refl, Category.id_comp]
  have hΦS := ((finiteCoefficientModEquivalence X'
    (PadicAlgCl.integersModPow ℓ E n)).functor.mapDerivedCategorySingleFunctor 0).hom.naturality
    (purityFiniteTatePowerPullbackIso' ℓ E n g f d).hom
  have hP := (ProEtale.singleFunctorCompLeftDerivedUpperStarIso
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).hom.naturality
    (purityFiniteTatePowerReadingIso ℓ E n f d).hom
  have hA1' := (leftDerivedUpperStarFiniteCoefficientDerivedEquivalenceIso g
    (PadicAlgCl.integersModPow ℓ E n)).inv.app
      ((DerivedCategory.singleFunctor _ 0).obj (purityFiniteTatePower ℓ E n X d)) ≫= hA1
  simp only [Functor.comp_map, Functor.comp_obj] at hΦS hP
  rw [Iso.inv_hom_id_app_assoc] at hA1'
  rw [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hΦS]
  rw [← Functor.map_comp, hA2]
  simp only [Functor.map_comp, Category.assoc] at hA1' ⊢
  fo_apply comp_comp_comp_comp_comp_eq_of_eq using hA1', hP

end AlgebraicGeometry.ProEtale
