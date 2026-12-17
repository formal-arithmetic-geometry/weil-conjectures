/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarTensor
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRingsMonoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarTensor
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStarUnit
public import WeilConjectures.TateTwist.EtaleTateSheafPowPullback
public import WeilConjectures.TateTwist.IntegralReduction
public import WeilConjectures.WeilSheaf.SmoothPurityFiniteTateLineReading
public import WeilConjectures.WeilSheaf.SmoothPurityFiniteTatePowers
public import WeilConjectures.CategoryTheory.Monoidal.EqToHomTransport

/-!
# Reading the finite Tate powers with their geometric pullback datum

Through the finite-coefficient comparison `Φ`, the finite Tate power `Λ(1)^{⊗ d}` of module
objects (`ProEtale.purityFiniteTatePower`) is `ν^*` of the tensor power of the étale Tate sheaf
(`ProEtale.purityFiniteTatePowerReadingIso`). This identification carries the pullback datum of
the finite Tate powers (`ProEtale.purityFiniteTatePowerPullbackIso`) to the pullback maps of the
étale Tate powers (`Etale.upperStarTateSheafPowMap`):
`ProEtale.purityFiniteTatePowerReadingIso_pullback`.

## Implementation details

The finite Tate powers are module objects over `Profinite.integersModPowRingObj ℓ E n`, while the
statements about the finite-coefficient comparison are about module objects over
`Profinite.continuousMapRingObj T`. The two condensed rings are definitionally equal, and so are
the two pullback functors, but the kernel times out when comparing the two pullbacks once they are
applied to objects. We therefore work with `ProEtale.purityFinitePullback`, the pullback over
`Profinite.continuousMapRingObj T` with the categories written over
`Profinite.integersModPowRingObj ℓ E n`, to which the statements about the finite-coefficient
comparison apply syntactically, and relate it to the actual pullback by `eqToHom`
(`ProEtale.purityFiniteTatePowerPullbackIso_hom_eq`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  {k : Type u} [Field k] [NeZero (ℓ : k)] {X X' : Scheme.{u}}

/-- The finite Tate power of module objects, read through the finite-coefficient comparison, is
`ν^*` of the tensor power of the étale Tate sheaf. -/
noncomputable def purityFiniteTatePowerReadingIso (f : X ⟶ Spec (.of k)) :
    (d : ℕ) → (finiteCoefficientModEquivalence X (PadicAlgCl.integersModPow ℓ E n)).functor.obj
        (purityFiniteTatePower ℓ E n X d) ≅
      ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)].obj
        (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E n) X d)
  | 0 => finiteCoefficientModEquivalenceUnitIso X _ ≪≫ Functor.Monoidal.εIso _
  | d + 1 => ((finiteCoefficientModEquivalenceTensorIso X _).app _).app _ ≪≫
      tensorIso (purityFiniteTatePowerReadingIso f d)
        (purityFiniteRootTateReadingIso (PadicAlgCl.integersModPow ℓ E n) (ℓ ^ n)
          (pow_pos (Fact.out : ℓ.Prime).pos n) (ringChar_integersModPowCoeff ℓ E n) X
          (isUnit_natCast_pow_of_neZero ℓ n f)) ≪≫
      Functor.Monoidal.μIso _ _ _

/-- The reduction of the integral Tate twist, read through the finite-coefficient comparison
(`finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso`), is the reduction to the
finite Tate power followed by `purityFiniteTatePowerReadingIso`. -/
lemma finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso_eq
    (f : X ⟶ Spec (.of k)) (d : ℕ) :
    finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n f d =
      (finiteCoefficientModEquivalence X _).functor.mapIso
          (purityReduceIntegralTatePowerIso ℓ E n f d) ≪≫
        purityFiniteTatePowerReadingIso ℓ E n f d := by
  induction d with
  | zero =>
    apply Iso.ext
    simp [finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso,
      purityReduceIntegralTatePowerIso, purityFiniteTatePowerReadingIso]
  | succ d ih =>
    apply Iso.ext
    rw [finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso, ih]
    simp only [purityReduceIntegralTatePowerIso, purityFiniteTatePowerReadingIso,
      finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistOneIso,
      purityFiniteRootTateReadingIso, Iso.app_hom,
      Iso.trans_hom, Functor.mapIso_hom, tensorIso_hom, Functor.map_comp, Category.assoc,
      finiteCoefficientModEquivalenceTensorIso_hom_naturality_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- The pullback of module objects over `(𝒪_E ⧸ ℓⁿ)̲`, written with the condensed ring
`C(-, 𝒪_E ⧸ ℓⁿ)` of the finite-coefficient comparison `finiteCoefficientModEquivalence`, so that
the statements about the latter apply to it syntactically. It is
`(g)^*⟦Profinite.integersModPowRingObj ℓ E n⟧`. -/
noncomputable abbrev purityFinitePullback (g : X' ⟶ X) :
    Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X) ⥤
      Mod (Sheaf (Scheme.ProEt.topology X') Ab.{u + 1})
        (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X') :=
  CondensedRing.upperStar (Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)) g

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] in
lemma purityFinitePullback_eq (g : X' ⟶ X) :
    (g)^*⟦Profinite.integersModPowRingObj ℓ E n⟧ = purityFinitePullback ℓ E n g :=
  rfl

/-- The commutation `upperStarFiniteCoefficientModEquivalenceIso` of the finite-coefficient
comparison with pullback, for `purityFinitePullback`. -/
noncomputable def purityFiniteUpperStarIso (g : X' ⟶ X) :
    purityFinitePullback ℓ E n g ⋙
        (finiteCoefficientModEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor ≅
      (finiteCoefficientModEquivalence X (PadicAlgCl.integersModPow ℓ E n)).functor ⋙
        ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g :=
  upperStarFiniteCoefficientModEquivalenceIso g _

/-- The free module objects over `(𝒪_E ⧸ ℓⁿ)̲`, written with the condensed ring `C(-, 𝒪_E ⧸ ℓⁿ)`.
It is `Mod.freeFunctor (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X)`. -/
noncomputable abbrev purityFiniteFree (X : Scheme.{u}) :
    Sheaf (Scheme.ProEt.topology X) Ab.{u + 1} ⥤
      Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X) :=
  Mod.freeFunctor
    (condensedRingObj (Profinite.continuousMapRingObj (PadicAlgCl.integersModPow ℓ E n)) X)

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] in
lemma purityFiniteTateLine_eq (X : Scheme.{u}) :
    purityFiniteTateLine ℓ E n X =
      (purityFiniteFree ℓ E n X).obj (rootsOfUnitySheaf X (ℓ ^ n)) := by
  unfold purityFiniteTateLine
  exact congrArg (fun F ↦ F.obj (rootsOfUnitySheaf X (ℓ ^ n)))
    (rfl : Mod.freeFunctor (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X) =
      purityFiniteFree ℓ E n X)

/-- The commutation `CondensedRing.freeFunctorCompUpperStarIso` of free modules with pullback,
for `purityFinitePullback`. -/
noncomputable def purityFiniteFreeUpperStarIso (g : X' ⟶ X) :
    purityFiniteFree ℓ E n X ⋙ purityFinitePullback ℓ E n g ≅
      (g)^*[Ab.{u + 1}] ⋙ purityFiniteFree ℓ E n X' :=
  CondensedRing.freeFunctorCompUpperStarIso _ g

lemma purityFiniteUpperStarIso_hom_app_unit (g : X' ⟶ X) :
    (purityFiniteUpperStarIso ℓ E n g).hom.app (𝟙_ _) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
          (finiteCoefficientModEquivalenceUnitIso X (PadicAlgCl.integersModPow ℓ E n)).hom ≫
        (Functor.Monoidal.εIso
          (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g)).inv =
      (finiteCoefficientModEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor.map
          (Functor.Monoidal.εIso (purityFinitePullback ℓ E n g)).inv ≫
        (finiteCoefficientModEquivalenceUnitIso X' (PadicAlgCl.integersModPow ℓ E n)).hom :=
  upperStarFiniteCoefficientModEquivalenceIso_hom_app_unit_comp g _

attribute [local instance 30000] CondensedRing.monoidal_upperStar in
lemma purityFiniteUpperStarIso_hom_app_tensor (g : X' ⟶ X)
    (M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X)) :
    (finiteCoefficientModEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor.map
        (δ (purityFinitePullback ℓ E n g) M N) ≫
      ((finiteCoefficientModEquivalenceTensorIso X' _).hom.app _).app _ ≫
      ((purityFiniteUpperStarIso ℓ E n g).hom.app M ⊗ₘ
        (purityFiniteUpperStarIso ℓ E n g).hom.app N) =
    (purityFiniteUpperStarIso ℓ E n g).hom.app (M ⊗ N) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
        (((finiteCoefficientModEquivalenceTensorIso X _).hom.app M).app N) ≫
      δ (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g) _ _ :=
  upperStarFiniteCoefficientModEquivalenceIso_hom_app_tensor _ _ g M N

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] in
lemma η_purityFinitePullback (g : X' ⟶ X) :
    η (g)^*⟦Profinite.integersModPowRingObj ℓ E n⟧ =
      eqToHom (by rw [purityFinitePullback_eq]) ≫ η (purityFinitePullback ℓ E n g) :=
  Functor.OplaxMonoidal.η_eq_eqToHom_comp_of_eq (purityFinitePullback_eq ℓ E n g) rfl

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] in
lemma δ_purityFinitePullback (g : X' ⟶ X) (M N) :
    δ (g)^*⟦Profinite.integersModPowRingObj ℓ E n⟧ M N =
      eqToHom (by rw [purityFinitePullback_eq]) ≫ δ (purityFinitePullback ℓ E n g) M N ≫
        eqToHom (by rw [purityFinitePullback_eq]) :=
  Functor.OplaxMonoidal.δ_eq_eqToHom_comp_of_eq (purityFinitePullback_eq ℓ E n g) rfl M N

/-- The finite Tate line read through the finite-coefficient comparison
(`purityFiniteRootTateReadingIso`), for the roots of unity of order `ℓⁿ`. -/
noncomputable abbrev purityFiniteTateLineReadingIso (f : X ⟶ Spec (.of k)) :=
  purityFiniteRootTateReadingIso (PadicAlgCl.integersModPow ℓ E n) (ℓ ^ n)
    (pow_pos (Fact.out : ℓ.Prime).pos n) (ringChar_integersModPowCoeff ℓ E n) X
    (isUnit_natCast_pow_of_neZero ℓ n f)

/-- The reading of the finite Tate line carries its pullback datum to the pullback map of the
étale Tate sheaves. -/
lemma purityFiniteTateLineReadingIso_pullback (g : X' ⟶ X) (f : X ⟶ Spec (.of k)) :
    (finiteCoefficientModEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor.map
          ((purityFiniteFreeUpperStarIso ℓ E n g).hom.app (rootsOfUnitySheaf X (ℓ ^ n))) ≫
        (finiteCoefficientModEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor.map
          ((purityFiniteFree ℓ E n X').map (upperStarRootsOfUnitySheafHom g (ℓ ^ n))) ≫
        (purityFiniteTateLineReadingIso ℓ E n (g ≫ f)).hom =
      (purityFiniteUpperStarIso ℓ E n g).hom.app
          ((purityFiniteFree ℓ E n X).obj (rootsOfUnitySheaf X (ℓ ^ n))) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
          (purityFiniteTateLineReadingIso ℓ E n f).hom ≫
        (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
          g).hom.app (Etale.tateSheaf (integersModPowCoeff.{u} ℓ E n) X) ≫
        ν^*(X')[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)].map
          (Etale.upperStarTateSheafToTateSheaf (integersModPowCoeff.{u} ℓ E n) g) := by
  exact purityFiniteRootTateReadingIso_pullback (PadicAlgCl.integersModPow ℓ E n) (ℓ ^ n)
    (pow_pos (Fact.out : ℓ.Prime).pos n) (ringChar_integersModPowCoeff ℓ E n)
    (CharP.cast_eq_zero _ _) g (isUnit_natCast_pow_of_neZero ℓ n f)
    (isUnit_natCast_pow_of_neZero ℓ n (g ≫ f))

/-- The pullback datum of the finite Tate powers (`purityFiniteTatePowerPullbackIso`), written
with `purityFinitePullback`. -/
noncomputable def purityFiniteTatePowerPullbackIso' (g : X' ⟶ X) (f : X ⟶ Spec (.of k)) :
    (d : ℕ) → (purityFinitePullback ℓ E n g).obj (purityFiniteTatePower ℓ E n X d) ≅
      purityFiniteTatePower ℓ E n X' d
  | 0 => (Functor.Monoidal.εIso _).symm
  | d + 1 => (Functor.Monoidal.μIso _ _ _).symm ≪≫
      (purityFiniteTatePowerPullbackIso' g f d ⊗ᵢ
        ((purityFinitePullback ℓ E n g).mapIso (eqToIso (purityFiniteTateLine_eq ℓ E n X)) ≪≫
          (purityFiniteFreeUpperStarIso ℓ E n g).app _ ≪≫
          eqToIso (congrArg (fun F ↦ F.obj ((g)^*[Ab.{u + 1}].obj (rootsOfUnitySheaf X (ℓ ^ n))))
            (rfl : purityFiniteFree ℓ E n X' =
              Mod.freeFunctor (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X'))) ≪≫
          (Mod.freeFunctor _).mapIso (purityTateRootPullbackIso ℓ g f n)))

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] in
lemma purityFiniteTatePowerPullbackIso_hom_eq (g : X' ⟶ X) (f : X ⟶ Spec (.of k)) (d : ℕ) :
    (purityFiniteTatePowerPullbackIso ℓ E n g f d).hom =
      eqToHom (congrArg (fun F ↦ F.obj (purityFiniteTatePower ℓ E n X d))
          (purityFinitePullback_eq ℓ E n g)) ≫
        (purityFiniteTatePowerPullbackIso' ℓ E n g f d).hom := by
  induction d with
  | zero =>
    simp only [purityFiniteTatePowerPullbackIso, purityFiniteTatePowerPullbackIso',
      Iso.symm_hom, Functor.Monoidal.εIso_inv]
    exact η_purityFinitePullback ℓ E n g
  | succ d ih =>
    have hl := Iso.hom_app_eq_eqToHom_comp_of_heq
      (freeFunctorCompUpperStarIso (Profinite.integersModPowRingObj ℓ E n) g)
      (purityFiniteFreeUpperStarIso ℓ E n g) rfl rfl HEq.rfl
      (rootsOfUnitySheaf X (ℓ ^ n))
    simp only [purityFiniteTatePowerPullbackIso, purityFiniteTatePowerPullbackIso',
      Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom, Iso.app_hom,
      Functor.mapIso_hom, purityFiniteTateLinePullbackIso, eqToIso.hom, eqToHom_map]
    conv_lhs => rw [δ_purityFinitePullback, ih, hl]
    simp only [Category.assoc]
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, eqToHom_tensorHom_eqToHom,
      eqToHom_trans_assoc]
    congr 2
/-- The reading of the pullback datum of the finite Tate line. -/
lemma purityFiniteTateLinePullback_reading (g : X' ⟶ X) (f : X ⟶ Spec (.of k)) :
    (finiteCoefficientModEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor.map
        ((purityFinitePullback ℓ E n g).map (eqToHom (purityFiniteTateLine_eq ℓ E n X)) ≫
          (purityFiniteFreeUpperStarIso ℓ E n g).hom.app _ ≫
          eqToHom (congrArg (fun F ↦ F.obj ((g)^*[Ab.{u + 1}].obj (rootsOfUnitySheaf X (ℓ ^ n))))
            (rfl : purityFiniteFree ℓ E n X' =
              Mod.freeFunctor (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X'))) ≫
          (Mod.freeFunctor (condensedRingObj (Profinite.integersModPowRingObj ℓ E n) X')).map
            (purityTateRootPullbackIso ℓ g f n).hom) ≫
      (purityFiniteTateLineReadingIso ℓ E n (g ≫ f)).hom =
    (purityFiniteUpperStarIso ℓ E n g).hom.app (purityFiniteTateLine ℓ E n X) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
        (purityFiniteTateLineReadingIso ℓ E n f).hom ≫
      (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        g).hom.app (Etale.tateSheaf (integersModPowCoeff.{u} ℓ E n) X) ≫
      ν^*(X')[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)].map
        (Etale.upperStarTateSheafToTateSheaf (integersModPowCoeff.{u} ℓ E n) g) := by
  have hL := purityFiniteTateLineReadingIso_pullback ℓ E n g f
  simp only [Functor.map_comp, Category.assoc, eqToHom_refl, Category.id_comp]
  erw [hL]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl
/-- **The finite Tate powers and their pullback datum, read through the finite-coefficient
comparison**: `purityFiniteTatePowerReadingIso` carries the pullback datum of the finite Tate
powers (`purityFiniteTatePowerPullbackIso'`, equal to `purityFiniteTatePowerPullbackIso` up to
`purityFiniteTatePowerPullbackIso_hom_eq`) to the pullback maps of the tensor powers of the étale
Tate sheaves (`Etale.upperStarTateSheafPowMap`), through the commutations of the
finite-coefficient comparison and of `ν^*` with the pullbacks. -/
lemma purityFiniteTatePowerReadingIso_pullback (g : X' ⟶ X) (f : X ⟶ Spec (.of k)) (d : ℕ) :
    (finiteCoefficientModEquivalence X' (PadicAlgCl.integersModPow ℓ E n)).functor.map
        (purityFiniteTatePowerPullbackIso' ℓ E n g f d).hom ≫
      (purityFiniteTatePowerReadingIso ℓ E n (g ≫ f) d).hom =
    (purityFiniteUpperStarIso ℓ E n g).hom.app (purityFiniteTatePower ℓ E n X d) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
        (purityFiniteTatePowerReadingIso ℓ E n f d).hom ≫
      (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        g).hom.app _ ≫
      ν^*(X')[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)].map
        (Etale.upperStarTateSheafPowMap (integersModPowCoeff.{u} ℓ E n) g d) := by
  induction d with
  | zero =>
    have h₁ := purityFiniteUpperStarIso_hom_app_unit ℓ E n g
    have h₂ := comparisonUpperStarUpperStarIso_hom_app_unit_comp_η
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g
    simp only [purityFiniteTatePowerPullbackIso', purityFiniteTatePowerReadingIso,
      Etale.upperStarTateSheafPowMap, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
      Category.assoc] at h₁ ⊢
    have h₃ : (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n))
        g).hom.app (𝟙_ _) ≫ ν^*(X')[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)].map
          (η (Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g)) =
        (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
          (η ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]) ≫
        η (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g) ≫
        Functor.LaxMonoidal.ε ν^*(X')[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)] := by
      simpa only [Category.assoc, Functor.Monoidal.η_ε, Category.comp_id] using
        h₂ =≫ Functor.LaxMonoidal.ε ν^*(X')[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]
    erw [h₃]
    have hε : (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
        (Functor.LaxMonoidal.ε ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
          (η ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)]) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id]
    simp only [Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] at h₁ ⊢
    dsimp only [purityFiniteTatePower]
    rw [reassoc_of% hε, reassoc_of% h₁]
  | succ d ih =>
    have hT := purityFiniteUpperStarIso_hom_app_tensor ℓ E n g (purityFiniteTatePower ℓ E n X d)
      (purityFiniteTateLine ℓ E n X)
    have hL := purityFiniteTateLinePullback_reading ℓ E n g f
    have hC := comparisonUpperStarUpperStarIso_hom_app_tensor_comp_δ
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g
      (Etale.tateSheafPow (integersModPowCoeff.{u} ℓ E n) X d)
      (Etale.tateSheaf (integersModPowCoeff.{u} ℓ E n) X)
    simp only [purityFiniteTatePowerPullbackIso', purityFiniteTatePowerReadingIso,
      Etale.upperStarTateSheafPowMap, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      Functor.Monoidal.μIso_hom, tensorIso_hom, Iso.app_hom, Functor.mapIso_hom, eqToIso.hom,
      Functor.map_comp, Category.assoc,
      finiteCoefficientModEquivalenceTensorIso_hom_naturality_assoc]
    simp only [Functor.map_comp, Category.assoc] at hL
    have hC' := hC =≫ μ ν^*(X')[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)] _ _
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id] at hC'
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc]
    rw [ih, hL, ← MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [reassoc_of% hT]
    dsimp only [Etale.tateSheafPow, purityFiniteTatePower]
    have hμδ : ∀ A B, (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
        (μ ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)] A B) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)) g).map
          (δ ν^*(X)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)] A B) = 𝟙 _ := fun A B ↦ by
      rw [← Functor.map_comp, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id]
    rw [reassoc_of% hC', reassoc_of% (hμδ _ _),
      ← Functor.OplaxMonoidal.δ_natural_assoc,
      ← Functor.LaxMonoidal.μ_natural, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc]

end AlgebraicGeometry.ProEtale
