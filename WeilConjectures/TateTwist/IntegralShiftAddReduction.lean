/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.AffineSpace
public import WeilConjectures.EtaleCohomology.Purity.Smooth.TwistShiftTwistShiftShift
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorShift
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EtaleReductionTensorShiftRight
public import WeilConjectures.TateTwist.IntegralAddReduction
public import WeilConjectures.TateTwist.IntegralShiftAdd

/-!
# The reduction modulo `ℓⁿ` of the additivity of the shifted integral Tate twists

Write `red_X : Dᵇc(X)⟦𝒪_E⟧ ⥤ D(X_ét, Λ)`, `Λ = 𝒪_E ⧸ ℓⁿ`, for the reduction modulo `ℓⁿ` read on
the small étale site. The reductions of the shifted integral Tate twists are the étale twists and
shifts of the unit, `red(𝒪_{E,X}(m)[2m]) ≅ Λ_X(m)[2m]`
(`ProEtale.CondensedRing.etaleReductionIntegralTateTwistShiftIso`). Through these identifications
and the tensor isomorphisms of `red`, the reduction of the additivity
`𝒪_{E,X}(e)[2e] ⊗ᴸ 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X}(d + e)[2(d + e)]`
(`ProEtale.integralTateTwistShiftAddIso`) is the additivity of the étale twist-and-shifts
`(Λ_X(e)[2e])(d)[2d] ≅ Λ_X(e + d)[2(e + d)]` (`Etale.twistShiftTwistShiftIso`), read through the
reassociation `M(d)[2d] ≅ M ⊗ᴸ Λ_X(d)[2d]` (`Etale.twistShiftObjIso`)
(`ProEtale.CondensedRing.etaleReduction_map_integralTateTwistShiftAddIso_inv`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The reduction modulo `ℓⁿ` of the shifted integral Tate twist, read on the étale site, is the
twist-and-shift of the unit: `red(𝒪_{E,X}(m)[2m]) ≅ Λ_X(m)[2m]`, `Λ = 𝒪_E ⧸ ℓⁿ`. -/
noncomputable def etaleReductionIntegralTateTwistShiftIso (m : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (etaleReduction ℓ E n X).obj
        ((shiftFunctor _ (2 * m : ℤ)).obj (integralTateTwistBoundedConstructible ℓ E X.hom m)) ≅
      (Etale.twistShift (integersModPowCoeff.{u} ℓ E n) X.left m).obj
        (Etale.constantComplex (integersModPowCoeff.{u} ℓ E n) X.left) :=
  etaleReductionShiftIso ℓ E n _ (2 * m : ℤ) ≪≫
    (shiftFunctor _ (2 * m : ℤ)).mapIso
      (etaleReductionIntegralTateTwistIso ℓ E n X m ≪≫ (λ_ _).symm)

/-- The derived category of étale sheaves of `Λ`-modules, the ring structure of `Λ` spelled as the
one of a commutative ring, which is the spelling of the étale Tate twists. -/
local macro "𝔻[" X:term ", " l:term ", " E:term ", " n:term "]" : term =>
  `(DerivedCategory (Sheaf ($X).left.smallEtaleTopology
    (@ModuleCat (integersModPowCoeff $l $E $n) CommRing.toRing)))

/-- The identification `red(𝒪_{E,X}(m)) ≅ Λ_X(m)` is compatible with the equalities `a = b`. -/
lemma etaleReduction_map_eqToHom_comp_etaleReductionIntegralTateTwistIso_hom {a b : ℕ}
    (h : a = b) :
    (etaleReduction ℓ E n X).map (eqToHom (congrArg (integralTateTwistBoundedConstructible ℓ E
      X.hom) h)) ≫ (etaleReductionIntegralTateTwistIso ℓ E n X b).hom =
    (etaleReductionIntegralTateTwistIso ℓ E n X a).hom ≫
      eqToHom (congrArg (fun m : ℕ ↦ Etale.tateObject (integersModPowCoeff.{u} ℓ E n) X.left m)
        h) := by
  subst h
  simp

attribute [-instance] ConstantScalarRestriction.ringAbelian ConstantScalarRestriction.fixedAbelian
  ConstantScalarRestriction.ringGrothendieck ConstantScalarRestriction.fixedGrothendieck
  ConstantScalarRestriction.fixedTensorAdditive ConstantScalarRestriction.fixedMonoidal
  ConstantScalarRestriction.fixedSymmetric ConstantScalarRestriction.fixedClosed
  ConstantScalarRestriction.ringMonoidal ConstantScalarRestriction.ringSymmetric
  ConstantScalarRestriction.ringClosed in
attribute [local instance 10000] SymmetricCategory.toBraidedCategory in
attribute [local instance 20000] Etale.sheafBraidedCategory in
attribute [local instance 10000] CommRing.toRing in
/-- The reduction of `𝒪_{E,X}(e)[2e] ⊗ᴸ 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X}(d + e)[2(d + e)]`, read through
`red(𝒪_{E,X}(d + e)[2(d + e)]) ≅ Λ_X(d + e)[2(d + e)]`: the tensor isomorphism of `red`, the
commutations of `red` and of `⊗ᴸ` with the shifts, and the additivity of the étale Tate twists. -/
lemma etaleReduction_map_integralTateTwistShiftAddIso_hom_comp (d e : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (etaleReduction ℓ E n X).map (integralTateTwistShiftAddIso ℓ E X d e).hom ≫
      (etaleReductionShiftIso ℓ E n (integralTateTwistBoundedConstructible ℓ E X.hom (d + e))
        (2 * (d + e : ℕ) : ℤ)).hom ≫
      (shiftFunctor _ (2 * (d + e : ℕ) : ℤ)).map
        (etaleReductionIntegralTateTwistIso ℓ E n X (d + e)).hom =
    (etaleReductionTensorIso ℓ E n _ _).hom ≫
      MonoidalCategoryStruct.whiskerLeft (C := 𝔻[X, ℓ, E, n])
        ((etaleReduction ℓ E n X).obj ((shiftFunctor _ (2 * e : ℤ)).obj
          (integralTateTwistBoundedConstructible ℓ E X.hom e)))
        (etaleReductionShiftIso ℓ E n (integralTateTwistBoundedConstructible ℓ E X.hom d)
          (2 * d : ℤ)).hom ≫
      (((curriedTensor 𝔻[X, ℓ, E, n]).obj ((etaleReduction ℓ E n X).obj
        ((shiftFunctor _ (2 * e : ℤ)).obj
        (integralTateTwistBoundedConstructible ℓ E X.hom e)))).commShiftIso (2 * d : ℤ)).hom.app
          ((etaleReduction ℓ E n X).obj (integralTateTwistBoundedConstructible ℓ E X.hom d)) ≫
      (shiftFunctor 𝔻[X, ℓ, E, n] (2 * d : ℤ)).map
        (MonoidalCategoryStruct.whiskerRight (C := 𝔻[X, ℓ, E, n])
          (etaleReductionShiftIso ℓ E n (integralTateTwistBoundedConstructible ℓ E X.hom e)
            (2 * e : ℤ)).hom
          ((etaleReduction ℓ E n X).obj (integralTateTwistBoundedConstructible ℓ E X.hom d)) ≫
        (((curriedTensor 𝔻[X, ℓ, E, n]).flip.obj ((etaleReduction ℓ E n X).obj
          (integralTateTwistBoundedConstructible ℓ E X.hom d))).commShiftIso (2 * e : ℤ)).hom.app
            ((etaleReduction ℓ E n X).obj (integralTateTwistBoundedConstructible ℓ E X.hom e))) ≫
      (shiftFunctorAdd' 𝔻[X, ℓ, E, n] (2 * e : ℤ) (2 * d) (2 * (d + e : ℕ))
        (by push_cast; ring)).inv.app _ ≫
      (shiftFunctor 𝔻[X, ℓ, E, n] (2 * (d + e : ℕ) : ℤ)).map
        (MonoidalCategoryStruct.tensorHom (C := 𝔻[X, ℓ, E, n])
          (etaleReductionIntegralTateTwistIso ℓ E n X e).hom
          (etaleReductionIntegralTateTwistIso ℓ E n X d).hom ≫
          (Etale.HasTateTwist.twistObjectAddIso (Λ := integersModPowCoeff.{u} ℓ E n) X.left e
            d).hom ≫
          eqToHom (congrArg (Etale.tateObject _ X.left) (by push_cast; ring))) := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have hL := (Iso.eq_comp_inv ((shiftFunctor _ (2 * d : ℤ)).mapIso (etaleReductionTensorIso ℓ E n
    ((shiftFunctor _ (2 * e : ℤ)).obj (integralTateTwistBoundedConstructible ℓ E X.hom e))
    (integralTateTwistBoundedConstructible ℓ E X.hom d)))).2
    ((Category.assoc _ _ _).trans (etaleReduction_map_commShiftIso_tensorLeft' ℓ E n _ _ _))
  have hR := (Iso.eq_comp_inv ((shiftFunctor _ (2 * e : ℤ)).mapIso (etaleReductionTensorIso ℓ E n
    (integralTateTwistBoundedConstructible ℓ E X.hom e)
    (integralTateTwistBoundedConstructible ℓ E X.hom d)))).2
    ((Category.assoc _ _ _).trans (etaleReduction_map_commShiftIso_tensorRight ℓ E n _ _ _))
  have hA := etaleReduction_map_integralTateTwistBoundedConstructibleAddIso_hom ℓ E n X e d
  rw [← Iso.inv_comp_eq] at hA
  have hq := etaleReduction_map_eqToHom_comp_etaleReductionIntegralTateTwistIso_hom ℓ E n X
    (Nat.add_comm e d)
  rw [integralTateTwistShiftAddIso]
  conv_lhs => simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp,
    Category.assoc, eqToIso.hom, Iso.app_inv]
  rw [etaleReductionShiftIso_hom_naturality_assoc, etaleReductionShiftIso_hom_naturality_assoc,
    etaleReduction_map_shiftFunctorAdd'_inv_app_comp_assoc]
  erw [etaleReductionShiftIso_hom_naturality_assoc, reassoc_of% hL]
  rw [← Functor.map_comp_assoc]
  erw [hR]
  rw [Functor.mapIso_inv, Functor.mapIso_inv, ← Functor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  have hn := (shiftFunctorAdd' (DerivedCategory (Sheaf X.left.smallEtaleTopology
    (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)))) (2 * e : ℤ) (2 * d)
    (2 * (d + e : ℕ)) (by push_cast; ring)).inv.naturality (etaleReductionTensorIso ℓ E n
      (integralTateTwistBoundedConstructible ℓ E X.hom e)
      (integralTateTwistBoundedConstructible ℓ E X.hom d)).inv
  rw [Functor.comp_map] at hn
  erw [reassoc_of% hn]
  have key2 : (etaleReductionTensorIso ℓ E n (integralTateTwistBoundedConstructible ℓ E X.hom e)
      (integralTateTwistBoundedConstructible ℓ E X.hom d)).inv ≫
      (etaleReduction ℓ E n X).map ((integralTateTwistBoundedConstructibleAddIso ℓ E X e d).hom ≫
        eqToHom (congrArg (integralTateTwistBoundedConstructible ℓ E X.hom) (Nat.add_comm e d))) ≫
        (etaleReductionIntegralTateTwistIso ℓ E n X (d + e)).hom =
      ((etaleReductionIntegralTateTwistIso ℓ E n X e).hom ⊗ₘ
          (etaleReductionIntegralTateTwistIso ℓ E n X d).hom) ≫
        (Etale.HasTateTwist.twistObjectAddIso (Λ := integersModPowCoeff.{u} ℓ E n) X.left e
          d).hom ≫
        eqToHom (congrArg (Etale.tateObject _ X.left) (by push_cast; ring)) := by
    rw [Functor.map_comp, Category.assoc, hq, reassoc_of% hA, eqToHom_trans]
  simp only [← Functor.map_comp, ← Functor.map_comp_assoc]
  erw [key2]
  rfl

omit [NeZero (ℓ : k)] [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)]
  [FiniteDimensional ℚ_[ℓ] E] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] in
attribute [-instance] ConstantScalarRestriction.ringAbelian ConstantScalarRestriction.fixedAbelian
  ConstantScalarRestriction.ringGrothendieck ConstantScalarRestriction.fixedGrothendieck
  ConstantScalarRestriction.fixedTensorAdditive ConstantScalarRestriction.fixedMonoidal
  ConstantScalarRestriction.fixedSymmetric ConstantScalarRestriction.fixedClosed
  ConstantScalarRestriction.ringMonoidal ConstantScalarRestriction.ringSymmetric
  ConstantScalarRestriction.ringClosed in
attribute [local instance 10000] SymmetricCategory.toBraidedCategory in
attribute [local instance 20000] Etale.sheafBraidedCategory in
/-- `Etale.tensorHom_shift_leftUnitor_inv_eq` for `Λ = 𝒪_E ⧸ ℓⁿ`, the objects being taken in the
derived category of étale sheaves of `Λ`-modules with the ring structure of `Λ` spelled as the one
of a commutative ring. -/
lemma etaleTensorHom_shift_leftUnitor_inv_eq (m m' p : ℤ) (hp : m + m' = p)
    {A' B' a b : 𝔻[X, ℓ, E, n]}
    (s₁ : A' ⟶ a⟦2 * m⟧) (s₂ : B' ⟶ b⟦2 * m'⟧)
    (f : a ⟶ Etale.tateObject (integersModPowCoeff.{u} ℓ E n) X.left m)
    (g : b ⟶ Etale.tateObject (integersModPowCoeff.{u} ℓ E n) X.left m')
    (h : (Etale.twistShift (integersModPowCoeff.{u} ℓ E n) X.left p).obj
        (Etale.constantComplex (integersModPowCoeff.{u} ℓ E n) X.left) =
      (Etale.twistShift (integersModPowCoeff.{u} ℓ E n) X.left (m + m')).obj
        (Etale.constantComplex (integersModPowCoeff.{u} ℓ E n) X.left)) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (s₁ ≫ (shiftFunctor _ (2 * m)).map (f ≫ (λ_ _).inv)) ⊗ₘ
        (s₂ ≫ (shiftFunctor _ (2 * m')).map (g ≫ (λ_ _).inv)) =
      A' ◁ s₂ ≫ (((curriedTensor _).obj A').commShiftIso (2 * m')).hom.app b ≫
        (shiftFunctor _ (2 * m')).map
          (s₁ ▷ b ≫ (((curriedTensor _).flip.obj b).commShiftIso (2 * m)).hom.app a) ≫
        (shiftFunctorAdd' _ (2 * m) (2 * m') (2 * p) (by rw [← hp]; ring)).inv.app _ ≫
        (shiftFunctor _ (2 * p)).map ((f ⊗ₘ g) ≫
          (Etale.HasTateTwist.twistObjectAddIso X.left m m').hom ≫
          eqToHom (congrArg (Etale.tateObject _ X.left) hp) ≫ (λ_ _).inv) ≫
        eqToHom h ≫
        (Etale.twistShiftTwistShiftIso _ X.left m m' (Etale.constantComplex _ X.left)).inv ≫
        (Etale.twistShiftObjIso _ X.left m'
          ((Etale.twistShift _ X.left m).obj (Etale.constantComplex _ X.left))).hom := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  exact Etale.tensorHom_shift_leftUnitor_inv_eq m m' p hp s₁ s₂ f g h

attribute [-instance] ConstantScalarRestriction.ringAbelian ConstantScalarRestriction.fixedAbelian
  ConstantScalarRestriction.ringGrothendieck ConstantScalarRestriction.fixedGrothendieck
  ConstantScalarRestriction.fixedTensorAdditive ConstantScalarRestriction.fixedMonoidal
  ConstantScalarRestriction.fixedSymmetric ConstantScalarRestriction.fixedClosed
  ConstantScalarRestriction.ringMonoidal ConstantScalarRestriction.ringSymmetric
  ConstantScalarRestriction.ringClosed in
attribute [local instance 10000] SymmetricCategory.toBraidedCategory in
attribute [local instance 20000] Etale.sheafBraidedCategory in
attribute [local instance 10000] CommRing.toRing in
/-- `etaleReduction_map_integralTateTwistShiftAddIso_inv`, with the instances of the étale derived
tensor product. -/
theorem etaleReduction_map_integralTateTwistShiftAddIso_inv_aux (d e : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (etaleReduction ℓ E n X).map (integralTateTwistShiftAddIso ℓ E X d e).inv ≫
      (etaleReductionTensorIso ℓ E n _ _).hom ≫
      ((etaleReductionIntegralTateTwistShiftIso ℓ E n X e).hom ⊗ₘ
        (etaleReductionIntegralTateTwistShiftIso ℓ E n X d).hom) =
    (etaleReductionIntegralTateTwistShiftIso ℓ E n X (d + e)).hom ≫
      eqToHom (by push_cast; rw [add_comm]) ≫
      (Etale.twistShiftTwistShiftIso (integersModPowCoeff.{u} ℓ E n) X.left e d
        (Etale.constantComplex (integersModPowCoeff.{u} ℓ E n) X.left)).inv ≫
      (Etale.twistShiftObjIso (integersModPowCoeff.{u} ℓ E n) X.left d
        ((Etale.twistShift (integersModPowCoeff.{u} ℓ E n) X.left e).obj
          (Etale.constantComplex (integersModPowCoeff.{u} ℓ E n) X.left))).hom := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  rw [← cancel_epi ((etaleReduction ℓ E n X).map (integralTateTwistShiftAddIso ℓ E X d e).hom),
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [etaleReductionIntegralTateTwistShiftIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (etaleReduction_map_integralTateTwistShiftAddIso_hom_comp ℓ E n X d e)]
  simp only [Functor.map_comp, Category.assoc]
  have := etaleTensorHom_shift_leftUnitor_inv_eq ℓ E n X (e : ℤ) (d : ℤ) ((d + e : ℕ) : ℤ)
    (by push_cast; ring)
    (etaleReductionShiftIso ℓ E n (integralTateTwistBoundedConstructible ℓ E X.hom e)
      (2 * e : ℤ)).hom
    (etaleReductionShiftIso ℓ E n (integralTateTwistBoundedConstructible ℓ E X.hom d)
      (2 * d : ℤ)).hom
    (etaleReductionIntegralTateTwistIso ℓ E n X e).hom
    (etaleReductionIntegralTateTwistIso ℓ E n X d).hom (by push_cast; rw [add_comm])
  simp only [Functor.map_comp, Category.assoc] at this
  have hT {A B A' B' : DerivedCategory (Sheaf X.left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)))} (f : A ⟶ A') (g : B ⟶ B') :
      (f ⊗ₘ g) = MonoidalCategoryStruct.tensorHom (C := 𝔻[X, ℓ, E, n]) f g := rfl
  have hlu (A : DerivedCategory (Sheaf X.left.smallEtaleTopology
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E n)))) :
      (λ_ A).inv = (MonoidalCategory.leftUnitor (C := 𝔻[X, ℓ, E, n]) A).inv := rfl
  rw [hT, hlu, hlu, hlu]
  exact congrArg (_ ≫ ·) this

/-- **The reduction modulo `ℓⁿ` of the additivity of the shifted integral Tate twists**: through
the identifications `red(𝒪_{E,X}(m)[2m]) ≅ Λ_X(m)[2m]` and the tensor isomorphisms of `red`, the
reduction of the inverse of `𝒪_{E,X}(e)[2e] ⊗ᴸ 𝒪_{E,X}(d)[2d] ≅ 𝒪_{E,X}(d + e)[2(d + e)]` is the
inverse of the additivity `(Λ_X(e)[2e])(d)[2d] ≅ Λ_X(e + d)[2(e + d)]` of the twist-and-shifts,
followed by the reassociation `(Λ_X(e)[2e])(d)[2d] ≅ Λ_X(e)[2e] ⊗ᴸ Λ_X(d)[2d]`. -/
theorem etaleReduction_map_integralTateTwistShiftAddIso_inv (d e : ℕ) :
    haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E n) X.left :=
      HasInvertibleExponent.of_hom X.hom
    (etaleReduction ℓ E n X).map (integralTateTwistShiftAddIso ℓ E X d e).inv ≫
      (etaleReductionTensorIso ℓ E n _ _).hom ≫
      ((etaleReductionIntegralTateTwistShiftIso ℓ E n X e).hom ⊗ₘ
        (etaleReductionIntegralTateTwistShiftIso ℓ E n X d).hom) =
    (etaleReductionIntegralTateTwistShiftIso ℓ E n X (d + e)).hom ≫
      eqToHom (by push_cast; rw [add_comm]) ≫
      (Etale.twistShiftTwistShiftIso (integersModPowCoeff.{u} ℓ E n) X.left e d
        (Etale.constantComplex (integersModPowCoeff.{u} ℓ E n) X.left)).inv ≫
      (Etale.twistShiftObjIso (integersModPowCoeff.{u} ℓ E n) X.left d
        ((Etale.twistShift (integersModPowCoeff.{u} ℓ E n) X.left e).obj
          (Etale.constantComplex (integersModPowCoeff.{u} ℓ E n) X.left))).hom := by
  exact etaleReduction_map_integralTateTwistShiftAddIso_inv_aux ℓ E n X d e

end AlgebraicGeometry.ProEtale.CondensedRing

