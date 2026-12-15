/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/

module

public import WeilConjectures.TateTwist.IntegralReductionTransitionSingle
public import WeilConjectures.Tactic.ExactByKernel
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionTateCondensed

/-!
# The Tate twist step of the compatibility of the canonical orientations, on sheaves

Let `T = 𝒪_{E,X}(d)`, `Λ_m = 𝒪_E ⧸ ℓᵐ`, and let `Φ_m` be the finite-coefficient comparison
`finiteCoefficientModEquivalence` between module objects over `Λ_{m,X}` and pro-étale sheaves of
`Λ_m`-modules. The unshifted Tate twist step `EtaleReductionTateTwistObjectCompatible` was reduced
to a statement about pro-étale complexes
(`etaleReductionTateTwistObjectCompatible_of_finiteCoefficient`). This file reduces it further, to a
statement about sheaves
(`etaleReductionTateTwistObjectCompatible_of_sheaf`): through the identifications
`Φ_m(Λ_m ⊗ T) ≅ ν^*(Λ_{m,X}(1)^{⊗ d})`
(`finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso`), the transition of sheaves
`Λ_{n+1} ⊗ T ⟶ Res(Λ_n ⊗ T)` (`Mod.extendScalarsTransition`), read through `Φ` and followed by
`Res(ν^* S) ≅ ν^*(Res S)`, is `ν^*` of the change of coefficients
`Λ_{n+1,X}(1)^{⊗ d} ⟶ Res Λ_{n,X}(1)^{⊗ d}` (`Etale.tateSheafPowChangeMap`).

## Implementation details

The statement on pro-étale complexes is written over `ULift (𝒪_E ⧸ ℓⁿ)` with the ring structure
`CommRing.toRing`, the spelling of the restriction of scalars, while the condensed transition
(`finiteCoefficientDerivedEquivalence_map_transition_integralTateTwist`) is written with the ring
structure `ULift.ring` of `finiteCoefficientModEquivalence`. The two spellings agree up to
definitional unfolding, but the kernel compares terms under projections such as `Functor.map` by
unfolding them, which is expensive. The bookkeeping lemma `map_comp_eq_of_transition` therefore
takes the functors and isomorphisms of both spellings as separate implicit variables, linked by
equalities of functors and isomorphisms, which the kernel checks without unfolding. The equality
of the conclusion with the statement on pro-étale complexes is left to the kernel
(`exact_by_kernel`). The sheaf statement is a hypothesis written out in full rather than a
definition: the proofs inside the body of a definition are abstracted into auxiliary lemmas, so
that its terms would no longer be syntactically those of the statement on pro-étale complexes.
The unfolding of `finiteCoefficientDerivedEquivalenceIntegralTateTwistIso` is stated as an
application of `IsMapIsoTrans`, which lets the kernel compare it argument by argument.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) {k : Type u}
  [Field k] [NeZero (ℓ : k)] {X : Scheme.{u}}

/-- `finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso`, with its target written
over `ULift (𝒪_E ⧸ ℓⁿ)` with the ring structure `CommRing.toRing`, as in the restriction of
scalars of sheaves. -/
noncomputable def finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso
    (f : X ⟶ Spec (.of k)) (d : ℕ) :
    (finiteCoefficientModEquivalence X (PadicAlgCl.integersModPow ℓ E n)).functor.obj
        ((Mod.extendScalars (integersModPowReduction X ℓ E n)).obj
          (integralTateTwistNat X ℓ E d)) ≅
      ν^*(X)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n))
          CommRing.toRing].obj
        (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E n)) X d) :=
  finiteCoefficientModEquivalenceExtendScalarsIntegralTateTwistNatIso ℓ E n f d

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

/-- `I = Φ (i ≪≫ j) ≪≫ α_Q ≪≫ s N`: the shape of the definition of
`finiteCoefficientDerivedEquivalenceIntegralTateTwistIso`. -/
private def IsMapIsoTrans {M A B P : Type*} [Category* M] [Category* A] [Category* B]
    [Category* P] (Φ : M ⥤ P) (sA : A ⥤ M) (Φm : A ⥤ B) (s : B ⥤ P) {R L : M} {Q : A} {Y : B}
    (I : Φ.obj R ≅ s.obj Y) (i : R ≅ L) (j : L ≅ sA.obj Q) (α : sA ⋙ Φ ≅ Φm ⋙ s)
    (N : Φm.obj Q ≅ Y) : Prop :=
  I = Φ.mapIso (i ≪≫ j) ≪≫ α.app Q ≪≫ s.mapIso N

/-- The bookkeeping behind `finiteCoefficientDerivedEquivalence_transition_eq_of_sheaf`. The
primed functors and isomorphisms are those of the condensed transition `hC`, the unprimed ones
those of the conclusion; they are linked by the last hypotheses. If the condensed transition is
`(Φm t ≫ e)[0]` read through `α₁` (`hC`), if `Iₘ = Φ(iₘ ≪≫ jₘ) ≪≫ αₘ ≪≫ sₘ Nₘ` and if
`Φm t ≫ e ≫ rs N₀ ≫ w = N₁ ≫ M` (`hS`), then the condensed transition read through `I₀` and `ρ`
is `I₁ ≫ s₁ M`. -/
private lemma map_comp_eq_of_transition {A₁ A₀ B₁ B₀ M₁ M₀ P₁ P₀ : Type*} [Category* A₁]
    [Category* A₀] [Category* B₁] [Category* B₀] [Category* M₁] [Category* M₀] [Category* P₁]
    [Category* P₀]
    {Φm₁ : A₁ ⥤ B₁} {Φm₀ : A₀ ⥤ B₀} {cm : A₀ ⥤ A₁} {Dc : M₀ ⥤ M₁} {sA₁ : A₁ ⥤ M₁}
    {sA₀ : A₀ ⥤ M₀}
    {Φ₁' Φ₁ : M₁ ⥤ P₁} {Φ₀' Φ₀ : M₀ ⥤ P₀} {Res' Res : P₀ ⥤ P₁} {rs' rs : B₀ ⥤ B₁}
    {s₁' s₁ : B₁ ⥤ P₁} {s₀' s₀ : B₀ ⥤ P₀}
    (hΦ₁ : Φ₁' = Φ₁) (hΦ₀ : Φ₀' = Φ₀) (hRes : Res' = Res) (hrs : rs' = rs) (hs₁ : s₁' = s₁)
    (hs₀ : s₀' = s₀)
    (α₁ : sA₁ ⋙ Φ₁' ≅ Φm₁ ⋙ s₁') (α₀ : sA₀ ⋙ Φ₀' ≅ Φm₀ ⋙ s₀')
    (ρ' : s₀' ⋙ Res' ≅ rs' ⋙ s₁') (e : cm ⋙ Φm₁ ≅ Φm₀ ⋙ rs') (cI' : Dc ⋙ Φ₁' ≅ Φ₀' ⋙ Res')
    (ρ : s₀ ⋙ Res ≅ rs ⋙ s₁) (cI : Dc ⋙ Φ₁ ≅ Φ₀ ⋙ Res) (hρ : ρ' ≍ ρ) (hcI : cI' ≍ cI)
    (α₁h : sA₁ ⋙ Φ₁ ≅ Φm₁ ⋙ s₁) (α₀h : sA₀ ⋙ Φ₀ ≅ Φm₀ ⋙ s₀) (hα₁ : α₁ ≍ α₁h) (hα₀ : α₀ ≍ α₀h)
    (eh : cm ⋙ Φm₁ ≅ Φm₀ ⋙ rs) (he : e ≍ eh)
    {R₁ L₁ : M₁} {R₀ L₀ : M₀} {Q₁ : A₁} {Q₀ : A₀} {u : R₁ ⟶ Dc.obj R₀} {a₁ : R₁ ⟶ L₁}
    {b₁ : L₁ ⟶ sA₁.obj Q₁} {a₀ : R₀ ⟶ L₀} {b₀ : L₀ ⟶ sA₀.obj Q₀} {t : Q₁ ⟶ cm.obj Q₀}
    (hC : Φ₁'.map u ≫ cI'.hom.app R₀ ≫ Res'.map (Φ₀'.map (a₀ ≫ b₀) ≫ α₀.hom.app Q₀) ≫
        ρ'.hom.app (Φm₀.obj Q₀) =
      Φ₁'.map (a₁ ≫ b₁) ≫ α₁.hom.app Q₁ ≫ s₁'.map (Φm₁.map t ≫ e.hom.app Q₀))
    (i₁ : R₁ ≅ L₁) (j₁ : L₁ ≅ sA₁.obj Q₁) (i₀ : R₀ ≅ L₀) (j₀ : L₀ ≅ sA₀.obj Q₀)
    (hi₁ : i₁.hom = a₁) (hj₁ : j₁.hom = b₁) (hi₀ : i₀.hom = a₀) (hj₀ : j₀.hom = b₀)
    {Y₀ : B₀} {Y₁ Z : B₁} (N₀ : Φm₀.obj Q₀ ≅ Y₀) (N₁ : Φm₁.obj Q₁ ≅ Y₁) (w : rs.obj Y₀ ⟶ Z)
    (M : Y₁ ⟶ Z) {I₀ : Φ₀.obj R₀ ≅ s₀.obj Y₀} {I₁ : Φ₁.obj R₁ ≅ s₁.obj Y₁}
    (hI₀ : IsMapIsoTrans Φ₀ sA₀ Φm₀ s₀ I₀ i₀ j₀ α₀h N₀)
    (hI₁ : IsMapIsoTrans Φ₁ sA₁ Φm₁ s₁ I₁ i₁ j₁ α₁h N₁)
    (hS : Φm₁.map t ≫ eh.hom.app Q₀ ≫ rs.map N₀.hom ≫ w = N₁.hom ≫ M) :
    Φ₁.map u ≫ cI.hom.app R₀ ≫ Res.map I₀.hom ≫ ρ.hom.app Y₀ ≫ s₁.map w = I₁.hom ≫ s₁.map M := by
  unfold IsMapIsoTrans at hI₀ hI₁
  subst hΦ₁ hΦ₀ hRes hrs hs₁ hs₀ hI₀ hI₁ hi₁ hj₁ hi₀ hj₀
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  obtain rfl := eq_of_heq hρ
  obtain rfl := eq_of_heq hcI
  obtain rfl := eq_of_heq hα₁
  obtain rfl := eq_of_heq hα₀
  obtain rfl := eq_of_heq he
  have hn := ρ'.hom.naturality N₀.hom
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [Functor.map_comp, assoc] at hC hS ⊢
  rw [reassoc_of% hn, reassoc_of% hC, ← s₁'.map_comp, ← s₁'.map_comp, ← s₁'.map_comp,
    ← s₁'.map_comp, hS]

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (d : ℕ)

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The unfolding of `finiteCoefficientDerivedEquivalenceIntegralTateTwistIso`. -/
private theorem finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_isMapIsoTrans
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (m : ℕ) :
    IsMapIsoTrans
      (finiteCoefficientDerivedEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val m)).functor
      (DerivedCategory.singleFunctor _ 0)
      (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val m)).functor
      (DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology X.left)
        (@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val m))
          CommRing.toRing)) 0)
      (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E.val m X d)
      ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E.val m).app
        (integralTateTwistBoundedConstructible ℓ E.val X.hom d))
      (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
        (isLocallyFree_integralTateTwistNat ℓ E.val X.hom d).flat)
      ((finiteCoefficientModEquivalence X.left
        (PadicAlgCl.integersModPow ℓ E.val m)).functor.mapDerivedCategorySingleFunctor 0)
      (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val m X.hom d) :=
  rfl

/-- **The condensed transition of the reductions of `𝒪_{E,X}(d)`, from sheaves.** If, through
`Φ_m(Λ_m ⊗ 𝒪_{E,X}(d)) ≅ ν^*(Λ_{m,X}(1)^{⊗ d})`
(`finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso`), the transition of sheaves
`Λ_{n+1} ⊗ 𝒪_{E,X}(d) ⟶ Res(Λ_n ⊗ 𝒪_{E,X}(d))` (`Mod.extendScalarsTransition`), read through `Φ`
and followed by `Res(ν^* S) ≅ ν^*(Res S)`, is `ν^*` of the change of coefficients
`Etale.tateSheafPowChangeMap`, then so is the condensed transition
`red_{n+1} 𝒪_{E,X}(d) ⟶ Res(red_n 𝒪_{E,X}(d))` read on the pro-étale site through
`finiteCoefficientDerivedEquivalenceIntegralTateTwistIso`: this is the hypothesis of
`etaleReductionTateTwistObjectCompatible_of_finiteCoefficient`. -/
theorem finiteCoefficientDerivedEquivalence_transition_eq_of_sheaf (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ)
    (hS :
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      (finiteCoefficientModEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
          ((Mod.extendScalarsTransition _ _ _
            (integersModPowReduction_comp_integersModPowTransition X.left ℓ E.val n)).app
            (integralTateTwistNat X.left ℓ E.val d)) ≫
        (finiteCoefficientModEquivalenceComapIso X.left
          (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app
          ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj
            (integralTateTwistNat X.left ℓ E.val d)) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val n X.hom d).hom ≫
        (asIso (restrictScalarsCompComparisonUpperStar
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left)).inv.app
            (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d) =
      (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val (n + 1) X.hom d).hom ≫
        ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))
          CommRing.toRing].map
          (Etale.tateSheafPowChangeMap (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)
            X.left d)) :
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      (finiteCoefficientDerivedEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
          ((Mod.derivedExtendMapDerivedCategoryAdjunction
              (integersModPowTransition X.left ℓ E.val n)).unit.app
              ((boundedConstructible _).ι.obj
                ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val (n + 1)).obj
                  (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
            (Mod.comap (integersModPowTransition X.left ℓ E.val n)).mapDerivedCategory.map
              ((boundedConstructibleIntegersModPowReductionTransitionIso ℓ E.val n X.left).hom.app
                (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
        (finiteCoefficientDerivedEquivalenceComapIso X.left
          (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app ((boundedConstructible _).ι.obj
            ((boundedConstructibleIntegersModPowReduction X.left ℓ E.val n).obj
              (integralTateTwistBoundedConstructible ℓ E.val X.hom d))) ≫
        (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E.val n X d).hom ≫
        (Functor.mapDerivedCategorySingleFunctor
          (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)) 0).hom.app
              (ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n))
                CommRing.toRing].obj
              (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d)) ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((asIso (restrictScalarsCompComparisonUpperStar
            (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left)).inv.app
              (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d)) =
      (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E.val (n + 1) X d).hom ≫
        (DerivedCategory.singleFunctor _ 0).map
          (ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n +
              1)))
            CommRing.toRing].map
            (Etale.tateSheafPowChangeMap (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val
                n)
              X.left d)) := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  exact_by_kernel map_comp_eq_of_transition
    (I₀ := finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E.val n X d)
    (I₁ := finiteCoefficientDerivedEquivalenceIntegralTateTwistIso ℓ E.val (n + 1) X d)
    (Φm₁ := (finiteCoefficientModEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor)
    (Φm₀ := (finiteCoefficientModEquivalence X.left (PadicAlgCl.integersModPow ℓ E.val n)).functor)
    (cm := Mod.comap (integersModPowTransition X.left ℓ E.val n))
    (Dc := (Mod.comap (integersModPowTransition X.left ℓ E.val n)).mapDerivedCategory)
    (Φ₁' := (finiteCoefficientModEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.mapDerivedCategory)
    (Φ₁ := (finiteCoefficientDerivedEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor)
    (Φ₀' := (finiteCoefficientModEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val n)).functor.mapDerivedCategory)
    (Φ₀ := (finiteCoefficientDerivedEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val n)).functor)
    (Res' := @Functor.mapDerivedCategory (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n))))
          (ObjectProperty.FullSubcategory.category
            (Presheaf.IsSheaf (Scheme.ProEt.topology X.left))) _ _
        (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))))
          (ObjectProperty.FullSubcategory.category
            (Presheaf.IsSheaf (Scheme.ProEt.topology X.left))) _ _
        (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
          (RingHom.ulift.{u + 1, u + 1} (PadicAlgCl.integersModPowTransition ℓ E.val n))) _ _ _)
    (Res := Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X.left)
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
    (rs' := Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
      (RingHom.ulift.{u + 1, u + 1} (PadicAlgCl.integersModPowTransition ℓ E.val n)))
    (rs := Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n))
    (s₁' := DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology X.left)
      (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1))))) 0)
    (s₁ := DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology X.left)
      (@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))
        CommRing.toRing)) 0)
    (s₀' := DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology X.left)
      (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)))) 0)
    (s₀ := DerivedCategory.singleFunctor (Sheaf (Scheme.ProEt.topology X.left)
      (@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n))
        CommRing.toRing)) 0)
    rfl rfl rfl rfl rfl rfl
    ((finiteCoefficientModEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.mapDerivedCategorySingleFunctor 0)
    ((finiteCoefficientModEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val n)).functor.mapDerivedCategorySingleFunctor 0)
    (@Functor.mapDerivedCategorySingleFunctor (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n))))
          (ObjectProperty.FullSubcategory.category
            (Presheaf.IsSheaf (Scheme.ProEt.topology X.left))) _ _
        (Sheaf (Scheme.ProEt.topology X.left)
          (ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))))
          (ObjectProperty.FullSubcategory.category
            (Presheaf.IsSheaf (Scheme.ProEt.topology X.left))) _ _
        (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
          (RingHom.ulift.{u + 1, u + 1} (PadicAlgCl.integersModPowTransition ℓ E.val n))) _ _ _ 0)
    (finiteCoefficientModEquivalenceComapIso X.left (PadicAlgCl.integersModPowTransition ℓ E.val n))
    (Functor.mapDerivedCategorySquareIso (finiteCoefficientModEquivalenceComapIso X.left
      (PadicAlgCl.integersModPowTransition ℓ E.val n)))
    (Functor.mapDerivedCategorySingleFunctor (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
      (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)) 0)
    (finiteCoefficientDerivedEquivalenceComapIso X.left
      (PadicAlgCl.integersModPowTransition ℓ E.val n))
    HEq.rfl HEq.rfl
    ((finiteCoefficientModEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.mapDerivedCategorySingleFunctor 0)
    ((finiteCoefficientModEquivalence X.left
      (PadicAlgCl.integersModPow ℓ E.val n)).functor.mapDerivedCategorySingleFunctor 0)
    HEq.rfl HEq.rfl
    (finiteCoefficientModEquivalenceComapIso X.left (PadicAlgCl.integersModPowTransition ℓ E.val n))
    HEq.rfl (finiteCoefficientDerivedEquivalence_map_transition_integralTateTwist ℓ E.val n X d)
    ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E.val (n + 1)).app
      (integralTateTwistBoundedConstructible ℓ E.val X.hom d))
    (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
      (isLocallyFree_integralTateTwistNat ℓ E.val X.hom d).flat)
    ((boundedConstructibleIntegersModPowReductionCompatibility X.left ℓ E.val n).app
      (integralTateTwistBoundedConstructible ℓ E.val X.hom d))
    (Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _
      (isLocallyFree_integralTateTwistNat ℓ E.val X.hom d).flat)
    (Iso.app_hom _ _) rfl (Iso.app_hom _ _) rfl
    (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val n X.hom d)
    (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val (n + 1) X.hom d)
    _ _ (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_isMapIsoTrans ℓ E d X n)
    (finiteCoefficientDerivedEquivalenceIntegralTateTwistIso_isMapIsoTrans ℓ E d X (n + 1)) hS

/-- **The unshifted Tate twist step, reduced to sheaves.** If, through
`Φ_m(Λ_m ⊗ 𝒪_{E,X}(d)) ≅ ν^*(Λ_{m,X}(1)^{⊗ d})`
(`finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso`), the transition of sheaves
`Λ_{n+1} ⊗ 𝒪_{E,X}(d) ⟶ Res(Λ_n ⊗ 𝒪_{E,X}(d))` (`Mod.extendScalarsTransition`), read through `Φ`
and followed by `Res(ν^* S) ≅ ν^*(Res S)`, is `ν^*` of the change of coefficients
`Λ_{n+1,X}(1)^{⊗ d} ⟶ Res Λ_{n,X}(1)^{⊗ d}` (`Etale.tateSheafPowChangeMap`), then
`EtaleReductionTateTwistObjectCompatible ℓ E d X n` holds. -/
theorem etaleReductionTateTwistObjectCompatible_of_sheaf (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ)
    (hS :
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
        HasInvertibleExponent.of_hom X.hom
      haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
        HasInvertibleExponent.of_hom X.hom
      (finiteCoefficientModEquivalence X.left
          (PadicAlgCl.integersModPow ℓ E.val (n + 1))).functor.map
          ((Mod.extendScalarsTransition _ _ _
            (integersModPowReduction_comp_integersModPowTransition X.left ℓ E.val n)).app
            (integralTateTwistNat X.left ℓ E.val d)) ≫
        (finiteCoefficientModEquivalenceComapIso X.left
          (PadicAlgCl.integersModPowTransition ℓ E.val n)).hom.app
          ((Mod.extendScalars (integersModPowReduction X.left ℓ E.val n)).obj
            (integralTateTwistNat X.left ℓ E.val d)) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology X.left)
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)).map
          (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val n X.hom d).hom ≫
        (asIso (restrictScalarsCompComparisonUpperStar
          (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left)).inv.app
            (Etale.tateSheafPow (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val n)) X.left d) =
      (finiteCoefficientModEquivalenceExtendScalarsTateSheafPowIso ℓ E.val (n + 1) X.hom d).hom ≫
        ν^*(X.left)[@ModuleCat.{u + 1} (ULift.{u + 1} (PadicAlgCl.integersModPow ℓ E.val (n + 1)))
          CommRing.toRing].map
          (Etale.tateSheafPowChangeMap (PadicAlgCl.integersModPowULiftTransition.{u + 1} ℓ E.val n)
            X.left d)) :
    EtaleReductionTateTwistObjectCompatible ℓ E d X n :=
  etaleReductionTateTwistObjectCompatible_of_finiteCoefficient ℓ E d X n
    (finiteCoefficientDerivedEquivalence_transition_eq_of_sheaf ℓ E d X n hS)

end AlgebraicGeometry.ProEtale.CondensedRing
