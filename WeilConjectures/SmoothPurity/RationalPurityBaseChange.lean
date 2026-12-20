/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.RationalPurityIso
public import WeilConjectures.SmoothPurity.UpperShriekBaseChangeReduction
public import WeilConjectures.WeilSheaf.SmoothPurityOrientationBaseChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.CoefficientChangeIntegralRational
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangeIntegral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ProjectionMapExtendScalars
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperAmbient
import WeilConjectures.Tactic.ExactModProofs

/-!
# Base change of the smooth purity isomorphism with coefficients in `E`

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` and consider a cartesian square of separated
`k`-schemes of finite type
```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```
with `f` and `f'` smooth of pure relative dimension `d`. This file proves that the purity
isomorphism `γ_{f,E}(K) : f^* K (d)[2d] ≅ f^! K` with coefficients in `E`
(`ProEtale.CondensedRing.ContinuousMapRingObj.smoothPurityIso`) is compatible with base change:
the exceptional base change map `β : g'^* f^! K ⟶ f'^! g^* K` satisfies
`β ∘ g'^* γ_f(K) = γ_{f'}(g^* K)`, the sources being identified by the tensor structure of `g'^*`,
the comparison `g'^* f^* ≅ f'^* g^*` and the canonical identification
`g'^* E_X(d)[2d] ≅ E_{X'}(d)[2d]` (`ContinuousMapRingObj.upperStarTateTwistIso`)
(`ProEtale.CondensedRing.ContinuousMapRingObj.smoothPurityIso_baseChange`).

## The proof

Every object of `Dᵇc(Y)⟦E̲⟧` is the extension of scalars `T P` of an object `P` with
coefficients in `𝒪_E`, `T` being a localization functor. At `T P` the statement is the extension
of scalars of the base change of `γ_{f,𝒪_E}`
(`PadicIntegersRingObj.smoothPurityIso_baseChange_upperStarIntegralTateTwistShiftIso`), read
through the coefficient comparisons. These comparisons are compatible with the tensor structures
(`ProEtale.CondensedRing.boundedConstructibleUpperStarExtendScalarsIso_hom_app_tensor_δ`), with
the pullback square comparisons
(`ProEtale.CondensedRing.boundedConstructiblePullbackSquareComparison_extendScalars`) and with the
exceptional base change maps (`ContinuousMapRingObj.map_upperShriekBaseChange_app_comp`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

/-- Moving an isomorphism of the form `i ⊗ j` across an equation. -/
private lemma eq_comp_tensorHom_of_eq_comp_whiskerRight_whiskerLeft {C : Type*} [Category* C]
    [MonoidalCategory C] {Z P Q A A' B B' : C} (p : Z ⟶ P) (q : P ⟶ Q) (r : Q ⟶ A' ⊗ B')
    {W : C} (x₁ : Z ⟶ W) (x₂ : W ⟶ A ⊗ B) (i : A ≅ A') (j : B ≅ B')
    (h : x₁ ≫ x₂ = p ≫ q ≫ r ≫ i.inv ▷ B' ≫ A ◁ j.inv) :
    p ≫ q ≫ r = x₁ ≫ x₂ ≫ (i.hom ⊗ₘ j.hom) := by
  rw [reassoc_of% h]
  simp [tensorHom_def']

/-- Rearranging whiskerings along an equation `a₁ ≫ a₂ ≫ a₃ = b₁ ≫ b₂ ≫ b₃`. -/
private lemma whiskerRight_whiskerLeft_eq_tensorHom_comp {C : Type*} [Category* C]
    [MonoidalCategory C] {U₀ U₁ U₂ U₃ U₁' U₂' V₀ V₁ V₀' : C} (a₁ : U₀ ⟶ U₁) (a₂ : U₁ ⟶ U₂)
    (a₃ : U₂ ⟶ U₃) (t : V₀ ⟶ V₁) (b₁ : U₀ ⟶ U₁') (b₂ : U₁' ⟶ U₂') (b₃ : U₂' ⟶ U₃) (i : V₀ ≅ V₀')
    (h : a₁ ≫ a₂ ≫ a₃ = b₁ ≫ b₂ ≫ b₃) :
    a₁ ▷ V₀ ≫ U₁ ◁ t ≫ a₂ ▷ V₁ ≫ a₃ ▷ V₁ =
      (b₁ ⊗ₘ i.hom) ≫ b₂ ▷ V₀' ≫ b₃ ▷ V₀' ≫ U₃ ◁ (i.inv ≫ t) := by
  have e₁ : a₁ ▷ V₀ ≫ U₁ ◁ t ≫ a₂ ▷ V₁ ≫ a₃ ▷ V₁ = (a₁ ≫ a₂ ≫ a₃) ▷ V₀ ≫ U₃ ◁ t := by
    simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc, whisker_exchange]
  have e₂ : (b₁ ⊗ₘ i.hom) ≫ b₂ ▷ V₀' ≫ b₃ ▷ V₀' ≫ U₃ ◁ (i.inv ≫ t) =
      (b₁ ≫ b₂ ≫ b₃) ▷ V₀ ≫ U₃ ◁ t := by
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc, whiskerLeft_comp,
      whisker_exchange_assoc, whiskerLeft_hom_inv_assoc]
  rw [e₁, e₂, h]

section Ambient

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  [∀ X : Scheme.{u}, Limits.PreservesFiniteLimits (Mod.extendScalars (coefficientMap a X))]
  {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **(Pull) is monoidal**: for a flat coefficient change `a`, the comparison
`T(Lf^* K) ≅ Lf^*(T K)` commutes with the tensor comparisons of `Lf^*` and of the extension of
scalars `T`. -/
theorem derivedPullIso_hom_app_tensor_comp
    (K M : DerivedCategory
      (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    (derivedPullIso a f).hom.app (K ⊗ M) ≫
        L((f)^*⟦Λ'⟧).map (((derivedExtendScalarsTensorIso a Y).hom.app K).app M) ≫
        ((leftDerivedUpperStarTensor Λ' f).app
          (L(Mod.extendScalars (coefficientMap a Y)).obj K)).app
          (L(Mod.extendScalars (coefficientMap a Y)).obj M) =
      L(Mod.extendScalars (coefficientMap a X)).map
          (((leftDerivedUpperStarTensor Λ f).app K).app M) ≫
        ((derivedExtendScalarsTensorIso a X).hom.app (L((f)^*⟦Λ⟧).obj K)).app
          (L((f)^*⟦Λ⟧).obj M) ≫
        ((derivedPullIso a f).hom.app K ⊗ₘ (derivedPullIso a f).hom.app M) := by
  have h := comparisonCompatible_derivedPullIso a f K M
  dsimp only [Functor.comp_obj, curriedTensor_obj_obj, Iso.symm_inv, Iso.symm_hom,
    curriedTensor_map_app, curriedTensor_obj_map] at h
  have hh := eq_comp_tensorHom_of_eq_comp_whiskerRight_whiskerLeft _ _ _ _ _
    ((derivedPullIso a f).app K) ((derivedPullIso a f).app M) h
  rw [Iso.app_hom, Iso.app_hom] at hh
  exact hh

end Ambient

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ)
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] in
lemma boundedConstructibleExtendScalars_map_hom_eq_coefficientMap
    {K L : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧} (φ : K ⟶ L) :
    ((boundedConstructibleExtendScalars X.left ℓ E).map φ).hom =
      (Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ E)
        X.left)).leftDerivedFunctor.map φ.hom :=
  rfl

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] [IsSeparated X.hom] in
/-- The tensor comparison of the extension of scalars `T : Dᵇc(X)⟦𝒪̲_E⟧ ⥤ Dᵇc(X)⟦E̲⟧` is the tensor
comparison `derivedExtendScalarsTensorIso` of the ambient derived extension of scalars. -/
lemma boundedConstructibleExtendScalars_δ_hom
    (A B : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (δ (boundedConstructibleExtendScalars X.left ℓ E) A B).hom =
      ((derivedExtendScalarsTensorIso (padicIntegersRingObjToContinuousMapRingObj ℓ E)
        X.left).hom.app A.obj).app B.obj := by
  have h : (derivedExtendScalarsTensorIso (padicIntegersRingObjToContinuousMapRingObj ℓ E)
      X.left).hom =
        letI := Mod.extendScalarsMonoidal (padicIntegersToPadicSubfield X.left ℓ E)
        (Mod.extendScalars (padicIntegersToPadicSubfield X.left ℓ E)).leftDerivedTensorComparison :=
      by
    unfold derivedExtendScalarsTensorIso
    rw [asIso_hom]
  have e₁ : (δ (boundedConstructibleExtendScalars X.left ℓ E) A B).hom =
      letI := leftDerivedExtendScalarsPadicIntegersMonoidal ℓ E X.left
      δ L(Mod.extendScalars (padicIntegersToPadicSubfield X.left ℓ E)) A.obj B.obj :=
    rfl
  have e₂ : (letI := leftDerivedExtendScalarsPadicIntegersMonoidal ℓ E X.left
      δ L(Mod.extendScalars (padicIntegersToPadicSubfield X.left ℓ E)) A.obj B.obj) =
      letI := Mod.extendScalarsMonoidal (padicIntegersToPadicSubfield X.left ℓ E)
      ((Mod.extendScalars (padicIntegersToPadicSubfield X.left ℓ E)).leftDerivedTensorComparison.app
        A.obj).app B.obj := by
    unfold leftDerivedExtendScalarsPadicIntegersMonoidal
    let := Mod.extendScalarsMonoidal (padicIntegersToPadicSubfield X.left ℓ E)
    exact_mod_proofs Functor.leftDerivedFunctorMonoidal_δ
      (Mod.extendScalars (padicIntegersToPadicSubfield X.left ℓ E)) A.obj B.obj
  rw [h, e₁, e₂]

/-- **(Pull) for `𝒪_E ⟶ E` is monoidal** on bounded constructible complexes: the comparison
`T(f^* K) ≅ f^*(T K)` commutes with the tensor comparisons of `f^*` and of the extension of
scalars `T`. -/
lemma boundedConstructibleUpperStarExtendScalarsIso_hom_app_tensor_δ (f : X ⟶ Y)
    (K M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app (K ⊗ M) ≫
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f).map
          (δ (boundedConstructibleExtendScalars Y.left ℓ E) K M) ≫
        δ (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f) _ _ =
      (boundedConstructibleExtendScalars X.left ℓ E).map
          (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f) K M) ≫
        δ (boundedConstructibleExtendScalars X.left ℓ E) _ _ ≫
        ((boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app K ⊗ₘ
          (boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app M) := by
  refine ObjectProperty.hom_ext (P := boundedConstructible _) ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.tensorHom_hom',
    boundedConstructibleUpperStarExtendScalarsIso_hom_app_hom,
    boundedConstructibleExtendScalars_map_hom]
  have d₁ : ∀ A B : Dᵇc(Y.left)⟦Profinite.continuousMapRingObj E.val⟧,
      (δ (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f) A B).hom =
        δ L((f.left)^*⟦Profinite.continuousMapRingObj E.val⟧) A.obj B.obj :=
      fun A B ↦ ObjectProperty.monoidalLift_δ_hom _ _ A B
  have d₂ : ∀ A B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧,
      (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f) A B).hom =
        δ L((f.left)^*⟦Profinite.padicIntegersRingObj ℓ E.val⟧) A.obj B.obj :=
      fun A B ↦ ObjectProperty.monoidalLift_δ_hom _ _ A B
  simp only [d₁, d₂, boundedConstructibleExtendScalars_δ_hom, boundedConstructibleUpperStar_map_hom,
    δ_leftDerivedUpperStar]
  exact_mod_proofs derivedPullIso_hom_app_tensor_comp
    (padicIntegersRingObjToContinuousMapRingObj ℓ E) f.left K.obj M.obj


/-- **(Pull) for `𝒪_E ⟶ E` is compatible with the composition of pullbacks** on bounded
constructible complexes. -/
lemma boundedConstructibleUpperStarExtendScalarsIso_hom_app_comp {Z : Over (Spec (.of k))}
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] (p : X ⟶ Y) (q : Y ⟶ Z)
    (K : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E (p ≫ q)).hom.app K ≫
        (boundedConstructibleUpperStarComp (Profinite.continuousMapRingObj E.val) ℓ p q).hom.app
          ((boundedConstructibleExtendScalars Z.left ℓ E).obj K) =
      (boundedConstructibleExtendScalars X.left ℓ E).map
          ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E.val) ℓ p
            q).hom.app K) ≫
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E p).hom.app _ ≫
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ p).map
          ((boundedConstructibleUpperStarExtendScalarsIso ℓ E q).hom.app K) := by
  refine ObjectProperty.hom_ext (P := boundedConstructible _) ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    boundedConstructibleUpperStarExtendScalarsIso_hom_app_hom,
    boundedConstructibleExtendScalars_map_hom_eq_coefficientMap,
    boundedConstructibleUpperStar_map_hom, boundedConstructibleUpperStarComp_hom_app_hom]
  have h := derivedPullIso_hom_app_comp _ p.left q.left
    (padicIntegersRingObjToContinuousMapRingObj ℓ E) K.obj
  exact_mod_proofs h

section Cube

variable {X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- **(Pull) for `𝒪_E ⟶ E` is compatible with the pullback comparisons** of a commutative square
on bounded constructible complexes. -/
lemma boundedConstructiblePullbackSquareComparison_extendScalars (sq : CommSq g' f' f g)
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars X'.left ℓ E).map
        ((boundedConstructiblePullbackSquareComparison
          (Profinite.padicIntegersRingObj ℓ E.val) ℓ sq).hom.app K) ≫
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E g').hom.app _ ≫
      (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g').map
        ((boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app K) =
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E f').hom.app _ ≫
      (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f').map
        ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app K) ≫
      (boundedConstructiblePullbackSquareComparison
        (Profinite.continuousMapRingObj E.val) ℓ sq).hom.app
        ((boundedConstructibleExtendScalars Y.left ℓ E).obj K) := by
  have H₁ := boundedConstructibleUpperStarExtendScalarsIso_hom_app_comp ℓ E f' g K
  have H₂ := boundedConstructibleUpperStarExtendScalarsIso_hom_app_comp ℓ E g' f K
  have H₃ : ∀ {u v : X' ⟶ Y} (e : u = v),
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E u).hom.app K ≫
          eqToHom (congrArg (fun t ↦ (boundedConstructibleUpperStar
            (Profinite.continuousMapRingObj E.val) ℓ t).obj
              ((boundedConstructibleExtendScalars Y.left ℓ E).obj K)) e) =
        (boundedConstructibleExtendScalars X'.left ℓ E).map (eqToHom (congrArg (fun t ↦
          (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ t).obj K) e)) ≫
          (boundedConstructibleUpperStarExtendScalarsIso ℓ E v).hom.app K := by
    intro u v e
    subst e
    simp
  have H₄ := H₃ sq.w.symm
  beta_reduce at H₄
  have H₁' : (boundedConstructibleExtendScalars X'.left ℓ E).map
        ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E.val) ℓ f' g).inv.app
          K) ≫
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E (f' ≫ g)).hom.app K =
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E f').hom.app _ ≫
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f').map
          ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app K) ≫
        (boundedConstructibleUpperStarComp (Profinite.continuousMapRingObj E.val) ℓ f' g).inv.app
          _ := by
    rw [← cancel_epi ((boundedConstructibleExtendScalars X'.left ℓ E).map
      ((boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E.val) ℓ f' g).hom.app
        K)), ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp,
      ← reassoc_of% H₁, Iso.hom_inv_id_app, Category.comp_id]
  rw [boundedConstructiblePullbackSquareComparison_hom_app,
    boundedConstructiblePullbackSquareComparison_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [← H₂, ← reassoc_of% H₄, reassoc_of% H₁']

end Cube

namespace ContinuousMapRingObj

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable [NeZero (ℓ : k)] {X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]

/-- The canonical pullback identification `g^* E_X(d)[m] ≅ E_{X'}(d)[m]` of the shifted Tate twists
with coefficients in `E`: the extension of scalars of the integral one
(`upperStarIntegralTateTwistShiftIso`), read through the comparison `T(g^* -) ≅ g^*(T -)`. -/
noncomputable def upperStarTateTwistIso (g : X' ⟶ X) (d : ℕ) (m : ℤ) :
    (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).obj
        (boundedConstructibleTateTwist ℓ E X d m) ≅ boundedConstructibleTateTwist ℓ E X' d m :=
  ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).app _).symm ≪≫
    (boundedConstructibleExtendScalars X'.left ℓ E).mapIso
      (upperStarIntegralTateTwistShiftIso ℓ E.val g d m)

variable {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

lemma twistedUpperStarExtendScalarsIso_hom_app (d : ℕ)
    (P : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (twistedUpperStarExtendScalarsIso ℓ E f d).hom.app P =
      δ (boundedConstructibleExtendScalars X.left ℓ E)
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).obj P)
          (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X d (2 * d)) ≫
        ((boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app P ▷ _) := by
  unfold twistedUpperStarExtendScalarsIso PadicIntegersRingObj.twistedUpperStar twistedUpperStar
    boundedConstructibleTateTwist
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom,
    Functor.Monoidal.commTensorRight_inv_app, Category.id_comp, Category.comp_id]
  rfl


variable {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The identifications of the sources in the base change of `γ_f` with coefficients `𝒪_E` and
with coefficients `E` correspond under the extension of scalars `T`. -/
lemma map_upperStarTwistedComparison (sq : CommSq g' f' f g) (d : ℕ)
    (P : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars X'.left ℓ E).map
        (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g')
            ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).obj P)
            (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X d (2 * d)) ≫
          ((boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E.val) ℓ
            sq).inv.app P ▷ _) ≫
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f').obj
              ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj P) ◁
            (upperStarIntegralTateTwistShiftIso ℓ E.val g' d (2 * d)).hom)) ≫
        (twistedUpperStarExtendScalarsIso ℓ E f' d).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj P) ≫
        (twistedUpperStar ℓ E f' d).map
          ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app P) =
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E g').hom.app _ ≫
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g').map
          ((twistedUpperStarExtendScalarsIso ℓ E f d).hom.app P) ≫
        δ (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g')
            ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f).obj
              ((boundedConstructibleExtendScalars Y.left ℓ E).obj P))
            (boundedConstructibleTateTwist ℓ E X d (2 * d)) ≫
        ((boundedConstructiblePullbackSquareComparison (Profinite.continuousMapRingObj E.val) ℓ
            sq).inv.app ((boundedConstructibleExtendScalars Y.left ℓ E).obj P) ▷ _) ≫
        ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f').obj
            ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).obj
              ((boundedConstructibleExtendScalars Y.left ℓ E).obj P)) ◁
          (upperStarTateTwistIso ℓ E g' d (2 * d)).hom) := by
  rw [twistedUpperStarExtendScalarsIso_hom_app, twistedUpperStarExtendScalarsIso_hom_app]
  have hM := boundedConstructibleUpperStarExtendScalarsIso_hom_app_tensor_δ ℓ E g'
    ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ f).obj P)
    (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X d (2 * d))
  have hC : (boundedConstructibleExtendScalars X'.left ℓ E).map
        ((boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E.val) ℓ
          sq).inv.app P) ≫
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E f').hom.app _ ≫
      (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f').map
        ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app P) =
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E g').hom.app _ ≫
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g').map
          ((boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app P) ≫
        (boundedConstructiblePullbackSquareComparison (Profinite.continuousMapRingObj E.val) ℓ
          sq).inv.app ((boundedConstructibleExtendScalars Y.left ℓ E).obj P) := by
    rw [← cancel_epi ((boundedConstructibleExtendScalars X'.left ℓ E).map
        ((boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E.val) ℓ
          sq).hom.app P)),
      ← cancel_mono ((boundedConstructiblePullbackSquareComparison
        (Profinite.continuousMapRingObj E.val) ℓ sq).hom.app
          ((boundedConstructibleExtendScalars Y.left ℓ E).obj P))]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact (boundedConstructiblePullbackSquareComparison_extendScalars ℓ E sq P).symm
  have hτ : (upperStarTateTwistIso ℓ E g' d (2 * d)).hom =
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E g').inv.app _ ≫
        (boundedConstructibleExtendScalars X'.left ℓ E).map
          (upperStarIntegralTateTwistShiftIso ℓ E.val g' d (2 * d)).hom := by
    unfold upperStarTateTwistIso
    rfl
  have hw : ∀ {A B : Dᵇc(Y'.left)⟦Profinite.continuousMapRingObj E.val⟧} (x : A ⟶ B),
      (twistedUpperStar ℓ E f' d).map x =
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f').map x ▷ _ :=
    fun _ ↦ rfl
  rw [hτ]
  dsimp only [PadicIntegersRingObj.twistedUpperStar, twistedUpperStar,
    boundedConstructibleTateTwist,
    PadicIntegersRingObj.boundedConstructibleTateTwist, Functor.comp_obj, Functor.flip_obj_obj,
    curriedTensor_obj_obj] at hM hC hw ⊢
  simp only [Functor.map_comp, Category.assoc, hw]
  rw [← δ_natural_right_assoc (boundedConstructibleExtendScalars X'.left ℓ E),
    ← δ_natural_left_assoc (boundedConstructibleExtendScalars X'.left ℓ E),
    ← δ_natural_left_assoc
      (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g'),
    reassoc_of% hM]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact whiskerRight_whiskerLeft_eq_tensorHom_comp _ _ _ _ _ _ _
    ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g').app _) hC

omit [NeZero (ℓ : k)] in
/-- The extension of scalars `T : 𝒪_E ⟶ E` carries the exceptional base change map with
coefficients `𝒪_E` to the one with coefficients `E`, through the comparisons for `f^!`, `f'^!`
and the pullbacks. -/
lemma map_upperShriekBaseChange_app_comp (sq : IsPullback g' f' f g)
    (P : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars X'.left ℓ E).map
        ((PadicIntegersRingObj.upperShriekBaseChange ℓ E.val sq).app P) ≫
      (boundedConstructibleUpperShriekExtendScalarsIso ℓ E f').hom.app _ ≫
      (boundedConstructibleUpperShriek ℓ E f').map
        ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app P) =
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E g').hom.app _ ≫
      (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g').map
        ((boundedConstructibleUpperShriekExtendScalarsIso ℓ E f).hom.app P) ≫
      (upperShriekBaseChange ℓ E sq).app
        ((boundedConstructibleExtendScalars Y.left ℓ E).obj P) := by
  have e : (PadicIntegersRingObj.lowerShriekBaseChangeIso ℓ E.val sq).hom =
      boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E.val sq := rfl
  have e' : (lowerShriekBaseChangeIso ℓ E sq).hom =
      boundedConstructibleLowerShriekBaseChange_padicSubfield ℓ E sq := rfl
  have h := Adjunction.map_mateEquiv_app_comp_of_hom_eq
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f')
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g')
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g)
    (PadicIntegersRingObj.lowerShriekBaseChangeIso ℓ E.val sq)
    (boundedConstructibleUpperShriekAdjunction ℓ E f)
    (boundedConstructibleUpperShriekAdjunction ℓ E f')
    (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g')
    (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g)
    (lowerShriekBaseChangeIso ℓ E sq)
    (boundedConstructibleExtendScalars Y.left ℓ E) (boundedConstructibleExtendScalars X.left ℓ E)
    (boundedConstructibleExtendScalars X'.left ℓ E)
    (boundedConstructibleExtendScalars Y'.left ℓ E)
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f)
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f')
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E g')
    (boundedConstructibleUpperStarExtendScalarsIso ℓ E g) e e'
    (by with_reducible exact boundedConstructibleLowerShriekBaseChange_extendScalars ℓ E sq) P
  unfold PadicIntegersRingObj.upperShriekBaseChange upperShriekBaseChange
    boundedConstructibleUpperShriekExtendScalarsIso
  simp only [asIso_hom]
  rw [← boundedConstructibleUpperShriekExtendScalars_eq_mateEquiv,
    ← boundedConstructibleUpperShriekExtendScalars_eq_mateEquiv] at h
  exact_mod_proofs h


/-- Base change of `γ_{f,E}` at an extension of scalars `T P`. -/
lemma smoothPurityIso_baseChange_extendScalars_obj (sq : IsPullback g' f' f g) (d : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension d f'.left]
    (P : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g').map
        ((smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleExtendScalars Y.left ℓ E).obj P)) ≫
      (upperShriekBaseChange ℓ E sq).app ((boundedConstructibleExtendScalars Y.left ℓ E).obj P) =
    δ (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g')
        ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f).obj
          ((boundedConstructibleExtendScalars Y.left ℓ E).obj P))
        (boundedConstructibleTateTwist ℓ E X d (2 * d)) ≫
      ((boundedConstructiblePullbackSquareComparison (Profinite.continuousMapRingObj E.val) ℓ
        sq.toCommSq).inv.app ((boundedConstructibleExtendScalars Y.left ℓ E).obj P) ▷ _) ≫
      ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f').obj
          ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).obj
            ((boundedConstructibleExtendScalars Y.left ℓ E).obj P)) ◁
        (upperStarTateTwistIso ℓ E g' d (2 * d)).hom) ≫
      (smoothPurityIso ℓ E f' d).hom.app
        ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).obj
          ((boundedConstructibleExtendScalars Y.left ℓ E).obj P)) := by
  have hΓ := map_smoothPurityIso_hom_app ℓ E f d P
  have hΓ' := map_smoothPurityIso_hom_app ℓ E f' d
    ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj P)
  have hO := PadicIntegersRingObj.smoothPurityIso_baseChange_upperStarIntegralTateTwistShiftIso
    ℓ E sq d P
  have hB := map_upperShriekBaseChange_app_comp ℓ E sq P
  have hK := map_upperStarTwistedComparison ℓ E sq.toCommSq d P
  have hγ' := (smoothPurityIso ℓ E f' d).hom.naturality
    ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app P)
  have hυ := (boundedConstructibleUpperStarExtendScalarsIso ℓ E g').hom.naturality
    ((PadicIntegersRingObj.smoothPurityIso ℓ E f d).hom.app P)
  simp only [Functor.comp_map] at hγ' hυ
  refine (cancel_epi ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g').app _ ≪≫
    (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g').mapIso
      ((twistedUpperStarExtendScalarsIso ℓ E f d).app P)).hom).1 ?_
  dsimp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  dsimp only [PadicIntegersRingObj.twistedUpperStar, twistedUpperStar,
    boundedConstructibleTateTwist,
    PadicIntegersRingObj.boundedConstructibleTateTwist, Functor.comp_obj, Functor.flip_obj_obj,
    curriedTensor_obj_obj] at hΓ hΓ' hO hB hK hγ' hυ ⊢
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← hΓ]
  simp only [Functor.map_comp, Category.assoc] at hK ⊢
  rw [← reassoc_of% hυ, ← hB, ← Functor.map_comp_assoc, hO]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hΓ', ← hγ']
  simp only [Functor.comp_map]
  rw [reassoc_of% hK]


/-- **Compatibility of smooth purity with base change**, with coefficients in `E`: for a
cartesian square with `f`, `f'` smooth of pure relative dimension `d`, the exceptional base
change map `β` satisfies `β ∘ g'^* γ_f(K) = γ_{f'}(g^* K)`, the sources being identified by the
tensor structure of `g'^*`, the comparison `g'^* f^* ≅ f'^* g^*` and the canonical pullback
identification `g'^* E_X(d)[2d] ≅ E_{X'}(d)[2d]` (`upperStarTateTwistIso`). -/
theorem smoothPurityIso_baseChange (sq : IsPullback g' f' f g) (d : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension d f'.left]
    (K : Dᵇc(Y.left)⟦Profinite.continuousMapRingObj E.val⟧) :
    (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g').map
        ((smoothPurityIso ℓ E f d).hom.app K) ≫ (upperShriekBaseChange ℓ E sq).app K =
    δ (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g')
        ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f).obj K)
        (boundedConstructibleTateTwist ℓ E X d (2 * d)) ≫
      ((boundedConstructiblePullbackSquareComparison (Profinite.continuousMapRingObj E.val) ℓ
        sq.toCommSq).inv.app K ▷ _) ≫
      ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f').obj
          ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).obj K) ◁
        (upperStarTateTwistIso ℓ E g' d (2 * d)).hom) ≫
      (smoothPurityIso ℓ E f' d).hom.app
        ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).obj K) := by
  have := noetherianSpace_left_of_over Y
  let R : twistedUpperStar ℓ E f d ⋙
      boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g' ⟶
      boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g ⋙
        boundedConstructibleUpperShriek ℓ E f' :=
    { app K := δ (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g')
          ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f).obj K)
          (boundedConstructibleTateTwist ℓ E X d (2 * d)) ≫
        ((boundedConstructiblePullbackSquareComparison (Profinite.continuousMapRingObj E.val) ℓ
          sq.toCommSq).inv.app K ▷ _) ≫
        ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ f').obj
            ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).obj K) ◁
          (upperStarTateTwistIso ℓ E g' d (2 * d)).hom) ≫
        (smoothPurityIso ℓ E f' d).hom.app
          ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).obj K)
      naturality K K' φ := by
        dsimp only [twistedUpperStar, Functor.comp_map, Functor.comp_obj, Functor.flip_obj_map,
          curriedTensor_map_app]
        have hn := (smoothPurityIso ℓ E f' d).hom.naturality
          ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).map φ)
        have hc := (boundedConstructiblePullbackSquareComparison
          (Profinite.continuousMapRingObj E.val) ℓ sq.toCommSq).inv.naturality φ
        simp only [Functor.comp_map] at hc
        dsimp only [twistedUpperStar, Functor.comp_map, Functor.flip_obj_map,
          curriedTensor_map_app] at hn
        rw [← δ_natural_left_assoc, ← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc,
          ← whisker_exchange_assoc, hn]
        simp only [Category.assoc]
        rfl }
  have h : Functor.whiskerRight (smoothPurityIso ℓ E f d).hom
      (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g') ≫
      upperShriekBaseChange ℓ E sq = R :=
    Localization.natTrans_ext (boundedConstructibleExtendScalars Y.left ℓ E)
      (Rationalization.W (Submonoid.powers (ℓ : ℤ))
        (Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧))
      (fun P ↦ smoothPurityIso_baseChange_extendScalars_obj ℓ E sq d P)
  exact congrArg (fun τ ↦ τ.app K) h

end ContinuousMapRingObj

end AlgebraicGeometry.ProEtale.CondensedRing
