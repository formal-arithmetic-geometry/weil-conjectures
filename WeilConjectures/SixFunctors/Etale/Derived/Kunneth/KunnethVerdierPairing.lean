/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalHom
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.Tactic.ExactByKernel

/-!
# The Künneth–Verdier isomorphism as a transpose

For `a : X ⟶ Spec k`, `b : Y ⟶ Spec k`, `M ∈ Dctf(X, Λ)` and `N ∈ Dctf(Y, Λ)`, the inverse of the
Künneth–Verdier isomorphism `κ : M ⊠ 𝔻N ≅ RHom(Lp₂^* N, Rp₁^! M)` followed by the pairing
`Lp₂^* N ⊗ (Lp₁^* M ⊗ Lp₂^* 𝔻N) ⟶ Lp₁^* M ⊗ Lp₂^* ω ≅ Rp₁^! M` is the evaluation of
`RHom(Lp₂^* N, Rp₁^! M)`. In other words, `κ` is the transpose of this pairing.

## Main statements

- `CategoryTheory.whiskerLeft_inv_comp_externalPairing_heq_counit`: the abstract statement, in a
  braided monoidal closed category.
- `AlgebraicGeometry.Etale.kunnethVerdierIso_inv_pairing`: the inverse of `κ` followed by the
  pairing is the evaluation.
- `AlgebraicGeometry.Etale.kunnethVerdier_pairing_ext`: morphisms to `M ⊠ 𝔻N` are determined by
  their composites with the pairing.

## Implementation notes

As in `WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit`, the identifications
of the factors of `κ` with the constructions of the monoidal closed structure are heterogeneous
equalities, and the abstract statements take all the derived-category constructions as
variables, so that the kernel does not have to compare the types again.

The pairing is written out rather than given as a definition: the auxiliary proofs which the
elaborator abstracts from the body of a definition (instances such as `HasPullback a b`) make
the kernel check of its unfolding against the composite time out.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace CategoryTheory

/-- Let `P : C₁ ⥤ C` and `Q : C₂ ⥤ C` be (lax) monoidal functors to a braided monoidal closed
category. If `κ : P K ⊗ Q D ≅ RHom(Q L, B)` (with `D = RHom(L, ω)`) is the composite of
`P K ≅ P RHom(𝟙, K)`, the external Hom map, `RHom(Q L ≅ P 𝟙 ⊗ Q L, 1)` and `RHom(1, a)`, then
`κ⁻¹` followed by the pairing of `CategoryTheory.curry_eq_externalHomMap_comp` is the
evaluation.

The internal hom `H`, the tensor product `T`, the dual `D`, the evaluation `ev` and the
tensor–hom adjunction `adj` are variables, so that the lemma can be instantiated in the spelling
of the derived categories of étale sheaves without definitional unfolding. -/
lemma whiskerLeft_inv_comp_externalPairing_heq_counit {C₁ C₂ C : Type*} [Category C₁]
    [MonoidalCategory C₁] [MonoidalClosed C₁] [Category C₂] [MonoidalCategory C₂]
    [MonoidalClosed C₂] [Category C] [MonoidalCategory C]
    [hβ : BraidedCategory C] [MonoidalClosed C] (P : C₁ ⥤ C) (Q : C₂ ⥤ C) [P.Monoidal]
    [Q.LaxMonoidal] (H : Cᵒᵖ ⥤ C ⥤ C) (T : C ⥤ C ⥤ C) (hH : H = MonoidalClosed.internalHom)
    (hT : T = curriedTensor C) (K : C₁) (L ω D : C₂) (hD : D = (ihom L).obj ω)
    (ev : L ⊗ D ⟶ ω) (hev : HEq ev ((ihom.ev L).app ω)) {B : C}
    (a : P.obj K ⊗ Q.obj ω ⟶ B)
    (κ : P.obj K ⊗ Q.obj D ≅ (H.obj (Opposite.op (Q.obj L))).obj B)
    (adj : T.obj (Q.obj L) ⊣ H.obj (Opposite.op (Q.obj L)))
    (hadj : HEq adj (ihom.adjunction (Q.obj L)))
    (x₁ : P.obj K ⊗ Q.obj D ⟶ P.obj ((ihom (𝟙_ C₁)).obj K) ⊗ Q.obj D)
    (x₂ : P.obj ((ihom (𝟙_ C₁)).obj K) ⊗ Q.obj D ⟶
      (H.obj (Opposite.op (P.obj (𝟙_ C₁) ⊗ Q.obj L))).obj (P.obj K ⊗ Q.obj ω))
    (x₃ : (H.obj (Opposite.op (P.obj (𝟙_ C₁) ⊗ Q.obj L))).obj (P.obj K ⊗ Q.obj ω) ⟶
      (H.obj (Opposite.op (Q.obj L))).obj (P.obj K ⊗ Q.obj ω))
    (x₄ : (H.obj (Opposite.op (Q.obj L))).obj (P.obj K ⊗ Q.obj ω) ⟶
      (H.obj (Opposite.op (Q.obj L))).obj B)
    (hκ : κ.hom = x₁ ≫ x₂ ≫ x₃ ≫ x₄)
    (h₁ : HEq x₁ (P.map (MonoidalClosed.unitNatIso.hom.app K) ▷ Q.obj D))
    (h₂ : HEq x₂ (MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) K L ω))
    (h₃ : HEq x₃ ((H.map (CategoryTheory.unitExternalMap P Q L).op).app (P.obj K ⊗ Q.obj ω)))
    (h₄ : HEq x₄ ((ihom (Q.obj L)).map a)) :
    HEq (Q.obj L ◁ κ.inv ≫ (α_ _ _ _).inv ≫ (β_ (Q.obj L) (P.obj K)).hom ▷ Q.obj D ≫
      (α_ _ _ _).hom ≫ P.obj K ◁ μ Q L D ≫ P.obj K ◁ Q.map ev ≫ a) (adj.counit.app B) := by
  subst hH hT hD
  obtain rfl : ev = (ihom.ev L).app ω := eq_of_heq hev
  obtain rfl : adj = ihom.adjunction (Q.obj L) := eq_of_heq hadj
  obtain rfl : x₁ = P.map (MonoidalClosed.unitNatIso.hom.app K) ▷ _ := eq_of_heq h₁
  obtain rfl : x₂ = MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) K L ω := eq_of_heq h₂
  obtain rfl : x₃ = (MonoidalClosed.pre (CategoryTheory.unitExternalMap P Q L)).app _ :=
    (eq_of_heq h₃).trans rfl
  obtain rfl : x₄ = (ihom (Q.obj L)).map a := eq_of_heq h₄
  have h₂' : MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) K L ω =
      CategoryTheory.externalHomMap P Q (𝟙_ C₁) K L ω := by
    rw [CategoryTheory.externalHomMap, CategoryTheory.externalHomPairing,
      MonoidalClosed.externalIhomMap, tensorHom_comp_tensorHom]
  have hc := CategoryTheory.curry_eq_externalHomMap_comp P Q K L ω a
  rw [← h₂'] at hc
  simp only [Category.assoc] at hc
  have hc' := ((MonoidalClosed.curry_eq_iff _ _).1 (hc.trans hκ.symm)).trans
    (MonoidalClosed.uncurry_eq _)
  refine heq_of_eq ((congrArg (fun t ↦ Q.obj L ◁ κ.inv ≫ t) hc').trans ?_)
  exact (MonoidalCategory.whiskerLeft_inv_hom_assoc _ _ _).trans rfl

/-- In a monoidal closed category, let `κ : E ≅ RHom(A, B)` and let `p : A ⊗ E ⟶ B` be such that
`A ◁ κ⁻¹ ≫ p` is the evaluation. Then morphisms `f : Z ⟶ E` are determined by `A ◁ f ≫ p`. The
internal hom `H` and the evaluation `c` are variables, so that the lemma can be instantiated
without definitional unfolding. -/
lemma MonoidalClosed.eq_of_whiskerLeft_comp_eq {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] (H : Cᵒᵖ ⥤ C ⥤ C) (hH : H = MonoidalClosed.internalHom) (A B : C)
    {E : C} (κ : E ≅ (H.obj (Opposite.op A)).obj B) {p : A ⊗ E ⟶ B}
    {c : A ⊗ (H.obj (Opposite.op A)).obj B ⟶ B} (hp : A ◁ κ.inv ≫ p = c)
    (hc : HEq c ((ihom.ev A).app B)) {Z : C} {f g : Z ⟶ E} (h : A ◁ f ≫ p = A ◁ g ≫ p) :
    f = g := by
  subst hH
  obtain rfl : c = (ihom.ev A).app B := eq_of_heq hc
  have key (u v : Z ⟶ (MonoidalClosed.internalHom.obj (Opposite.op A)).obj B)
      (huv : A ◁ u ≫ (ihom.ev A).app B = A ◁ v ≫ (ihom.ev A).app B) : u = v :=
    MonoidalClosed.uncurry_injective
      ((MonoidalClosed.uncurry_eq u).trans (huv.trans (MonoidalClosed.uncurry_eq v).symm))
  rw [← cancel_mono κ.hom]
  refine key _ _ ?_
  rw [← hp, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc]
  exact h

/-- The counit of an adjunction equal to `ihom.adjunction A` is the evaluation. The tensor
product `T`, the internal hom `H` and the adjunction `adj` are variables, so that the lemma can
be instantiated without definitional unfolding. -/
lemma MonoidalClosed.counit_app_heq_ev {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] (T : C ⥤ C ⥤ C) (H : Cᵒᵖ ⥤ C ⥤ C) (hT : T = curriedTensor C)
    (hH : H = MonoidalClosed.internalHom) (A B : C) (adj : T.obj A ⊣ H.obj (Opposite.op A))
    (hadj : HEq adj (ihom.adjunction A)) : HEq (adj.counit.app B) ((ihom.ev A).app B) := by
  subst hT hH
  obtain rfl := eq_of_heq hadj
  rfl

end CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {k : Type u} [Field k] {X Y : Scheme.{u}}

set_option hygiene false in
/-- The Verdier dual `𝔻N` of `N`. -/
local notation "𝔇" => (verdierDual Λ b).obj (op N)

set_option hygiene false in
/-- The object `Lp₂^* N` of `D(X ×_k Y)`. -/
local notation "𝔄" => (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj N

set_option hygiene false in
/-- The object `Rp₁^! M` of `D(X ×_k Y)`. -/
local notation "𝔅" => (R(pullback.fst a b)^![Λ]).obj M

set_option hygiene false in
/-- The object `RHom(Lp₂^* N, Rp₁^! M)` of `D(X ×_k Y)`. -/
local notation "𝔥" => (RHom(pullback a b)[ModuleCat.{u + 1} Λ].obj (op 𝔄)).obj 𝔅

set_option hygiene false in
/-- The object `Lp₁^* M ⊗ Lp₂^* 𝔻N` of `D(X ×_k Y)`. -/
local notation "𝔓" => (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
    (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ b).obj (op N))

section KunnethVerdier

variable (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
  {M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  {N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- `externalProductMapIso_derivedHomUnitIso_hom` for `M` and `𝔻N`. -/
private lemma externalProductMapIso_derivedHomUnitIso_heq [HasCompactification b] :
    HEq (externalProductMapIso (ModuleCat.{u + 1} Λ) a b
      ((derivedHomUnitIso Λ X).app M).symm (Iso.refl 𝔇)).hom
    ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).map (MonoidalClosed.unitNatIso.hom.app M) ▷
      (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇) := by
  exact_by_kernel heq_of_eq (externalProductMapIso_derivedHomUnitIso_hom a b M 𝔇)

/-- `derivedHom_map_externalProductUnitLeftIso_hom` for `N` and `Lp₁^* M ⊗ Lp₂^* ω`. -/
private lemma derivedHom_map_externalProductUnitLeftIso_heq [HasCompactification b] :
    HEq ((((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).mapIso
        (externalProductUnitLeftIso Λ a b N).symm.op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).hom)
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).map
        (CategoryTheory.unitExternalMap (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ]))
          (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) N).op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))) := by
  exact_by_kernel heq_of_eq (derivedHom_map_externalProductUnitLeftIso_hom a b N
    ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
      (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b)))

variable [HasInvertibleExponent Λ (Spec (.of k))] [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] [HasCompactification b] [QuasiCompact b]
  [HasCompactification (pullback.fst a b)]

omit [IsSeparated a] in
/-- `RHom(1, α⁻¹)` is `ihom` applied to `α⁻¹`. -/
private lemma derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq :
    HEq (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj (op 𝔄)).mapIso
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom
    ((ihom 𝔄).map (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv) := by
  exact_by_kernel HEq.refl (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj
    (op 𝔄)).mapIso (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom

omit [HasCompactification (pullback.fst a b)] in
/-- The external Hom isomorphism for `(Λ_X, M)` and `(N, ω)` is the external internal-hom map. -/
private lemma externalHomIso_unit_dualizingComplex_heq
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    HEq (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
      (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b (constructibleFiniteTor_unit Λ))).hom
      (MonoidalClosed.externalIhomMap (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ]))
        (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) (𝟙_ _) M N (dualizingComplex Λ b)) := by
  exact_by_kernel HEq.refl (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X))
    hN hM (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b
      (constructibleFiniteTor_unit Λ))).hom

/-- The Künneth–Verdier isomorphism as the composite of its four factors. -/
private lemma kunnethVerdierIso_hom_eq
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    (kunnethVerdierIso Λ a b hM hN).hom =
      (externalProductMapIso (ModuleCat.{u + 1} Λ) a b
        ((derivedHomUnitIso Λ X).app M).symm (Iso.refl 𝔇)).hom ≫
      (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
        (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b
          (constructibleFiniteTor_unit Λ))).hom ≫
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).mapIso
        (externalProductUnitLeftIso Λ a b N).symm.op).app
          ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).hom ≫
      (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj (op 𝔄)).mapIso
        (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom := by
  exact_by_kernel Eq.refl (kunnethVerdierIso Λ a b hM hN).hom

/-- The inverse of the Künneth–Verdier isomorphism `κ : M ⊠ 𝔻N ≅ RHom(Lp₂^* N, Rp₁^! M)`
followed by the pairing `Lp₂^* N ⊗ (Lp₁^* M ⊗ Lp₂^* 𝔻N) ⟶ Lp₁^* M ⊗ Lp₂^* ω ≅ Rp₁^! M` (the
symmetry and associativity of `⊗`, the monoidal structure of `Lp₂^*`, the evaluation
`N ⊗ 𝔻N ⟶ ω` and the exceptional Künneth isomorphism) is the evaluation of
`RHom(Lp₂^* N, Rp₁^! M)`: `κ` is the transpose of this pairing. -/
lemma kunnethVerdierIso_inv_pairing
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N) :
    𝔄 ◁ ((kunnethVerdierIso Λ a b hM hN).inv : 𝔥 ⟶ 𝔓) ≫
      ((α_ 𝔄 ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇)).inv ≫
          (β_ 𝔄 ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)).hom ▷
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇 ≫
          (α_ ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M) 𝔄
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇)).hom ≫
          (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
            μ (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) N 𝔇 ≫
          (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ b N) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv) =
      ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄).counit.app 𝔅 : 𝔄 ⊗ 𝔥 ⟶ 𝔅) := by
  exact_by_kernel eq_of_heq <| whiskerLeft_inv_comp_externalPairing_heq_counit
    (hβ := _root_.DerivedCategory.braidedCategory' _)
    (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])) (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ]))
    (RHom(pullback a b)[ModuleCat.{u + 1} Λ])
    (derivedTensor (ModuleCat.{u + 1} Λ) (pullback a b)) rfl rfl
    M N (dualizingComplex Λ b) 𝔇 (verdierDual_obj_eq b N)
    (verdierDualEvaluation Λ b N)
    (verdierDualEvaluation_heq b N) (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv
    (kunnethVerdierIso Λ a b hM hN) (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) 𝔄)
    (derivedTensorHomAdjunction_heq 𝔄)
    (externalProductMapIso (ModuleCat.{u + 1} Λ) a b ((derivedHomUnitIso Λ X).app M).symm
      (Iso.refl 𝔇)).hom
    (externalHomIso Λ a b (constructibleFiniteTor_unit Λ (X := X)) hN hM
      (constructibleFiniteTor_dualizingComplex Λ (𝟙 _) b (constructibleFiniteTor_unit Λ))).hom
    (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).mapIso
      (externalProductUnitLeftIso Λ a b N).symm.op).app
        ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ⊗
          (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ b))).hom
    (((RHom(pullback a b)[ModuleCat.{u + 1} Λ]).obj (op 𝔄)).mapIso
      (rightDerivedUpperShriekPullbackFstIso Λ a b M).symm).hom
    (kunnethVerdierIso_hom_eq a b hM hN) (externalProductMapIso_derivedHomUnitIso_heq a b)
    (externalHomIso_unit_dualizingComplex_heq a b hM hN)
    (derivedHom_map_externalProductUnitLeftIso_heq a b)
    (derivedHom_obj_mapIso_rightDerivedUpperShriekPullbackFstIso_heq a b)


/-- Morphisms to `M ⊠ 𝔻N` are determined by their composites with the pairing
`Lp₂^* N ⊗ (Lp₁^* M ⊗ Lp₂^* 𝔻N) ⟶ Lp₁^* M ⊗ Lp₂^* ω ≅ Rp₁^! M` of
`AlgebraicGeometry.Etale.kunnethVerdierIso_inv_pairing`. -/
lemma kunnethVerdier_pairing_ext
    (hM : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X M)
    (hN : constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y N)
    {Z : _root_.DerivedCategory (Sheaf (pullback a b).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {f g : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a b M 𝔇}
    (h : 𝔄 ◁ (f : Z ⟶ 𝔓) ≫
      ((α_ 𝔄 ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇)).inv ≫
          (β_ 𝔄 ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)).hom ▷
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇 ≫
          (α_ ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M) 𝔄
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇)).hom ≫
          (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
            μ (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) N 𝔇 ≫
          (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ b N) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv) =
      𝔄 ◁ (g : Z ⟶ 𝔓) ≫
      ((α_ 𝔄 ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇)).inv ≫
          (β_ 𝔄 ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M)).hom ▷
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇 ≫
          (α_ ((L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M) 𝔄
            ((L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).obj 𝔇)).hom ≫
          (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
            μ (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])) N 𝔇 ≫
          (L((pullback.fst a b)^*[ModuleCat.{u + 1} Λ])).obj M ◁
            (L((pullback.snd a b)^*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ b N) ≫
          (rightDerivedUpperShriekPullbackFstIso Λ a b M).inv)) :
    f = g := by
  exact_by_kernel MonoidalClosed.eq_of_whiskerLeft_comp_eq (E := 𝔓)
    (RHom(pullback a b)[ModuleCat.{u + 1} Λ]) rfl 𝔄 𝔅 (kunnethVerdierIso Λ a b hM hN)
    (kunnethVerdierIso_inv_pairing a b hM hN)
    (MonoidalClosed.counit_app_heq_ev (derivedTensor (ModuleCat.{u + 1} Λ) (pullback a b))
      (RHom(pullback a b)[ModuleCat.{u + 1} Λ]) rfl rfl 𝔄 𝔅 _ (derivedTensorHomAdjunction_heq 𝔄))
    h
end KunnethVerdier

end AlgebraicGeometry.Etale
