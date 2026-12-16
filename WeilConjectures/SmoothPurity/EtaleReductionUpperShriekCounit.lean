/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SquareCompatibleMateCounit
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientation
public import WeilConjectures.SixFunctors.Etale.Derived.ClopenLowerShriek
public import WeilConjectures.SmoothPurity.EtaleReductionChosenComparison
import WeilConjectures.Tactic.TransportExact

/-!
# The reduction of the counit of a retraction

For a retraction `s ≫ g = 𝟙 B` of separated `k`-schemes of finite type, the composition
isomorphism `R(𝟙)_! ≅ Rs_! ⋙ Rg_!` and the identity isomorphism `R(𝟙)_! ≅ 𝟭` give, by conjugation,
an isomorphism `Rg^! ⋙ Rs^! ≅ 𝟭`. This file shows that the reduction modulo `ℓⁿ`, read on the
étale site, carries the one of bounded constructible `𝒪_E`-complexes at `𝒪_E` to the one of étale
complexes at `𝒪_E ⧸ ℓⁿ`, through the comparisons `ζ` of `Rs^!` and `Rg^!`
(`ProEtale.CondensedRing.etaleReduction_map_upperShriekCounit_comp_etaleReductionUnitIso_hom`).

## Main definitions

- `ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleLowerShriekId`,
  `ProEtale.CondensedRing.PadicIntegersRingObj.boundedConstructibleUpperShriekId`: the identity
  isomorphisms `R(𝟙)_! ≅ 𝟭` and `R(𝟙)^! ≅ 𝟭` of bounded constructible `𝒪_E`-complexes.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {V B : Scheme.{u}} (g : V ⟶ B)
  [HasCompactification g] (s : B ⟶ V) [HasCompactification s] (hs : s ≫ g = 𝟙 B)

/-- The isomorphism `Rs^! ω_g ≅ Λ_B` of a retraction `s ≫ g = 𝟙 B` is the conjugate of the
composition isomorphism followed by the identity isomorphism `R(𝟙)^! ≅ 𝟭`, at `Λ_B`. -/
lemma rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_eq :
    rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g s hs =
      (conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ s).comp
          (rightDerivedUpperShriekAdjunction Λ g)) (rightDerivedUpperShriekAdjunction Λ (𝟙 B))
          (rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 B) hs)).app (constantComplex Λ B) ≪≫
        ((rightDerivedUpperShriekAdjunction Λ (𝟙 B)).rightAdjointUniq
          (Adjunction.id.ofNatIsoLeft
            (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).symm)).app _ :=
  rfl

/-- `rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_eq` on the underlying morphisms. -/
lemma rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom :
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g s hs).hom =
      (conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ s).comp
          (rightDerivedUpperShriekAdjunction Λ g)) (rightDerivedUpperShriekAdjunction Λ (𝟙 B))
          (rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 B) hs) ≪≫
        (rightDerivedUpperShriekAdjunction Λ (𝟙 B)).rightAdjointUniq
          (Adjunction.id.ofNatIsoLeft
            (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).symm)).hom.app
        (constantComplex Λ B) := by
  rw [rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_eq]
  simp only [Iso.trans_hom, Iso.app_hom, NatTrans.comp_app]

/-- `rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom` at the monoidal unit `𝟙_` in place of
`Λ_B`. -/
lemma rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_unit :
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g s hs).hom =
      (conjugateIsoEquiv ((rightDerivedUpperShriekAdjunction Λ s).comp
          (rightDerivedUpperShriekAdjunction Λ g)) (rightDerivedUpperShriekAdjunction Λ (𝟙 B))
          (rightDerivedLowerShriekCompIsoOfEq Λ s g (𝟙 B) hs) ≪≫
        (rightDerivedUpperShriekAdjunction Λ (𝟙 B)).rightAdjointUniq
          (Adjunction.id.ofNatIsoLeft
            (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) B).symm)).hom.app (𝟙_ _) := by
  convert rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom Λ g s hs using 2
  rfl

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

attribute [local instance high] HasCompactification.of_over quasiCompact_left_of_over

section Id

variable (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The identity isomorphism `R(𝟙 X)_! ≅ 𝟭` of the lower shriek on bounded constructible
`𝒪_E`-complexes: `R(𝟙 X)_! ≅ R(𝟙 X)_*` followed by `R(𝟙 X)_* ≅ 𝟭`. -/
noncomputable def PadicIntegersRingObj.boundedConstructibleLowerShriekId :
    PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E (𝟙 X) ≅
      𝟭 (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :=
  boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E (𝟙 X) ≪≫
    boundedConstructibleLowerStarId_padicIntegers ℓ E X

/-- The identity isomorphism `R(𝟙 X)^! ≅ 𝟭` of the exceptional inverse image on bounded
constructible `𝒪_E`-complexes: the right adjoint of `R(𝟙 X)_! ≅ 𝟭`. -/
noncomputable def PadicIntegersRingObj.boundedConstructibleUpperShriekId :
    PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E (𝟙 X) ≅
      𝟭 (Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :=
  (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E (𝟙 X)).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft
      (PadicIntegersRingObj.boundedConstructibleLowerShriekId ℓ E X).symm)

end Id

variable (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)

section Chosen

variable {X Y S : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]

/-- **The chosen reduction comparison of `R(𝟙)_!` is the identity**, through the identity
isomorphisms `R(𝟙)_! ≅ 𝟭` on both sides. -/
theorem squareCompatible_etaleReductionChosenShriekIso_id :
    NatTrans.SquareCompatible (etaleReductionChosenShriekIso ℓ E n (𝟙 X))
      (Functor.idSquareIso (etaleReduction ℓ E.val n X))
      (PadicIntegersRingObj.boundedConstructibleLowerShriekId ℓ E.val X).hom
      (Etale.rightDerivedLowerShriekIdIso
        (@ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n) CommRing.toRing) X.left).hom := by
  have hP :=
    PadicIntegersRingObj.squareCompatible_etaleReductionChosenShriekIso_lowerShriekIsoLowerStar
      ℓ E n (𝟙 X)
  have hF := (etaleReductionExchangeFormalismMorphism ℓ k E n).squareCompatible_pfId
    (SepFinType.mk X)
  refine NatTrans.SquareCompatible.of_eq_natTrans (hP.comp hF) rfl ?_
  have hp : ((Etale.unboundedCompactSupportFormalism
      (integersModPowCoeff.{u} ℓ E.val n)).toSepFinType k).pfId (SepFinType.mk X) =
      Etale.rightDerivedLowerStarIdNatIso (integersModPowCoeff.{u} ℓ E.val n) X.left := by
    rw [Etale.rightDerivedLowerStarIdNatIso_eq]
    exact Etale.unboundedCompactSupportFormalism_pfId _ X.left
  rw [hp, Etale.rightDerivedLowerShriekIdIso, Iso.trans_hom]
  rfl

/-- The chosen reduction comparisons are compatible with the composition isomorphisms
`Rh_! ≅ Rf_! ⋙ Rg_!` for `f ≫ g = h` (`squareCompatible_etaleReductionChosenShriekIso_comp`). -/
theorem squareCompatible_etaleReductionChosenShriekIso_compOfEq {f : X ⟶ Y} {g : Y ⟶ S}
    {h : X ⟶ S} (w : f ≫ g = h) :
    NatTrans.SquareCompatible (etaleReductionChosenShriekIso ℓ E n h)
      (Functor.pasteSquareIso (etaleReductionChosenShriekIso ℓ E n f)
        (etaleReductionChosenShriekIso ℓ E n g))
      (boundedConstructibleLowerShriekCompIsoOfEq_padicIntegers ℓ E.val w).hom
      (Etale.rightDerivedLowerShriekCompIsoOfEq (integersModPowCoeff.{u} ℓ E.val n) f.left g.left
        h.left (by rw [← w]; rfl)).hom := by
  subst w
  exact NatTrans.SquareCompatible.of_eq_natTrans
    (squareCompatible_etaleReductionChosenShriekIso_comp ℓ E n f g)
    (by simp [boundedConstructibleLowerShriekCompIsoOfEq_padicIntegers]) rfl

/-- The comparison `ζ_f` of the reduction with `Rf^!` (`etaleReductionUpperShriekIso`) is the
mate of the chosen comparison `etaleReductionChosenShriekIso` of `Rf_!`. -/
theorem isMateSquare_etaleReductionChosenShriekIso_upperShriekIso (f : X ⟶ Y) :
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f).IsMateSquare
      (Etale.rightDerivedUpperShriekAdjunction _ f.left) (etaleReductionChosenShriekIso ℓ E n f)
      (etaleReductionUpperShriekIso ℓ E.val n f) := by
  rw [← etaleReductionLowerShriekIsoOfCompactification_eq_chosenShriekIso ℓ E n
    (compactificationOverField f), Adjunction.isMateSquare_iff]
  rfl

/-- `isMateSquare_etaleReductionChosenShriekIso_upperShriekIso` for an identity, with the étale
adjunction `R(𝟙)_! ⊣ R(𝟙)^!` of the identity of the underlying scheme. -/
theorem isMateSquare_etaleReductionChosenShriekIso_upperShriekIso_id :
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (𝟙 X)).IsMateSquare
      (Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n) (𝟙 X.left))
      (etaleReductionChosenShriekIso ℓ E n (𝟙 X))
      (etaleReductionUpperShriekIso ℓ E.val n (𝟙 X)) :=
  isMateSquare_etaleReductionChosenShriekIso_upperShriekIso ℓ E n (𝟙 X)

end Chosen

section Retraction

variable {B V : Over (Spec (.of k))} [LocallyOfFiniteType B.hom] [QuasiCompact B.hom]
  [IsSeparated B.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]

/-- **The reduction of the counit of a retraction**: for `s ≫ g = 𝟙 B`, the reduction modulo `ℓⁿ`
of the isomorphism `Rs^! Rg^! 𝒪_E ≅ 𝒪_E`, the conjugate of `R(𝟙)_! ≅ Rs_! ⋙ Rg_!` followed by
`R(𝟙)^! ≅ 𝟭`, is the étale isomorphism `Rs^! ω_g ≅ Λ_B`
(`Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId`), through the comparisons `ζ_s`,
`ζ_g` (`etaleReductionUpperShriekIso`) and `red 𝒪_E ≅ Λ_B` (`etaleReductionUnitIso`). -/
theorem etaleReduction_map_upperShriekCounit_comp_etaleReductionUnitIso_hom (s : B ⟶ V)
    (g : V ⟶ B) (hs : s ≫ g = 𝟙 B) :
    (etaleReduction ℓ E.val n B).map
        ((conjugateIsoEquiv
          ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val s).comp
            (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val g))
          (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (𝟙 B))
          (boundedConstructibleLowerShriekCompIsoOfEq_padicIntegers ℓ E.val hs) ≪≫
          PadicIntegersRingObj.boundedConstructibleUpperShriekId ℓ E.val B).hom.app (𝟙_ _)) ≫
        (etaleReductionUnitIso ℓ E.val n B).hom =
      (etaleReductionUpperShriekIso ℓ E.val n s).hom.app _ ≫
        (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n) s.left).map
          ((etaleReductionUpperShriekIso ℓ E.val n g).hom.app (𝟙_ _) ≫
            (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n) g.left).map
              (etaleReductionUnitIso ℓ E.val n B).hom) ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val n) g.left s.left
          (congrArg Over.Hom.left hs)).hom := by
  rw [Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_unit]
  have key := map_conjugateIsoEquiv_comp_eq _ _ _ _ _
    (Etale.rightDerivedUpperShriekAdjunction (integersModPowCoeff.{u} ℓ E.val n) (𝟙 B.left)) _
    (Etale.rightDerivedLowerShriekCompIsoOfEq (integersModPowCoeff.{u} ℓ E.val n) s.left g.left
      (𝟙 B.left) (congrArg Over.Hom.left hs)) _
    (Etale.rightDerivedLowerShriekIdIso
      (@ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n) CommRing.toRing) B.left)
    (etaleReductionChosenShriekIso ℓ E n (𝟙 B))
    (isMateSquare_etaleReductionChosenShriekIso_upperShriekIso ℓ E n s)
    (isMateSquare_etaleReductionChosenShriekIso_upperShriekIso ℓ E n g)
    (isMateSquare_etaleReductionChosenShriekIso_upperShriekIso_id ℓ E n)
    (squareCompatible_etaleReductionChosenShriekIso_compOfEq ℓ E n hs)
    (squareCompatible_etaleReductionChosenShriekIso_id ℓ E n)
    (etaleReductionUnitIso ℓ E.val n B)
  transport_exact key

end Retraction

end AlgebraicGeometry.ProEtale.CondensedRing
