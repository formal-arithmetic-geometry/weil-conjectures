/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ConjugateIsoComp
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.ShriekCompositionPushforwardData
public import WeilConjectures.TraceFormula.IntegersToPadicAlgClLowerShriek

/-!
# The integral coefficient comparisons for `f^!` and the composition of morphisms

For composable morphisms `f : X ⟶ Y`, `g : Y ⟶ S` of separated schemes of finite type over `k`,
this file defines the composition isomorphism `R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` on bounded
constructible `𝒪_E`-complexes
(`ProEtale.CondensedRing.boundedConstructibleUpperShriekComp_padicIntegers`), the conjugate of
`ProEtale.CondensedRing.boundedConstructibleLowerShriekComp_padicIntegers`, and proves that the
comparisons `f^! ⋙ T ⟶ T ⋙ f^!` are compatible with the composition isomorphisms:

* for the extension of scalars `T` along `𝒪_E ⟶ E`
  (`ProEtale.CondensedRing.boundedConstructibleUpperShriekComp_extendScalars`);
* for the extension of scalars `T` along `𝒪_E ⟶ ℚ̄_ℓ`
  (`ProEtale.CondensedRing.boundedConstructibleUpperShriekComp_integersToPadicAlgCl`).

In both cases the comparison for `f^!` is the mate of the inverse of the comparison for `Rf_!`,
and the composition isomorphisms for `f^!` are the conjugates of those for `Rf_!`, so the
statement follows from the compatibility of the `Rf_!` comparisons with composition by
`CategoryTheory.mateEquiv_inv_app_comp_conjugateIsoEquiv'`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

section Integral

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] [Algebra ℚ_[ℓ] E]
  [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]
  {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y S : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
  [IsSeparated S.hom] (f : X ⟶ Y) (g : Y ⟶ S)

/-- The composition isomorphism `R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` for the exceptional inverse image on
bounded constructible `𝒪_E`-sheaves: the conjugate of
`boundedConstructibleLowerShriekComp_padicIntegers` under the adjunctions
`R(f ≫ g)_! ⊣ R(f ≫ g)^!` and `Rf_! ⋙ Rg_! ⊣ Rg^! ⋙ Rf^!`. -/
noncomputable def boundedConstructibleUpperShriekComp_padicIntegers :
    PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E (f ≫ g) ≅
      PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E g ⋙
        PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E f :=
  conjugateIsoEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E (f ≫ g))
    ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f).comp
      (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E g))
    (boundedConstructibleLowerShriekComp_padicIntegers ℓ E f g).symm

end Integral

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ) {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] {X Y S : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
  [IsSeparated S.hom] (f : X ⟶ Y) (g : Y ⟶ S)

/-- **The (Shriek) comparison for `𝒪_E ⟶ E` is compatible with the composition of morphisms.**
For the extension of scalars `T` along `𝒪_E ⟶ E`, the comparison
`R(f ≫ g)_! ⋙ T ≅ T ⋙ R(f ≫ g)_!` corresponds, under the composition isomorphisms
`R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` over `𝒪_E` and over `E`, to the comparison pasted from those for `f`
and for `g`. -/
theorem squareCompatible_boundedConstructibleLowerShriekComp_extendScalars :
    NatTrans.SquareCompatible (boundedConstructibleLowerShriekExtendScalarsIso ℓ E (f ≫ g))
      (Functor.pasteSquareIso (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f)
        (boundedConstructibleLowerShriekExtendScalarsIso ℓ E g))
      (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g).hom
      (boundedConstructibleLowerShriekComp ℓ E f g).hom :=
  (squareCompatible_lowerShriekComp_extendScalars ℓ E k f g).of_eq_natTrans rfl
    (congrArg Iso.hom (boundedConstructibleLowerShriekComp_eq_lowerShriekComp ℓ E f g).symm)

/-- **The `f^!` comparison for `𝒪_E ⟶ E` is compatible with the composition of morphisms.** For
the extension of scalars `T` along `𝒪_E ⟶ E`, the comparison
`R(f ≫ g)^! ⋙ T ⟶ T ⋙ R(f ≫ g)^!` followed by the composition isomorphism
`R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` over `E` equals the composition isomorphism over `𝒪_E` followed by the
comparisons for `g` and for `f`. -/
theorem boundedConstructibleUpperShriekComp_extendScalars
    (K : Dᵇc(S.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars X.left ℓ E).map
        ((boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app K) ≫
      (boundedConstructibleUpperShriekExtendScalars ℓ E f).app
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj K) ≫
      (ContinuousMapRingObj.boundedConstructibleUpperShriek ℓ E f).map
        ((boundedConstructibleUpperShriekExtendScalars ℓ E g).app K) =
    (boundedConstructibleUpperShriekExtendScalars ℓ E (f ≫ g)).app K ≫
      (boundedConstructibleUpperShriekComp ℓ E f g).hom.app
        ((boundedConstructibleExtendScalars S.left ℓ E).obj K) :=
  mateEquiv_inv_app_comp_conjugateIsoEquiv'
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val g)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (f ≫ g))
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E f)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E g)
    (ContinuousMapRingObj.boundedConstructibleUpperShriekAdjunction ℓ E (f ≫ g))
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E f)
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E g)
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E (f ≫ g))
    (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g)
    (boundedConstructibleLowerShriekComp ℓ E f g)
    (squareCompatible_boundedConstructibleLowerShriekComp_extendScalars ℓ E f g)
    (boundedConstructibleUpperShriekExtendScalars_eq_mateEquiv ℓ E f)
    (boundedConstructibleUpperShriekExtendScalars_eq_mateEquiv ℓ E g)
    (boundedConstructibleUpperShriekExtendScalars_eq_mateEquiv ℓ E (f ≫ g)) rfl rfl K

/-- **The (Shriek) comparison for `𝒪_E ⟶ ℚ̄_ℓ` is compatible with the composition of
morphisms.** For the extension of scalars `T` along `𝒪_E ⟶ ℚ̄_ℓ`, the comparison
`R(f ≫ g)_! ⋙ T ≅ T ⋙ R(f ≫ g)_!` corresponds, under the composition isomorphisms
`R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` over `𝒪_E` and over `ℚ̄_ℓ`, to the comparison pasted from those for
`f` and for `g`. -/
theorem squareCompatible_boundedConstructibleLowerShriekComp_integersToPadicAlgCl :
    NatTrans.SquareCompatible
      (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E (f ≫ g)).symm
      (Functor.pasteSquareIso (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).symm
        (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E g).symm)
      (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g).hom
      (boundedConstructibleLowerShriekComp_padicAlgCl ℓ f g).hom := by
  intro M
  have H := NatTrans.SquareCompatible.hom_app_comp_of_comp_paste
    (squareCompatible_lowerShriekComp_extendScalars ℓ E k f g)
    (squareCompatible_lowerShriekComp_toPadicAlgCl ℓ E k f g) M
  have e₁ := boundedConstructibleLowerShriekIntegersToPadicAlgClIso_inv_app ℓ E g
    ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val f).obj M)
  have e₂ := boundedConstructibleLowerShriekIntegersToPadicAlgClIso_inv_app ℓ E f M
  have e₃ := boundedConstructibleLowerShriekIntegersToPadicAlgClIso_inv_app ℓ E (f ≫ g) M
  rw [Functor.pasteSquareIso_hom_app]
  simp only [Iso.symm_hom, e₁, e₂, e₃, Functor.comp_map, Functor.map_comp, Category.assoc] at H ⊢
  exact H

/-- The comparison for `f^!` along `𝒪_E ⟶ ℚ̄_ℓ` as the mate of the inverse of a two-square. -/
lemma boundedConstructibleUpperShriekIntegersToPadicAlgCl_eq_mateEquiv_symm_inv :
    boundedConstructibleUpperShriekIntegersToPadicAlgCl ℓ E f =
      mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
        (boundedConstructibleUpperShriekAdjunction ℓ f)
        (TwoSquare.mk _ _ _ _
          (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).symm.inv) :=
  rfl

/-- **The `f^!` comparison for `𝒪_E ⟶ ℚ̄_ℓ` is compatible with the composition of morphisms.**
For the extension of scalars `T` along `𝒪_E ⟶ ℚ̄_ℓ`, the comparison
`R(f ≫ g)^! ⋙ T ⟶ T ⋙ R(f ≫ g)^!` followed by the composition isomorphism
`R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` over `ℚ̄_ℓ` equals the composition isomorphism over `𝒪_E` followed
by the comparisons for `g` and for `f`. -/
theorem boundedConstructibleUpperShriekComp_integersToPadicAlgCl
    (K : Dᵇc(S.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars X.left ℓ E ⋙ boundedConstructibleToPadicAlgCl X.left ℓ E).map
        ((boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app K) ≫
      (boundedConstructibleUpperShriekIntegersToPadicAlgCl ℓ E f).app
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj K) ≫
      (boundedConstructibleUpperShriek ℓ f).map
        ((boundedConstructibleUpperShriekIntegersToPadicAlgCl ℓ E g).app K) =
    (boundedConstructibleUpperShriekIntegersToPadicAlgCl ℓ E (f ≫ g)).app K ≫
      (boundedConstructibleUpperShriekComp_padicAlgCl ℓ f g).hom.app
        ((boundedConstructibleExtendScalars S.left ℓ E ⋙
          boundedConstructibleToPadicAlgCl S.left ℓ E).obj K) := by
  have h := mateEquiv_inv_app_comp_conjugateIsoEquiv
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val g)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (f ≫ g))
    (boundedConstructibleUpperShriekAdjunction ℓ f) (boundedConstructibleUpperShriekAdjunction ℓ g)
    (boundedConstructibleUpperShriekAdjunction ℓ (f ≫ g))
    (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E f).symm
    (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E g).symm
    (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E (f ≫ g)).symm
    (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g)
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ f g)
    (squareCompatible_boundedConstructibleLowerShriekComp_integersToPadicAlgCl ℓ E f g) K
  have hU : boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g =
      conjugateIsoEquiv
        (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (f ≫ g))
        ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f).comp
          (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val g))
        (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g).symm := rfl
  have hUₜ : boundedConstructibleUpperShriekComp_padicAlgCl ℓ f g =
      conjugateIsoEquiv (boundedConstructibleUpperShriekAdjunction ℓ (f ≫ g))
        ((boundedConstructibleUpperShriekAdjunction ℓ f).comp
          (boundedConstructibleUpperShriekAdjunction ℓ g))
        (boundedConstructibleLowerShriekComp_padicAlgCl ℓ f g).symm := rfl
  convert h using 3
  · exact congrArg (fun e ↦ e.hom.app K) hU
  · exact congrArg (fun t ↦ t.app _)
      (boundedConstructibleUpperShriekIntegersToPadicAlgCl_eq_mateEquiv_symm_inv ℓ E f)
  · exact congrArg (fun t ↦ (boundedConstructibleUpperShriek ℓ f).map (t.app K))
      (boundedConstructibleUpperShriekIntegersToPadicAlgCl_eq_mateEquiv_symm_inv ℓ E g)
  · exact boundedConstructibleUpperShriekIntegersToPadicAlgCl_eq_mateEquiv_symm_inv ℓ E (f ≫ g)
  · exact congrArg Iso.hom hUₜ

end AlgebraicGeometry.ProEtale.CondensedRing
