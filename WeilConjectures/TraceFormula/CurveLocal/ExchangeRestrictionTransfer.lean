/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeUpperShriekFinite
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.DualReduction
public import WeilConjectures.TraceFormula.CurveLocal.ReductionExchangeRestriction
public import WeilConjectures.TraceFormula.CurveLocal.StrictLocalExchangeRestriction

/-!

# Transporting the étale exchange restriction

For a cartesian square `ι ≫ c = d ≫ Δ` of schemes with `d` a closed immersion, this file
compares the étale exchange restriction `ρ_P : Lι^* Rc^! P ⟶ Rd^! LΔ^* P`
(`AlgebraicGeometry.Etale.exchangeRestriction`) with:

* the exchange restriction of a square `ι ≫ g = d ≫ Δ'` identified with the given one through
  an isomorphism `φ` of the ambient scheme, at `Lφ^* P`
  (`AlgebraicGeometry.Etale.exists_exchangeRestriction_comp_eq_of_isIso`);
* the exchange restriction with coefficients extended along a homomorphism `R ⟶ S` of finite
  rings, at `P ⊗ᴸ_R S`
  (`AlgebraicGeometry.Etale.exists_extendScalars_map_exchangeRestriction_comp_eq`).

In both cases the transport of `ρ_P`, followed by an isomorphism, factors through the new exchange
restriction (`CategoryTheory.Adjunction.exists_map_mateEquiv_app_comp_eq`). The file also
records how external products behave under interchanging the factors and under extension of
scalars.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

section Iso

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {S C X F : Scheme.{u}} {c : C ⟶ S}
  {Δ : X ⟶ S} {ι : F ⟶ C} {d : F ⟶ X} [HasCompactification c] [HasCompactification d]
  [QuasiCompact d] [IsClosedImmersion d]

/-- **The exchange restriction along an isomorphism of the ambient scheme**: let `ι ≫ c = d ≫ Δ`
be a cartesian square with `d` a closed immersion and `φ : S' ⟶ S` an isomorphism with
`g ≫ φ = c` and `Δ' ≫ φ = Δ`. Then `ρ_P`, followed by an isomorphism, factors through the
exchange restriction of the square `ι ≫ g = d ≫ Δ'` at `Lφ^* P`. -/
theorem exists_exchangeRestriction_comp_eq_of_isIso (sq : IsPullback ι d c Δ) {S' : Scheme.{u}}
    (φ : S' ⟶ S) [IsIso φ] {g : C ⟶ S'} {Δ' : X ⟶ S'} (hg : g ≫ φ = c) (hΔ : Δ' ≫ φ = Δ)
    [HasCompactification g] [QuasiCompact g] (sq' : IsPullback ι d g Δ')
    (P : DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ∃ (s : (L((ι)^*[ModuleCat.{u + 1} Λ])).obj ((R(c)^![Λ]).obj P) ⟶
        (L((ι)^*[ModuleCat.{u + 1} Λ])).obj
          ((R(g)^![Λ]).obj ((L((φ)^*[ModuleCat.{u + 1} Λ])).obj P)))
      (β : (R(d)^![Λ]).obj ((L((Δ)^*[ModuleCat.{u + 1} Λ])).obj P) ⟶
        (R(d)^![Λ]).obj
          ((L((Δ')^*[ModuleCat.{u + 1} Λ])).obj ((L((φ)^*[ModuleCat.{u + 1} Λ])).obj P))),
      IsIso β ∧ exchangeRestriction Λ sq P ≫ β =
        s ≫ exchangeRestriction Λ sq' ((L((φ)^*[ModuleCat.{u + 1} Λ])).obj P) := by
  have := full_rightDerivedLowerShriek_of_isClosedImmersion Λ d
  obtain ⟨s, hs⟩ := Adjunction.exists_map_mateEquiv_app_comp_eq
    (rightDerivedUpperShriekAdjunction Λ c) (rightDerivedUpperShriekAdjunction Λ d) _ _
    (lowerShriekBaseChangeIso Λ sq)
    (rightDerivedUpperShriekAdjunction Λ g) (rightDerivedUpperShriekAdjunction Λ d) _ _
    (lowerShriekBaseChangeIso Λ sq') L((φ)^*[ModuleCat.{u + 1} Λ]) (𝟭 _) (𝟭 _) (𝟭 _)
    (lowerShriekUpperStarIsoOfIsIso Λ g φ c hg ≪≫ (Functor.leftUnitor _).symm)
    (Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)
    (Functor.rightUnitor _ ≪≫ leftDerivedUpperStarComp _ Δ' φ Δ hΔ.symm) P
  refine ⟨s, (R(d)^![Λ]).map ((leftDerivedUpperStarComp _ Δ' φ Δ hΔ.symm).hom.app P),
    inferInstance, ?_⟩
  have hm : (mateEquiv (rightDerivedUpperShriekAdjunction Λ d)
      (rightDerivedUpperShriekAdjunction Λ d)
      (TwoSquare.mk _ _ _ _ ((R(d)_![ModuleCat.{u + 1} Λ]).rightUnitor ≪≫
        (R(d)_![ModuleCat.{u + 1} Λ]).leftUnitor.symm).inv)).app
        ((L((Δ)^*[ModuleCat.{u + 1} Λ])).obj P) = 𝟙 _ := by
    simp [mateEquiv_apply]
  rw [hm] at hs
  simp only [Functor.id_map, Iso.trans_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
    Functor.map_comp] at hs
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at hs
  exact hs

end Iso

section Swap

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- **Interchanging the factors of an external product**: the pullback along the symmetry
`Y ×_B X ≅ X ×_B Y` of `K ⊠ M` is `M ⊠ K`. -/
theorem nonempty_leftDerivedUpperStar_pullbackSymmetry_externalProduct_iso {B X Y : Scheme.{u}}
    (f : X ⟶ B) (g : Y ⟶ B)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    Nonempty ((L(((pullbackSymmetry g f).hom)^*[ModuleCat.{u + 1} Λ])).obj
        (externalProduct (ModuleCat.{u + 1} Λ) f g K M) ≅
      externalProduct (ModuleCat.{u + 1} Λ) g f M K) := by
  obtain ⟨eB⟩ := nonempty_iso_derivedTensor_flip (ModuleCat.{u + 1} Λ) (pullback g f)
  let A := ModuleCat.{u + 1} Λ
  let φ := (pullbackSymmetry g f).hom
  exact ⟨leftDerivedUpperStarTensorIso A φ _ _ ≪≫
    ((derivedTensor A (pullback g f)).mapIso
        ((leftDerivedUpperStarComp A φ (pullback.fst f g) (pullback.snd g f)
          (by simp [φ])).app _).symm).app _ ≪≫
    ((derivedTensor A (pullback g f)).obj _).mapIso
        ((leftDerivedUpperStarComp A φ (pullback.snd f g) (pullback.fst g f)
          (by simp [φ])).app _).symm ≪≫
    (eB.app _).app _⟩

end Swap

section ExtendScalars

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S] [Finite R] [Finite S]

omit [Finite R] [Finite S] in
/-- **Extension of scalars of an external product**: `(K ⊠ M) ⊗ᴸ_R S ≅ (K ⊗ᴸ_R S) ⊠ (M ⊗ᴸ_R S)`. -/
theorem nonempty_extendScalars_externalProduct_iso {B X Y : Scheme.{u}} (f : X ⟶ B) (g : Y ⟶ B)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)))
    (M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    Nonempty ((L(sheafExtendScalars (algebraMap R S) (pullback f g))).obj
        (externalProduct (ModuleCat.{u + 1} R) f g K M) ≅
      externalProduct (ModuleCat.{u + 1} S) f g
        ((L(sheafExtendScalars (algebraMap R S) X)).obj K)
        ((L(sheafExtendScalars (algebraMap R S) Y)).obj M)) :=
  ⟨((asIso (sheafExtendScalars (algebraMap R S) (pullback f g)).leftDerivedTensorComparison).app
      _).app _ ≪≫
    ((derivedTensor (ModuleCat.{u + 1} S) (pullback f g)).mapIso
        ((leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S)
          (pullback.fst f g)).app K).symm).app _ ≪≫
    ((derivedTensor (ModuleCat.{u + 1} S) (pullback f g)).obj _).mapIso
        ((leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S)
          (pullback.snd f g)).app M).symm⟩

/-- **The exchange restriction under extension of finite coefficients**: let `R ⟶ S` be a
homomorphism of finite rings, the exponent of `R` invertible in a field `k`, and
`ι ≫ c = d ≫ Δ` a cartesian square with `d` a separated closed immersion of finite type into a
separated `k`-scheme `X` of finite type. If `LΔ^* P ∈ Dctf(X, R)`, then the extension of scalars
`Ψ = - ⊗ᴸ_R S` of `ρ_P`, followed by an isomorphism, factors through the exchange restriction
of `Ψ P`. -/
theorem exists_extendScalars_map_exchangeRestriction_comp_eq {k : Type u} [Field k]
    [HasInvertibleExponent R (Spec (.of k))] {W C X F : Scheme.{u}} {c : C ⟶ W} {Δ : X ⟶ W}
    {ι : F ⟶ C} {d : F ⟶ X} [HasCompactification c] [HasCompactification d] [QuasiCompact d]
    [IsClosedImmersion d] [IsSeparated d] [LocallyOfFiniteType d] (aX : X ⟶ Spec (.of k))
    [IsSeparated aX] [LocallyOfFiniteType aX] [QuasiCompact aX] (sq : IsPullback ι d c Δ)
    (P : DerivedCategory (Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} R)))
    (hP : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} R) X
      ((L((Δ)^*[ModuleCat.{u + 1} R])).obj P)) :
    ∃ (s : (L(sheafExtendScalars (algebraMap R S) F)).obj
          ((L((ι)^*[ModuleCat.{u + 1} R])).obj ((R(c)^![R]).obj P)) ⟶
        (L((ι)^*[ModuleCat.{u + 1} S])).obj
          ((R(c)^![S]).obj ((L(sheafExtendScalars (algebraMap R S) W)).obj P)))
      (β : (L(sheafExtendScalars (algebraMap R S) F)).obj
          ((R(d)^![R]).obj ((L((Δ)^*[ModuleCat.{u + 1} R])).obj P)) ⟶
        (R(d)^![S]).obj ((L((Δ)^*[ModuleCat.{u + 1} S])).obj
          ((L(sheafExtendScalars (algebraMap R S) W)).obj P))),
      IsIso β ∧ (L(sheafExtendScalars (algebraMap R S) F)).map (exchangeRestriction R sq P) ≫ β =
        s ≫ exchangeRestriction S sq ((L(sheafExtendScalars (algebraMap R S) W)).obj P) := by
  have := full_rightDerivedLowerShriek_of_isClosedImmersion S d
  have := isIso_rightDerivedUpperShriekExtendScalarsMapOfFinite_app R S d aX hP
  obtain ⟨s, hs⟩ := Adjunction.exists_map_mateEquiv_app_comp_eq
    (rightDerivedUpperShriekAdjunction R c) (rightDerivedUpperShriekAdjunction R d) _ _
    (lowerShriekBaseChangeIso R sq)
    (rightDerivedUpperShriekAdjunction S c) (rightDerivedUpperShriekAdjunction S d) _ _
    (lowerShriekBaseChangeIso S sq) _ _ _ _
    (rightDerivedLowerShriekExtendScalarsIsoOfFinite R S c).symm
    (rightDerivedLowerShriekExtendScalarsIsoOfFinite R S d).symm
    (leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S) Δ).symm P
  exact ⟨s, (rightDerivedUpperShriekExtendScalarsMapOfFinite R S d).app _ ≫
    (R(d)^![S]).map ((leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S) Δ).inv.app P),
    inferInstance, hs⟩

end ExtendScalars

end AlgebraicGeometry.Etale
