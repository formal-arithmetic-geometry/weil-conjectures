/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeUpperShriekFinite
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ConstructibleFiniteTorStability
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ConstructibleUpperShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.Constructible
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerShriekComparison
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.UpperShriekFiniteness

/-!
# Derived scalar extension and `Rf^!`

Let `R → S` be a map of finite commutative rings and write `Ψ = - ⊗ᴸ_R S` for the derived
extension of scalars of pro-étale sheaves. For `f : X ⟶ Y` admitting a compactification, the
comparison `b : Ψ (Rf_! M) ⟶ Rf_! (Ψ M)`
(`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekExtendScalarsMap`) is an isomorphism on
`Dᵇctf(X, R)`. The comparison for the exceptional inverse image,

`c_{R,S}(K) : Ψ (Rf^! K) ⟶ Rf^! (Ψ K)`,

is defined as the transpose, for the exceptional adjunction `Rf_! ⊣ Rf^!` with `S`-coefficients,
of `Ψ(ε_R(K)) ∘ b(Rf^! K)⁻¹`.

## Main definitions and results

- `AlgebraicGeometry.ProEtale.rightDerivedUpperShriekExtendScalarsMap`: the comparison
  `c_{R,S}(K)`.
- `rightDerivedLowerShriek_map_rightDerivedUpperShriekExtendScalarsMap_comp_counit`: the
  counit equation characterising `c_{R,S}(K)`, and
  `AlgebraicGeometry.ProEtale.eq_rightDerivedUpperShriekExtendScalarsMap_iff`: it determines
  `c_{R,S}(K)`.
- `AlgebraicGeometry.ProEtale.isIso_rightDerivedUpperShriekExtendScalarsMap`: `c_{R,S}(K)` is an
  isomorphism on `Dᵇctf(Y, R)`.

## Implementation details

Write `K = ν^* G` and `M = f^× Rν_* K`, so that `Rf^! K = ν^* M`. The comparison `c_{R,S}(K)` is
identified, through the counit equation, with the composite of the commutation `Ψ ν^* ≅ ν^* Ψ`,
the comparison pullback of the étale base change map `Ψ (f^× N) ⟶ f^×(Ψ N)` at `N = Rν_* K`
(`AlgebraicGeometry.Etale.isIso_rightDerivedUpperShriekExtendScalarsMapOfFinite_app`) and
`f^×` of the base change map `Ψ (Rν_* K) ⟶ Rν_*(Ψ K)`. The identification uses the compatibility of
the pro-étale and étale base change maps `b` through `ν^*`
(`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekExtendScalarsMap_app_comparison`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S] [Finite R] [Finite S]
  {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f] [CompactSpace Y]

/-- The **comparison for the exceptional inverse image**
`c_{R,S}(K) : Ψ (Rf^! K) ⟶ Rf^! (Ψ K)`, for `Ψ = - ⊗ᴸ_R S`: the transpose, for the exceptional
adjunction `Rf_! ⊣ Rf^!` with `S`-coefficients, of `Rf_! Ψ (Rf^! K) ≅ Ψ (Rf_! Rf^! K) ⟶ Ψ K`. -/
noncomputable def rightDerivedUpperShriekExtendScalarsMap
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} R)))
    (hK : DerivedCategory.TStructure.t.plus K)
    (hfK : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} R) X ((R(f)^![R]).obj K))
    (hΨfK : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} S) X
      ((L(sheafExtendScalars (algebraMap R S) X)).obj ((R(f)^![R]).obj K)))
    (hΨK : DerivedCategory.TStructure.t.plus
      ((L(sheafExtendScalars (algebraMap R S) Y)).obj K)) :
    (L(sheafExtendScalars (algebraMap R S) X)).obj ((R(f)^![R]).obj K) ⟶
      (R(f)^![S]).obj ((L(sheafExtendScalars (algebraMap R S) Y)).obj K) :=
  haveI := isIso_rightDerivedLowerShriekExtendScalarsMap_app R S f hfK
  rightDerivedUpperShriekHomEquiv f hΨfK hΨK
    (inv ((rightDerivedLowerShriekExtendScalarsMap R S f).app ((R(f)^![R]).obj K)) ≫
      (L(sheafExtendScalars (algebraMap R S) Y)).map (rightDerivedUpperShriekCounit f K hK))

variable {R S f}

/-- The **counit equation** characterising `c_{R,S}(K)`:
`ε_S(Ψ K) ∘ Rf_!(c_{R,S}(K)) = Ψ(ε_R(K)) ∘ b(Rf^! K)⁻¹`. -/
theorem rightDerivedLowerShriek_map_rightDerivedUpperShriekExtendScalarsMap_comp_counit
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} R)))
    (hK : DerivedCategory.TStructure.t.plus K)
    (hfK : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} R) X ((R(f)^![R]).obj K))
    (hΨfK : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} S) X
      ((L(sheafExtendScalars (algebraMap R S) X)).obj ((R(f)^![R]).obj K)))
    (hΨK : DerivedCategory.TStructure.t.plus
      ((L(sheafExtendScalars (algebraMap R S) Y)).obj K)) :
    haveI := isIso_rightDerivedLowerShriekExtendScalarsMap_app R S f hfK
    (R(f)_![ModuleCat.{u + 1} S]).map
        (rightDerivedUpperShriekExtendScalarsMap R S f K hK hfK hΨfK hΨK) ≫
      rightDerivedUpperShriekCounit f _ hΨK =
    inv ((rightDerivedLowerShriekExtendScalarsMap R S f).app ((R(f)^![R]).obj K)) ≫
      (L(sheafExtendScalars (algebraMap R S) Y)).map (rightDerivedUpperShriekCounit f K hK) :=
  (rightDerivedUpperShriekHomEquiv f hΨfK hΨK).symm_apply_apply _

/-- The counit equation **determines** the comparison `c_{R,S}(K)`: a morphism
`c : Ψ (Rf^! K) ⟶ Rf^! (Ψ K)` is `c_{R,S}(K)` if and only if
`ε_S(Ψ K) ∘ Rf_!(c) = Ψ(ε_R(K)) ∘ b(Rf^! K)⁻¹`. -/
theorem eq_rightDerivedUpperShriekExtendScalarsMap_iff
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} R)))
    (hK : DerivedCategory.TStructure.t.plus K)
    (hfK : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} R) X ((R(f)^![R]).obj K))
    (hΨfK : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} S) X
      ((L(sheafExtendScalars (algebraMap R S) X)).obj ((R(f)^![R]).obj K)))
    (hΨK : DerivedCategory.TStructure.t.plus
      ((L(sheafExtendScalars (algebraMap R S) Y)).obj K))
    (c : (L(sheafExtendScalars (algebraMap R S) X)).obj ((R(f)^![R]).obj K) ⟶
      (R(f)^![S]).obj ((L(sheafExtendScalars (algebraMap R S) Y)).obj K)) :
    haveI := isIso_rightDerivedLowerShriekExtendScalarsMap_app R S f hfK
    c = rightDerivedUpperShriekExtendScalarsMap R S f K hK hfK hΨfK hΨK ↔
      (R(f)_![ModuleCat.{u + 1} S]).map c ≫ rightDerivedUpperShriekCounit f _ hΨK =
        inv ((rightDerivedLowerShriekExtendScalarsMap R S f).app ((R(f)^![R]).obj K)) ≫
          (L(sheafExtendScalars (algebraMap R S) Y)).map
            (rightDerivedUpperShriekCounit f K hK) := by
  rw [← rightDerivedLowerShriek_map_rightDerivedUpperShriekExtendScalarsMap_comp_counit K hK hfK
    hΨfK hΨK]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact (rightDerivedUpperShriekHomEquiv f hΨfK hΨK).symm.injective h

section Constructible

variable {k : Type u} [Field k] [HasInvertibleExponent R (Spec (.of k))]
  (aY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType aY] [QuasiCompact aY] [LocallyOfFiniteType f]
  [QuasiCompact f] {K : DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} R))}
  (hK : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} R) Y K)

include aY hK

omit [CompactSpace Y] [LocallyOfFiniteType f] in
/-- For `K ∈ Dᵇctf(Y, R)`, the exceptional inverse image `Rf^! K` is in `Dᵇctf(X, R)`. -/
lemma constructibleFiniteTor_rightDerivedUpperShriek_obj_of_field :
    DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} R) X ((R(f)^![R]).obj K) :=
  haveI : HasInvertibleExponent R Y := .of_hom aY
  constructibleFiniteTor_rightDerivedUpperShriek R aY f hK

omit [CompactSpace Y] in
/-- For `K ∈ Dᵇctf(Y, R)`, the scalar extension `Ψ (Rf^! K)` is in `Dᵇctf(X, S)`. -/
lemma constructibleFiniteTor_leftDerivedSheafExtendScalars_rightDerivedUpperShriek_obj :
    DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} S) X
      ((L(sheafExtendScalars (algebraMap R S) X)).obj ((R(f)^![R]).obj K)) :=
  haveI : HasInvertibleExponent R X := .of_hom (f ≫ aY)
  constructibleFiniteTor_leftDerivedSheafExtendScalars (f ≫ aY)
    (constructibleFiniteTor_rightDerivedUpperShriek_obj_of_field aY hK)

omit [CompactSpace Y] in
/-- For `K ∈ Dᵇctf(Y, R)`, the scalar extension `Ψ K` is in `Dᵇctf(Y, S)`. -/
lemma constructibleFiniteTor_leftDerivedSheafExtendScalars_obj_of_field :
    DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} S) Y
      ((L(sheafExtendScalars (algebraMap R S) Y)).obj K) :=
  haveI : HasInvertibleExponent R Y := .of_hom aY
  constructibleFiniteTor_leftDerivedSheafExtendScalars aY hK

/-- For `K ∈ Dᵇctf(Y, R)`, `f` separated of finite type between schemes of finite type over a
field `k` in which the exponents of `R` and `S` are invertible, the comparison
`c_{R,S}(K) : Ψ (Rf^! K) ⟶ Rf^! (Ψ K)` is an **isomorphism**. -/
theorem isIso_rightDerivedUpperShriekExtendScalarsMap
    [HasInvertibleExponent S (Spec (.of k))] [IsSeparated aY] [IsSeparated f] :
    IsIso (rightDerivedUpperShriekExtendScalarsMap R S f K hK.plus
      (constructibleFiniteTor_rightDerivedUpperShriek_obj_of_field aY hK)
      (constructibleFiniteTor_leftDerivedSheafExtendScalars_rightDerivedUpperShriek_obj aY
        hK).plusEtaleOrigin
      (constructibleFiniteTor_leftDerivedSheafExtendScalars_obj_of_field (S := S) aY hK).plus) := by
  have : HasInvertibleExponent R Y := .of_hom aY
  have hK' := hK.plus
  have hfK := constructibleFiniteTor_rightDerivedUpperShriek_obj_of_field (f := f) aY hK
  have hΨfK := constructibleFiniteTor_leftDerivedSheafExtendScalars_rightDerivedUpperShriek_obj
    (S := S) (f := f) aY hK
  have hΨK :=
    (constructibleFiniteTor_leftDerivedSheafExtendScalars_obj_of_field (S := S) aY hK).plus
  -- `K` is the comparison pullback of an étale object `G`
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_constructibleFiniteTor_iso_mapDerivedCategory R hK
  have hGp : DerivedCategory.TStructure.t.plus G := by
    obtain ⟨n, hn⟩ := DerivedCategory.TStructure.t.plus.prop_of_iso e.symm hK'
    exact ⟨n, isGE_of_isGE_mapDerivedCategory_comparisonUpperStar hn⟩
  have hΨG := plus_leftDerivedEtaleSheafExtendScalars_obj R S
    (DerivedCategory.TStructure.t.plus.prop_of_iso
      ((L(sheafExtendScalars (algebraMap R S) Y)).mapIso e).symm hΨK)
  -- the étale exceptional inverse image `M = f^× Rν_* K`, with `Rf^! K = ν^* M`
  have hMp := plus_etaleRightDerivedUpperShriek_obj f hK'
  have hΨM := plus_leftDerivedEtaleSheafExtendScalars_obj R S hΨfK.plus
  -- the base change map of `Rν_*` at `K` is an isomorphism
  have hθ : IsIso ((rightDerivedComparisonLowerStarExtendScalarsMap R S Y).app K) :=
    (NatTrans.isIso_app_iff_of_iso _ e).1
      (isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_mapDerivedCategory_obj R S hGp hΨG)
  -- the étale base change map at `Rν_* K` is an isomorphism
  have hce : IsIso ((Etale.rightDerivedUpperShriekExtendScalarsMapOfFinite R S f).app
      ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K)) := by
    have hG' := Etale.isIso_rightDerivedUpperShriekExtendScalarsMapOfFinite_app R S f aY hG
    have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} R) Y G hGp
    exact (NatTrans.isIso_app_iff_of_iso _
      (asIso ((derivedComparisonAdjunction (ModuleCat.{u + 1} R) Y).unit.app G) ≪≫
        (R(ν_*(Y)[ModuleCat.{u + 1} R])).mapIso e)).1 hG'
  have hc := (eq_rightDerivedUpperShriekExtendScalarsMap_iff K hK' hfK hΨfK.plusEtaleOrigin hΨK
    ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).inv.app
        ((Etale.rightDerivedUpperShriek R f).obj ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K)) ≫
      (D(ν^*(X)[ModuleCat.{u + 1} S])).map
        ((Etale.rightDerivedUpperShriekExtendScalarsMapOfFinite R S f).app
          ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K)) ≫
      (D(ν^*(X)[ModuleCat.{u + 1} S])).map ((Etale.rightDerivedUpperShriek S f).map
        ((rightDerivedComparisonLowerStarExtendScalarsMap R S Y).app K)))).2 (by
    rw [IsIso.eq_inv_comp]
    simp only [rightDerivedUpperShriekCounit, Functor.map_comp, Category.assoc, Iso.app_hom]
    have h1 := (rightDerivedLowerShriekComparisonIso (ModuleCat.{u + 1} S) f).hom.naturality
      (X := ⟨_, hΨM⟩) (Y := ⟨_, plus_etaleRightDerivedUpperShriek_obj f hΨK⟩)
      (ObjectProperty.homMk ((Etale.rightDerivedUpperShriekExtendScalarsMapOfFinite R S f).app
          ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K) ≫
        (Etale.rightDerivedUpperShriek S f).map
          ((rightDerivedComparisonLowerStarExtendScalarsMap R S Y).app K)))
    dsimp at h1
    simp only [Functor.map_comp, Category.assoc] at h1
    have h2 : (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} S) f).map
          ((Etale.rightDerivedUpperShriekExtendScalarsMapOfFinite R S f).app
            ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K)) ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} S) f).map
          ((Etale.rightDerivedUpperShriek S f).map
            ((rightDerivedComparisonLowerStarExtendScalarsMap R S Y).app K)) ≫
        (Etale.rightDerivedUpperShriekAdjunction S f).counit.app
          ((R(ν_*(Y)[ModuleCat.{u + 1} S])).obj
            ((L(sheafExtendScalars (algebraMap R S) Y)).obj K)) =
      (Etale.rightDerivedLowerShriekExtendScalarsIsoOfFinite R S f).hom.app
          ((Etale.rightDerivedUpperShriek R f).obj ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K)) ≫
        (L(Etale.sheafExtendScalars (algebraMap R S) Y)).map
          ((Etale.rightDerivedUpperShriekAdjunction R f).counit.app
            ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K)) ≫
        (rightDerivedComparisonLowerStarExtendScalarsMap R S Y).app K := by
      erw [(Etale.rightDerivedUpperShriekAdjunction S f).counit_naturality]
      rw [Etale.map_rightDerivedUpperShriekExtendScalarsMapOfFinite_app_comp_counit_assoc]
    have h2' := congrArg (D(ν^*(Y)[ModuleCat.{u + 1} S])).map h2
    simp only [Functor.map_comp] at h2'
    have h3 := rightDerivedLowerShriekExtendScalarsMap_app_comparison R S f ⟨_, hMp⟩ hΨM
    have h4 := congrArg (D(ν^*(Y)[ModuleCat.{u + 1} S])).map
      (Etale.rightDerivedLowerShriekExtendScalarsMap_app_comp_isoOfFinite_hom_app R S f
        ((Etale.rightDerivedUpperShriek R f).obj ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K)))
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at h4
    have h5 := (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).inv.naturality
      ((Etale.rightDerivedUpperShriekAdjunction R f).counit.app
        ((R(ν_*(Y)[ModuleCat.{u + 1} R])).obj K))
    dsimp at h5
    have h6 := mateEquiv_counit (derivedComparisonAdjunction (ModuleCat.{u + 1} R) Y)
      (derivedComparisonAdjunction (ModuleCat.{u + 1} S) Y)
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).hom K
    rw [reassoc_of% h1, reassoc_of% h2']
    erw [reassoc_of% h3]
    rw [reassoc_of% h4, ← reassoc_of% h5]
    erw [h6]
    rw [Iso.inv_hom_id_app_assoc]
    )
  rw [← hc]
  infer_instance

end Constructible

end AlgebraicGeometry.ProEtale
