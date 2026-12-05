/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeUpperShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleOriginHomology
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.ComparisonLowerStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.UpperStarComparisonCoherence
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekComparison
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerStarComparisonMate
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.OpenLowerShriekComparisonMate

/-!
# Derived scalar extension, `Rf_!` and the comparison with the étale site

Let `R ⟶ S` be a homomorphism of commutative rings and write `Ψ = - ⊗ᴸ_R S` for derived extension
of scalars, on the étale and on the pro-étale site. The pro-étale and étale base change maps
`b : Ψ (Rf_! K) ⟶ Rf_!(Ψ K)` correspond to each other through the comparison pullback `ν^*`: for
`M ∈ D⁺(X_ét, R)` with `Ψ M` bounded below, the square

```
Ψ (Rf_! ν^* M) ──b──▶ Rf_!(Ψ ν^* M) ≅ Rf_!(ν^* Ψ M)
      │≅                                   │≅
Ψ (ν^* Rf_! M) ≅ ν^* Ψ (Rf_! M) ──ν^* b──▶ ν^* Rf_!(Ψ M)
```

commutes (`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekExtendScalarsMap_app_comparison`),
where the vertical maps are the compact-support comparisons
(`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekComparisonIso`) and the commutation
`Ψ ν^* ≅ ν^* Ψ`
(`AlgebraicGeometry.ProEtale.leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso`).

We also show that the base change map `Ψ (Rν_* K) ⟶ Rν_*(Ψ K)` is an isomorphism at objects
`K = ν^* G` with `G` and `Ψ G` bounded below
(`isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_mapDerivedCategory_obj`).

## Implementation details

Unqualified names below are in the namespace `AlgebraicGeometry.ProEtale`. Along the chosen
compactification `X ⟶[i] Z ⟶[g] Y` the square splits into a square for the extension by zero
`i_!` (`openImmersionLowerShriekExtendScalarsIso_comparison`) and a square for the proper direct
image `Rg_*` (`rightDerivedLowerStarExtendScalarsMap_app_comparison`). In both, the base change
maps of `Ψ` are mates of the commutations of `Ψ` with the derived pullbacks, and the comparisons
with the étale site are mates of the commutation `ν^* Lg^* ≅ Lg^* ν^*`
(`mateEquiv_mapDerivedCategorySquareIso_openImmersionLowerShriekComparisonUpperStarIso`,
`rightDerivedLowerStarComparisonIso_inv_app`). Both squares therefore
follow, by pasting mates (`CategoryTheory.mateEquiv_vcomp`), from the coherence of the three
commutations of `Lg^*`, `Ψ` and `ν^*` with each other
(`leftDerivedUpperStarExtendScalarsIso_comparisonUpperStar`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

-- Use the monoidal structure of the derived tensor product of étale sheaves, see
-- `WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S]

section ComparisonLowerStar

variable {X : Scheme.{u}}

/-- If `ν^* G ⊗ᴸ_R S` is bounded below, so is `G ⊗ᴸ_R S`. -/
lemma plus_leftDerivedEtaleSheafExtendScalars_obj
    {G : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))}
    (hG : DerivedCategory.TStructure.t.plus
      ((L(sheafExtendScalars (algebraMap R S) X)).obj (D(ν^*(X)[ModuleCat.{u + 1} R]).obj G))) :
    DerivedCategory.TStructure.t.plus
      ((L(Etale.sheafExtendScalars (algebraMap R S) X)).obj G) := by
  obtain ⟨n, hn⟩ := DerivedCategory.TStructure.t.plus.prop_of_iso
    ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).app G).symm hG
  exact ⟨n, isGE_of_isGE_mapDerivedCategory_comparisonUpperStar hn⟩

/-- The base change map `Ψ (Rν_* K) ⟶ Rν_*(Ψ K)` is an isomorphism at `K = ν^* G` for `G` and
`Ψ G` bounded below. -/
theorem isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_mapDerivedCategory_obj
    {G : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))}
    (hG : DerivedCategory.TStructure.t.plus G)
    (hΨG : DerivedCategory.TStructure.t.plus
      ((L(Etale.sheafExtendScalars (algebraMap R S) X)).obj G)) :
    IsIso ((rightDerivedComparisonLowerStarExtendScalarsMap R S X).app
      ((D(ν^*(X)[ModuleCat.{u + 1} R])).obj G)) := by
  have h := unit_mateEquiv (derivedComparisonAdjunction (ModuleCat.{u + 1} R) X)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} S) X)
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom G
  have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} R) X G hG
  have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} S) X _ hΨG
  have : IsIso ((L(Etale.sheafExtendScalars (algebraMap R S) X)).map
      ((derivedComparisonAdjunction (ModuleCat.{u + 1} R) X).unit.app G) ≫
      (rightDerivedComparisonLowerStarExtendScalarsMap R S X).app
        ((D(ν^*(X)[ModuleCat.{u + 1} R])).obj G)) := by
    rw [rightDerivedComparisonLowerStarExtendScalarsMap, h]
    dsimp only [Functor.id_obj]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((L(Etale.sheafExtendScalars (algebraMap R S) X)).map
      ((derivedComparisonAdjunction (ModuleCat.{u + 1} R) X).unit.app G)) _

end ComparisonLowerStar

section LowerStar

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y)

open TwoSquare in
/-- **The base change maps of `Ψ` along `Rg_*` are compatible with the comparison pullbacks.**
Write `μ : ν^* Rg_* ⟶ Rg_* ν^*` for the mate of the commutation `ν^* ⋙ Lg^* ≅ Lg^* ⋙ ν^*` under the
adjunctions `Lg^* ⊣ Rg_*`. Then the pro-étale base change map `Ψ (Rg_* ν^* N) ⟶ Rg_*(Ψ ν^* N)`
and the comparison pullback of the étale one `Ψ (Rg_* N) ⟶ Rg_*(Ψ N)` agree through `μ` and the
commutations `Ψ ν^* ≅ ν^* Ψ`. -/
theorem rightDerivedLowerStarExtendScalarsMap_comparison
    (N : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    (L(sheafExtendScalars (algebraMap R S) Y)).map
        ((mateEquiv (Etale.derivedUpperStarLowerStarAdjunction _ g)
          (derivedUpperStarLowerStarAdjunction _ g)
          (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} R) g).hom).app N) ≫
      (rightDerivedLowerStarExtendScalarsMap R S g).app ((D(ν^*(Z)[ModuleCat.{u + 1} R])).obj N) ≫
      (R(ProEtale.lowerStar (ModuleCat.{u + 1} S) g)).map
        ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Z).inv.app N) =
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).inv.app
        ((R(Etale.lowerStar (ModuleCat.{u + 1} R) g)).obj N) ≫
      (D(ν^*(Y)[ModuleCat.{u + 1} S])).map
        ((Etale.rightDerivedLowerStarExtendScalarsMap (algebraMap R S) g).app N) ≫
      (mateEquiv (Etale.derivedUpperStarLowerStarAdjunction _ g)
          (derivedUpperStarLowerStarAdjunction _ g)
          (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} S) g).hom).app
        ((L(Etale.sheafExtendScalars (algebraMap R S) Z)).obj N) := by
  have key : (((TwoSquare.mk _ _ _ _
      (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} R) g).hom) ≫ₕ
      (TwoSquare.mk _ _ _ _ (leftDerivedUpperStarExtendScalarsIso R S g).hom)).whiskerTop
        (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).hom).whiskerBottom (𝟙 _) =
      (((TwoSquare.mk _ _ _ _
        (Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S) g).hom) ≫ₕ
        (TwoSquare.mk _ _ _ _
          (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} S) g).hom)).whiskerTop
        (𝟙 _)).whiskerBottom
          (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Z).hom := by
    ext K
    simpa using leftDerivedUpperStarExtendScalarsIso_comparisonUpperStar R S g K
  have h := congrArg (mateEquiv (Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g)
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} S) g)) key
  rw [mateEquiv_whiskerTop_whiskerBottom, mateEquiv_whiskerTop_whiskerBottom,
    mateEquiv_vcomp _ (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g),
    mateEquiv_vcomp _ (Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} S) g)] at h
  have h' := NatTrans.congr_app h N
  simp only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
    NatTrans.id_app, Functor.comp_obj, Category.id_comp, Category.assoc] at h'
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h'
  rw [← cancel_epi ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).hom.app _),
    Iso.hom_inv_id_app_assoc, rightDerivedLowerStarExtendScalarsMap,
    Etale.rightDerivedLowerStarExtendScalarsMap]
  erw [reassoc_of% h']
  rw [← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The base change maps of `Ψ` along `Rg_*` correspond through `ν^*`.** For `g` quasi-compact
and quasi-separated and `N ∈ D⁺(Z_ét, R)` with `Ψ N` bounded below, the pro-étale base change map
`Ψ (Rg_* ν^* N) ⟶ Rg_*(Ψ ν^* N)` is, through the comparisons `Rg_* ν^* ≅ ν^* Rg_*` and
`Ψ ν^* ≅ ν^* Ψ`, the comparison pullback of the étale base change map `Ψ (Rg_* N) ⟶ Rg_*(Ψ N)`. -/
theorem rightDerivedLowerStarExtendScalarsMap_app_comparison [QuasiCompact g] [QuasiSeparated g]
    (N : DerivedCategory.Plus (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} R)))
    (hN : DerivedCategory.TStructure.t.plus
      ((L(Etale.sheafExtendScalars (algebraMap R S) Z)).obj N.obj)) :
    (rightDerivedLowerStarExtendScalarsMap R S g).app ((D(ν^*(Z)[ModuleCat.{u + 1} R])).obj N.obj) ≫
      (R(ProEtale.lowerStar (ModuleCat.{u + 1} S) g)).map
        ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Z).inv.app N.obj) ≫
      (rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} S) g).hom.app ⟨_, hN⟩ =
    (L(sheafExtendScalars (algebraMap R S) Y)).map
        ((rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} R) g).hom.app N) ≫
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).inv.app
        ((R(Etale.lowerStar (ModuleCat.{u + 1} R) g)).obj N.obj) ≫
      (D(ν^*(Y)[ModuleCat.{u + 1} S])).map
        ((Etale.rightDerivedLowerStarExtendScalarsMap (algebraMap R S) g).app N.obj) := by
  have h := rightDerivedLowerStarExtendScalarsMap_comparison R S g N.obj
  rw [← rightDerivedLowerStarComparisonIso_inv_app R g N,
    ← rightDerivedLowerStarComparisonIso_inv_app S g ⟨_, hN⟩] at h
  rw [← cancel_epi ((L(sheafExtendScalars (algebraMap R S) Y)).map
      ((rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} R) g).inv.app N)), reassoc_of% h,
    Iso.inv_hom_id_app, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end LowerStar

section OpenImmersion

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

set_option maxHeartbeats 400000 in
-- Simplifying the pasted squares at `K` unifies composites whose objects only agree up to
-- unfolding `Functor.comp`, which needs more than the default number of heartbeats.
open TwoSquare in
/-- **The commutations of `Ψ` with the extensions by zero are compatible with the comparison
pullbacks.** The pro-étale commutation `Ψ (j_! ν^* K) ≅ j_!(Ψ ν^* K)` and the comparison pullback of
the étale commutation `Ψ (j_! K) ≅ j_!(Ψ K)` agree through the commutations `ν^* j_! ≅ j_! ν^*` and
`Ψ ν^* ≅ ν^* Ψ`. -/
theorem openImmersionLowerShriekExtendScalarsIso_comparison
    (K : DerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} R))) :
    (openImmersionLowerShriekExtendScalarsIso R S j).hom.app
        ((D(ν^*(U)[ModuleCat.{u + 1} R])).obj K) ≫
      (D(ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1} S) j)).map
        ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S U).inv.app K) ≫
      (Functor.mapDerivedCategorySquareIso
        (openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} S) j).symm).hom.app
          ((L(Etale.sheafExtendScalars (algebraMap R S) U)).obj K) =
    (L(sheafExtendScalars (algebraMap R S) X)).map
        ((Functor.mapDerivedCategorySquareIso
          (openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} R) j).symm).hom.app
            K) ≫
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).inv.app
        ((D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} R) j)).obj K) ≫
      (D(ν^*(X)[ModuleCat.{u + 1} S])).map
        (inv ((Etale.openImmersionLowerShriekExtendScalarsMap R S j).app K)) := by
  set adj₁ := Etale.openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} R) j
  set adj₂ := Etale.openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} S) j
  set adj₃ := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} R) j
  set adj₄ := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} S) j
  have he : mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _
      (Etale.openImmersionLowerShriekExtendScalarsMap R S j)) =
      (Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S) j).inv :=
    (mateEquiv _ _).apply_symm_apply _
  have key : (TwoSquare.whiskerTop
      ((TwoSquare.mk _ _ _ _ (Etale.openImmersionLowerShriekExtendScalarsMap R S j)) ≫ₕ
        (TwoSquare.mk _ _ _ _ (Functor.mapDerivedCategorySquareIso
          (openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} S) j).symm).hom))
        (𝟙 _)).whiskerBottom (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom =
      (((TwoSquare.mk _ _ _ _ (Functor.mapDerivedCategorySquareIso
        (openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} R) j).symm).hom) ≫ₕ
      (TwoSquare.mk _ _ _ _ (openImmersionLowerShriekExtendScalarsIso R S j).inv)).whiskerTop
        (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S U).hom).whiskerBottom
        (𝟙 _) := by
    apply (mateEquiv adj₁ adj₄).injective
    rw [mateEquiv_whiskerTop_whiskerBottom, mateEquiv_whiskerTop_whiskerBottom,
      mateEquiv_vcomp _ adj₂, mateEquiv_vcomp _ adj₃, he,
      mateEquiv_openImmersionLowerShriekExtendScalarsIso_inv,
      mateEquiv_mapDerivedCategorySquareIso_openImmersionLowerShriekComparisonUpperStarIso,
      mateEquiv_mapDerivedCategorySquareIso_openImmersionLowerShriekComparisonUpperStarIso]
    ext K
    have hc := leftDerivedUpperStarExtendScalarsIso_comparisonUpperStar R S j K
    simp only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
      NatTrans.id_app, Functor.comp_obj, Category.id_comp, Category.assoc]
    erw [CategoryTheory.Functor.map_id]
    rw [Category.comp_id, ← cancel_epi ((derivedComparisonUpperStarUpperStarIso
      (ModuleCat.{u + 1} S) j).hom.app _ ≫ (D(ν^*(U)[ModuleCat.{u + 1} S])).map
        ((Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso (algebraMap R S) j).hom.app K)),
      Category.assoc]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [Iso.hom_inv_id_app_assoc, ← reassoc_of% hc]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have hK := NatTrans.congr_app key K
  simp only [TwoSquare.whiskerBottom_app, TwoSquare.whiskerTop_app, TwoSquare.hComp_app,
    NatTrans.id_app, Functor.comp_obj, Category.comp_id] at hK
  dsimp only [TwoSquare.mk] at hK
  rw [← cancel_mono ((D(ν^*(X)[ModuleCat.{u + 1} S])).map
      ((Etale.openImmersionLowerShriekExtendScalarsMap R S j).app K) ≫
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom.app _)]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc] at hK
  simp only [Category.assoc]
  rw [hK]
  simp only [← Functor.map_comp_assoc, IsIso.inv_hom_id, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
  exact (Category.comp_id _).symm

end OpenImmersion

/-- A diagram chase used to assemble
`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekExtendScalarsMap_app_comparison`. -/
private lemma assemble_aux {C : Type*} [Category C] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : C}
    {b : X₁ ⟶ X₂} {r₁ : X₂ ⟶ X₃} {r₂ : X₃ ⟶ X₄} {r₃ : X₄ ⟶ X₅} {k : X₅ ⟶ X₆} {s : X₁ ⟶ X₇}
    {b' : X₇ ⟶ X₃} {k' : X₄ ⟶ X₈} {t : X₈ ⟶ X₆} {s₂ : X₇ ⟶ X₉} {d : X₉ ⟶ X₁₀}
    {e : X₁₀ ⟶ X₈} {s' : X₁ ⟶ X₉} {v : X₁₀ ⟶ X₆} (hb : s ≫ b' = b ≫ r₁) (hk : r₃ ≫ k = k' ≫ t)
    (h : b' ≫ r₂ ≫ k' = s₂ ≫ d ≫ e) (hs : s' = s ≫ s₂) (hv : v = e ≫ t) :
    b ≫ (r₁ ≫ r₂ ≫ r₃) ≫ k = s' ≫ d ≫ v := by
  simp only [hs, hv, Category.assoc]
  rw [hk, ← reassoc_of% hb, reassoc_of% h]

/-- A reassociation used to assemble
`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekExtendScalarsMap_app_comparison`. -/
private lemma assemble_aux₂ {C : Type*} [Category C] {X₁ X₂ X₃ X₄ X₅ X₆ : C} {b : X₁ ⟶ X₂}
    {p₁ : X₂ ⟶ X₃} {p₂ : X₃ ⟶ X₄} {p₃ : X₄ ⟶ X₅} {k : X₅ ⟶ X₆} {p : X₂ ⟶ X₅} {r : X₁ ⟶ X₆}
    (hp : p = p₁ ≫ p₂ ≫ p₃) (h : b ≫ p ≫ k = r) : (b ≫ p₁) ≫ p₂ ≫ p₃ ≫ k = r := by
  simp only [← h, hp, Category.assoc]

section LowerShriek

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]

set_option hygiene false in
/-- The chosen compactification of `f`. -/
local notation "c" => HasCompactification.compactification f

/-- **The pro-étale and étale base change maps of `Ψ` along `Rf_!` agree.** For `M ∈ D⁺(X_ét, R)`
with `Ψ M` bounded below, the pro-étale base change map `Ψ (Rf_! ν^* M) ⟶ Rf_!(Ψ ν^* M)` is, through
the compact-support comparisons and the commutation `Ψ ν^* ≅ ν^* Ψ`, the comparison pullback of the
étale base change map `Ψ (Rf_! M) ⟶ Rf_!(Ψ M)`. -/
theorem rightDerivedLowerShriekExtendScalarsMap_app_comparison
    (M : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)))
    (hM : DerivedCategory.TStructure.t.plus
      ((L(Etale.sheafExtendScalars (algebraMap R S) X)).obj M.obj)) :
    (rightDerivedLowerShriekExtendScalarsMap R S f).app
        ((D(ν^*(X)[ModuleCat.{u + 1} R])).obj M.obj) ≫
      (R(f)_![ModuleCat.{u + 1} S]).map
        ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).inv.app M.obj) ≫
      (rightDerivedLowerShriekComparisonIso (ModuleCat.{u + 1} S) f).hom.app ⟨_, hM⟩ =
    (L(sheafExtendScalars (algebraMap R S) Y)).map
        ((rightDerivedLowerShriekComparisonIso (ModuleCat.{u + 1} R) f).hom.app M) ≫
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).inv.app
        ((Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} R) f).obj M.obj) ≫
      (D(ν^*(Y)[ModuleCat.{u + 1} S])).map
        ((Etale.rightDerivedLowerShriekExtendScalarsMap R S f).app M.obj) := by
  have := (HasCompactification.compactification f).isProper
  have hκ (Λ : Type (u + 1)) [CommRing Λ]
      (N : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
      (rightDerivedLowerShriekComparisonIso (ModuleCat.{u + 1} Λ) f).hom.app N =
        (R(ProEtale.lowerStar (ModuleCat.{u + 1} Λ) (HasCompactification.compactification f).g)).map
          ((Functor.mapDerivedCategorySquareIso (openImmersionLowerShriekComparisonUpperStarIso
            (ModuleCat.{u + 1} Λ) (HasCompactification.compactification f).i).symm).hom.app N.obj) ≫
        (rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} Λ)
          (HasCompactification.compactification f).g).hom.app
          ((D+(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ)
            (HasCompactification.compactification f).i)).obj N) := by
    have h₁ : (Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification f).i).mapDerivedCategoryPlusCompatibility.hom.app N =
        𝟙 _ := rfl
    have h₂ : (Etale.openImmersionLowerShriek (ModuleCat.{u + 1} Λ)
        (HasCompactification.compactification f).i).mapDerivedCategoryPlusCompatibility.inv.app N =
        𝟙 _ := rfl
    simp only [Functor.mapDerivedCategorySquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.map_comp]
    simp only [Functor.comp_obj, ObjectProperty.ι_obj, rightDerivedLowerShriekComparisonIso,
      rightDerivedLowerShriekOfCompactificationComparisonIso, Functor.isoWhiskerRight_trans,
      Iso.trans_assoc, Functor.isoWhiskerLeft_trans, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
      Iso.symm_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.associator_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app, h₂,
      Functor.comp_map, CategoryTheory.Functor.map_id, h₁, Category.comp_id, Category.id_comp,
      Category.assoc]
    exact Category.id_comp _
  -- the commutation of `Ψ` with the extension by zero, moved inside `Rg_*`
  have hΨN : DerivedCategory.TStructure.t.plus
      ((L(Etale.sheafExtendScalars (algebraMap R S) (HasCompactification.compactification f).Z)).obj
        ((D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} R)
          (HasCompactification.compactification f).i)).obj M.obj)) :=
    DerivedCategory.TStructure.t.plus.prop_of_iso
      (asIso ((Etale.openImmersionLowerShriekExtendScalarsMap R S
        (HasCompactification.compactification f).i).app M.obj))
      ((D+(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} S)
        (HasCompactification.compactification f).i)).obj ⟨_, hM⟩).property
  have hI := openImmersionLowerShriekExtendScalarsIso_comparison R S
    (HasCompactification.compactification f).i M.obj
  have hG := rightDerivedLowerStarExtendScalarsMap_app_comparison R S
    (HasCompactification.compactification f).g
    ((D+(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} R)
      (HasCompactification.compactification f).i)).obj M) hΨN
  have key : (rightDerivedLowerStarExtendScalarsMap R S (c).g).app
        ((D(ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1} R) (c).i)).obj
          ((D(ν^*(X)[ModuleCat.{u + 1} R])).obj M.obj)) ≫
      (R(ProEtale.lowerStar (ModuleCat.{u + 1} S) (c).g)).map
        ((openImmersionLowerShriekExtendScalarsIso R S (c).i).hom.app
            ((D(ν^*(X)[ModuleCat.{u + 1} R])).obj M.obj) ≫
          (D(ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1} S) (c).i)).map
            ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).inv.app M.obj) ≫
          (Functor.mapDerivedCategorySquareIso
            (openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} S)
              (c).i).symm).hom.app
              ((L(Etale.sheafExtendScalars (algebraMap R S) X)).obj M.obj)) ≫
      (rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} S) (c).g).hom.app
        ((D+(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} S) (c).i)).obj ⟨_, hM⟩) =
    (L(sheafExtendScalars (algebraMap R S) Y)).map
        ((R(ProEtale.lowerStar (ModuleCat.{u + 1} R) (c).g)).map
            ((Functor.mapDerivedCategorySquareIso
              (openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} R)
                (c).i).symm).hom.app
                M.obj) ≫
          (rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} R) (c).g).hom.app
            ((D+(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} R) (c).i)).obj M)) ≫
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).inv.app
        ((R(Etale.lowerStar (ModuleCat.{u + 1} R) (c).g)).obj
          ((D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} R) (c).i)).obj M.obj)) ≫
      (D(ν^*(Y)[ModuleCat.{u + 1} S])).map
        ((Etale.rightDerivedLowerStarExtendScalarsMap (algebraMap R S) (c).g).app
            ((D(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} R) (c).i)).obj M.obj) ≫
          (R(Etale.lowerStar (ModuleCat.{u + 1} S) (c).g)).map
            (inv ((Etale.openImmersionLowerShriekExtendScalarsMap R S (c).i).app M.obj))) := by
    have nb := (rightDerivedLowerStarExtendScalarsMap R S (c).g).naturality
      ((Functor.mapDerivedCategorySquareIso
        (openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} R)
          (c).i).symm).hom.app
          M.obj)
    have hiso : IsIso ((Etale.openImmersionLowerShriekExtendScalarsMap R S (c).i).app M.obj) :=
      inferInstance
    have nκ : (R(ProEtale.lowerStar (ModuleCat.{u + 1} S) (c).g)).map
          ((D(ν^*((c).Z)[ModuleCat.{u + 1} S])).map
            (inv ((Etale.openImmersionLowerShriekExtendScalarsMap R S (c).i).app M.obj))) ≫
        (rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} S) (c).g).hom.app
          ((D+(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} S) (c).i)).obj ⟨_, hM⟩) =
        (rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} S) (c).g).hom.app ⟨_, hΨN⟩ ≫
        (D(ν^*(Y)[ModuleCat.{u + 1} S])).map ((R(Etale.lowerStar (ModuleCat.{u + 1} S) (c).g)).map
            (inv ((Etale.openImmersionLowerShriekExtendScalarsMap R S (c).i).app M.obj))) :=
      (rightDerivedLowerStarComparisonIso (ModuleCat.{u + 1} S) (c).g).hom.naturality
        (X := ⟨_, hΨN⟩)
        (Y := (D+(Etale.openImmersionLowerShriek (ModuleCat.{u + 1} S) (c).i)).obj ⟨_, hM⟩)
        (ObjectProperty.homMk (@inv _ _ _ _
          ((Etale.openImmersionLowerShriekExtendScalarsMap R S (c).i).app M.obj) hiso))
    simp only [Functor.comp_map] at nb
    rw [hI, Functor.map_comp, Functor.map_comp]
    exact assemble_aux nb nκ hG (Functor.map_comp _ _ _) (Functor.map_comp _ _ _)
  rw [hκ S, hκ R, rightDerivedLowerShriekExtendScalarsMap,
    rightDerivedLowerShriekOfCompactificationExtendScalarsMap_app,
    Etale.rightDerivedLowerShriekExtendScalarsMap_app]
  exact assemble_aux₂ ((Functor.map_comp _ _ _).trans (congrArg _ (Functor.map_comp _ _ _))) key

end LowerShriek

end AlgebraicGeometry.ProEtale
