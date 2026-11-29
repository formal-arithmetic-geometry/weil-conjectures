/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Conjugate
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsProjection
public import WeilConjectures.SixFunctors.ProEtale.Comparison.Monoidal
public import WeilConjectures.SixFunctors.ProEtale.ScalarExtension
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.Projection
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.TensorSheafComparison

/-!
# Extension of scalars, the projection map and the comparison pullback

Let `S` be an algebra over a commutative ring `R` and `X` a scheme. The comparison pullback
`ν^* : Sh(X_ét) ⥤ Sh(X_proét)` commutes with extension of scalars,
`ν^* (S ⊗_R F) ≅ S ⊗_R ν^* F`, monoidally, and its mate `ν^* (res M) ⟶ res (ν^* M)` for the
adjunctions between extension and restriction of scalars is an isomorphism. In particular
`ν^*` carries the sheaf `S_X` of `R`-modules underlying the unit sheaf of `S`-modules on `X_ét`
to the corresponding sheaf on `X_proét`.

The projection maps `K ⊗ S_X ⟶ res (S ⊗_R K)` of the étale and pro-étale sites are compatible
with `ν^*`, and so are their transposes `S ⊗_R (K ⊗ S_X) ⟶ S ⊗_R K`.

## Main definitions and results

- `AlgebraicGeometry.ProEtale.sheafExtendScalarsCompComparisonUpperStarIso`: the isomorphism
  `ν^* (S ⊗_R F) ≅ S ⊗_R ν^* F`, monoidal by
  `AlgebraicGeometry.ProEtale.isMonoidal_sheafExtendScalarsCompComparisonUpperStarIso_hom`.
- `AlgebraicGeometry.ProEtale.comparisonUpperStarRestrictScalarsMap`: the base change map
  `ν^* (res M) ⟶ res (ν^* M)`, an isomorphism.
- `AlgebraicGeometry.ProEtale.comparisonUpperStarSheafRestrictScalarsUnitMap`: the isomorphism
  `ν^* S_X ⟶ S_X`.
- `AlgebraicGeometry.ProEtale.sheafExtendScalarsProjection_comparisonUpperStar`: the
  compatibility of the projection maps with `ν^*`.
- `AlgebraicGeometry.ProEtale.sheafExtendScalarsProjectionTranspose_comparisonUpperStar`: the
  compatibility of the transposed projection maps with `ν^*`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace AlgebraicGeometry.ProEtale

open Scheme

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

-- `GrothendieckTopology.W.monoidal` gives the monoidality of `W` directly; the instance going
-- through enough points of the site is tried first and makes the search time out.
attribute [-instance] instIsMonoidalFunctorOppositeWOfHasSheafComposeForgetOfHasEnoughPoints

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S] (X : Scheme.{u})

/-- Extension of scalars commutes with the comparison pullback: `ν^*(S ⊗_R F) ≅ S ⊗_R ν^* F`,
the conjugate of the identification `ν_* ⋙ res ≅ res ⋙ ν_*`. This is
`AlgebraicGeometry.ProEtale.etaleSheafExtendScalarsCompComparisonUpperStarIso`, stated with the
extension of scalars `AlgebraicGeometry.Etale.sheafExtendScalars` of étale sheaves. -/
noncomputable def sheafExtendScalarsCompComparisonUpperStarIso :
    Etale.sheafExtendScalars (algebraMap R S) X ⋙ ν^*(X)[ModuleCat.{u + 1} S] ≅
      ν^*(X)[ModuleCat.{u + 1} R] ⋙ sheafExtendScalars (algebraMap R S) X :=
  (conjugateIsoEquiv
    ((comparisonAdjunction _ X).comp (sheafExtendScalarsAdjunction (algebraMap R S) X))
    ((Etale.sheafExtendScalarsAdjunction (algebraMap R S) X).comp
      (comparisonAdjunction _ X))).symm
    (comparisonLowerStarCompSheafComposeRestrictScalarsIso (algebraMap R S) X).symm

/-- The isomorphism `ν^* (S ⊗_R F) ≅ S ⊗_R ν^* F` is monoidal, being the conjugate of the
monoidal identification `ν_* ⋙ res ≅ res ⋙ ν_*`. -/
instance isMonoidal_sheafExtendScalarsCompComparisonUpperStarIso_hom :
    NatTrans.IsMonoidal (sheafExtendScalarsCompComparisonUpperStarIso R S X).hom := by
  have : NatTrans.IsMonoidal
      (comparisonLowerStarCompSheafComposeRestrictScalarsIso (algebraMap R S) X).hom :=
    Functor.isMonoidal_sheafPushforwardContinuousCompSheafComposeIso_hom
      X.toProEt X.smallEtaleTopology (Scheme.ProEt.topology X)
      (ModuleCat.restrictScalars.{u + 1} (algebraMap R S))
  have : NatTrans.IsMonoidal
      (comparisonLowerStarCompSheafComposeRestrictScalarsIso (algebraMap R S) X).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (comparisonLowerStarCompSheafComposeRestrictScalarsIso (algebraMap R S) X).inv)
  unfold sheafExtendScalarsCompComparisonUpperStarIso
  exact isMonoidal_conjugateEquiv_symm _ _ _

/-- The base change map `ν^* (res M) ⟶ res (ν^* M)` of restriction of scalars along the
comparison pullback: the mate of the commutation `ν^* (S ⊗_R -) ≅ S ⊗_R ν^*`. -/
noncomputable def comparisonUpperStarRestrictScalarsMap :
    sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{u + 1} (algebraMap R S)) ⋙
        ν^*(X)[ModuleCat.{u + 1} R] ⟶
      ν^*(X)[ModuleCat.{u + 1} S] ⋙
        sheafCompose (ProEt.topology X) (ModuleCat.restrictScalars.{u + 1} (algebraMap R S)) :=
  mateEquiv (Etale.sheafExtendScalarsAdjunction (algebraMap R S) X)
    (sheafExtendScalarsAdjunction (algebraMap R S) X)
    (sheafExtendScalarsCompComparisonUpperStarIso R S X).inv

/-- Coextension of scalars commutes with the comparison restriction `ν_*`, both being computed
objectwise. -/
noncomputable def comparisonLowerStarCompSheafComposeCoextendScalarsIso :
    ν_*(X)[ModuleCat.{u + 1} R] ⋙
        sheafCompose X.smallEtaleTopology
          (ModuleCat.coextendScalars.{u + 1, u + 1, u + 1} (algebraMap R S)) ≅
      sheafCompose (ProEt.topology X)
          (ModuleCat.coextendScalars.{u + 1, u + 1, u + 1} (algebraMap R S)) ⋙
        ν_*(X)[ModuleCat.{u + 1} S] :=
  Iso.refl _

/-- The mate of the identification `coext ∘ ν_* = ν_* ∘ coext` along the adjunctions
`res ⊣ coext` is the identification `ν_* ∘ res = res ∘ ν_*`. -/
lemma mateEquiv_symm_comparisonLowerStarCompSheafComposeCoextendScalarsIso :
    (mateEquiv (Sheaf.restrictCoextendScalarsAdj (ProEt.topology X) (algebraMap R S))
      (Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology (algebraMap R S))).symm
        (TwoSquare.mk _ _ _ _ (comparisonLowerStarCompSheafComposeCoextendScalarsIso R S X).inv) =
      TwoSquare.mk _ _ _ _
        (comparisonLowerStarCompSheafComposeRestrictScalarsIso (algebraMap R S) X).hom := by
  ext G U : 5
  simp only [Functor.comp_obj, mateEquiv_symm_apply, NatTrans.comp_app, Functor.id_obj,
    Functor.leftUnitor_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.associator_inv_app, Functor.associator_hom_app, CategoryTheory.Functor.map_id,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Category.comp_id, Category.id_comp,
    ObjectProperty.FullSubcategory.comp_hom, sheafCompose_map_hom,
    Sheaf.restrictCoextendScalarsAdj_counit_app_hom_app,
    comparisonLowerStarCompSheafComposeCoextendScalarsIso,
    comparisonLowerStarCompSheafComposeRestrictScalarsIso, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app]
  erw [Sheaf.restrictCoextendScalarsAdj_unit_app_hom_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact (ModuleCat.restrictCoextendScalarsAdj.{u + 1} (algebraMap R S)).left_triangle_components _

/-- The comparison pullback commutes with restriction of scalars: the base change map
`ν^* (res M) ⟶ res (ν^* M)` is an isomorphism. -/
instance isIso_comparisonUpperStarRestrictScalarsMap :
    IsIso (comparisonUpperStarRestrictScalarsMap R S X) := by
  have hA : (mateEquiv (comparisonAdjunction (ModuleCat.{u + 1} S) X)
      (comparisonAdjunction (ModuleCat.{u + 1} R) X)
        (comparisonUpperStarRestrictScalarsMap R S X)) =
      conjugateEquiv ((Etale.sheafExtendScalarsAdjunction (algebraMap R S) X).comp
          (comparisonAdjunction (ModuleCat.{u + 1} S) X))
        ((comparisonAdjunction (ModuleCat.{u + 1} R) X).comp
          (sheafExtendScalarsAdjunction (algebraMap R S) X))
        (sheafExtendScalarsCompComparisonUpperStarIso R S X).inv :=
    iterated_mateEquiv_conjugateEquiv _ _ _ _ _
  rw [sheafExtendScalarsCompComparisonUpperStarIso, conjugateIsoEquiv_symm_apply_inv,
    Equiv.apply_symm_apply] at hA
  have h := iterated_mateEquiv_conjugateEquiv_symm
    (comparisonAdjunction (ModuleCat.{u + 1} S) X)
    (comparisonAdjunction (ModuleCat.{u + 1} R) X)
    (Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology (algebraMap R S))
    (Sheaf.restrictCoextendScalarsAdj (ProEt.topology X) (algebraMap R S))
    (TwoSquare.mk _ _ _ _ (comparisonLowerStarCompSheafComposeCoextendScalarsIso R S X).inv)
  rw [mateEquiv_symm_comparisonLowerStarCompSheafComposeCoextendScalarsIso] at h
  have h' : comparisonUpperStarRestrictScalarsMap R S X =
      (mateEquiv (comparisonAdjunction (ModuleCat.{u + 1} S) X)
        (comparisonAdjunction (ModuleCat.{u + 1} R) X)).symm
        (TwoSquare.mk _ _ _ _
          (comparisonLowerStarCompSheafComposeRestrictScalarsIso (algebraMap R S) X).hom) :=
    (Equiv.eq_symm_apply _).2 hA
  rw [h', h]
  have : IsIso ((conjugateEquiv
      ((comparisonAdjunction (ModuleCat.{u + 1} S) X).comp
        (Sheaf.restrictCoextendScalarsAdj (ProEt.topology X) (algebraMap R S)))
      ((Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology (algebraMap R S)).comp
        (comparisonAdjunction (ModuleCat.{u + 1} R) X))).symm
      (comparisonLowerStarCompSheafComposeCoextendScalarsIso R S X).inv) := inferInstance
  exact this

/-- The isomorphism `ν^* S_X ⟶ S_X` between the comparison pullback of the étale sheaf `S_X` of
`R`-modules underlying the unit sheaf of `S`-modules and its pro-étale counterpart: the base
change map `ν^* (res 𝟙_) ⟶ res (ν^* 𝟙_)` followed by the unit comparison of `ν^*`. -/
noncomputable def comparisonUpperStarSheafRestrictScalarsUnitMap :
    (ν^*(X)[ModuleCat.{u + 1} R]).obj (Etale.sheafRestrictScalarsUnit R S X) ⟶
      sheafRestrictScalarsUnit R S X :=
  (comparisonUpperStarRestrictScalarsMap R S X).app (𝟙_ _) ≫
    (sheafCompose (ProEt.topology X) (ModuleCat.restrictScalars.{u + 1} (algebraMap R S))).map
      (η ν^*(X)[ModuleCat.{u + 1} S])

instance isIso_comparisonUpperStarSheafRestrictScalarsUnitMap :
    IsIso (comparisonUpperStarSheafRestrictScalarsUnitMap R S X) := by
  dsimp only [comparisonUpperStarSheafRestrictScalarsUnitMap]
  infer_instance

/-- **The projection maps are compatible with the comparison pullback**: for a sheaf `P` of
`R`-modules on `X_ét`, the square
```
ν^* (P ⊗ S_X) ──ν^* π──▶ ν^* res (S ⊗_R P) ──▶ res ν^* (S ⊗_R P) ──▶ res (S ⊗_R ν^* P)
      │                                                                     ‖
      δ                                                                     ‖
      ▼                                                                     ‖
ν^* P ⊗ ν^* S_X ──────▶ ν^* P ⊗ S_X ──────────────π──────────────▶ res (S ⊗_R ν^* P)
```
commutes. -/
lemma sheafExtendScalarsProjection_comparisonUpperStar
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)) :
    (ν^*(X)[ModuleCat.{u + 1} R]).map ((Etale.sheafExtendScalarsProjection R S X).app P) ≫
        (comparisonUpperStarRestrictScalarsMap R S X).app
          ((Etale.sheafExtendScalars (algebraMap R S) X).obj P) ≫
        (sheafCompose (ProEt.topology X) (ModuleCat.restrictScalars.{u + 1} (algebraMap R S))).map
          ((sheafExtendScalarsCompComparisonUpperStarIso R S X).hom.app P) =
      δ ν^*(X)[ModuleCat.{u + 1} R] P (Etale.sheafRestrictScalarsUnit R S X) ≫
        (_ ◁ comparisonUpperStarSheafRestrictScalarsUnitMap R S X) ≫
        (sheafExtendScalarsProjection R S X).app ((ν^*(X)[ModuleCat.{u + 1} R]).obj P) :=
  (Etale.sheafExtendScalarsAdjunction (algebraMap R S) X).map_unitProjection_comp_mateEquiv
    (sheafExtendScalarsAdjunction (algebraMap R S) X)
    (sheafExtendScalarsCompComparisonUpperStarIso R S X)
    (NatTrans.IsMonoidal.δ_comp_tensorHom _) P

/-- The comparison `ν^*(P ⊗ S_X) ⟶ ν^* P ⊗ S_X` from étale to pro-étale sheaves: the comonoidal
structure of the comparison pullback followed by the isomorphism `ν^* S_X ⟶ S_X` of
`AlgebraicGeometry.ProEtale.comparisonUpperStarSheafRestrictScalarsUnitMap`. -/
noncomputable abbrev tensorRestrictScalarsUnitComparisonUpperStarMap :
    tensorRight (Etale.sheafRestrictScalarsUnit R S X) ⋙ ν^*(X)[ModuleCat.{u + 1} R] ⟶
      ν^*(X)[ModuleCat.{u + 1} R] ⋙ tensorRight (sheafRestrictScalarsUnit R S X) :=
  tensorRightComparisonUpperStarMap (comparisonUpperStarSheafRestrictScalarsUnitMap R S X)

/-- The transposes `S ⊗_R (P ⊗ S_X) ⟶ S ⊗_R P` of the projection maps are compatible with the
comparison pullback: the square
```
ν^* (S ⊗_R (P ⊗ S_X)) ──ν^* π♯──▶ ν^* (S ⊗_R P)
        │ ≅                              │ ≅
        ▼                                ▼
S ⊗_R ν^* (P ⊗ S_X) ──▶ S ⊗_R (ν^* P ⊗ S_X) ──π♯──▶ S ⊗_R ν^* P
```
commutes. -/
lemma sheafExtendScalarsProjectionTranspose_comparisonUpperStar
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)) :
    (ν^*(X)[ModuleCat.{u + 1} S]).map
        ((Etale.sheafExtendScalarsProjectionTranspose R S X).app P) ≫
      (sheafExtendScalarsCompComparisonUpperStarIso R S X).hom.app P =
    (sheafExtendScalarsCompComparisonUpperStarIso R S X).hom.app
        (P ⊗ Etale.sheafRestrictScalarsUnit R S X) ≫
      (sheafExtendScalars (algebraMap R S) X).map
        ((tensorRestrictScalarsUnitComparisonUpperStarMap R S X).app P) ≫
      (sheafExtendScalarsProjectionTranspose R S X).app
        ((ν^*(X)[ModuleCat.{u + 1} R]).obj P) := by
  have h₀ : (tensorRestrictScalarsUnitComparisonUpperStarMap R S X).app P ≫
      (sheafExtendScalarsProjection R S X).app ((ν^*(X)[ModuleCat.{u + 1} R]).obj P) =
      (ν^*(X)[ModuleCat.{u + 1} R]).map ((Etale.sheafExtendScalarsProjection R S X).app P) ≫
        (comparisonUpperStarRestrictScalarsMap R S X).app
          ((Etale.sheafExtendScalars (algebraMap R S) X).obj P) ≫
        (sheafCompose (ProEt.topology X) (ModuleCat.restrictScalars.{u + 1} (algebraMap R S))).map
          ((sheafExtendScalarsCompComparisonUpperStarIso R S X).hom.app P) := by
    rw [sheafExtendScalarsProjection_comparisonUpperStar]
    simp [tensorRestrictScalarsUnitComparisonUpperStarMap, tensorRightComparisonUpperStarMap]
  have hU : (sheafExtendScalars (algebraMap R S) X).map
        ((comparisonUpperStarRestrictScalarsMap R S X).app
          ((Etale.sheafExtendScalars (algebraMap R S) X).obj P)) ≫
      (sheafExtendScalarsAdjunction (algebraMap R S) X).counit.app _ =
      (sheafExtendScalarsCompComparisonUpperStarIso R S X).inv.app _ ≫
        (ν^*(X)[ModuleCat.{u + 1} S]).map
          ((Etale.sheafExtendScalarsAdjunction (algebraMap R S) X).counit.app _) :=
    mateEquiv_counit (Etale.sheafExtendScalarsAdjunction (algebraMap R S) X)
      (sheafExtendScalarsAdjunction (algebraMap R S) X)
      (sheafExtendScalarsCompComparisonUpperStarIso R S X).inv
      ((Etale.sheafExtendScalars (algebraMap R S) X).obj P)
  have hσ := (sheafExtendScalarsCompComparisonUpperStarIso R S X).hom.naturality
    ((Etale.sheafExtendScalarsProjection R S X).app P)
  dsimp at hσ
  simp only [sheafExtendScalarsProjectionTranspose,
    Etale.sheafExtendScalarsProjectionTranspose, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  rw [← Functor.map_comp_assoc, h₀]
  simp only [Functor.map_comp, Category.assoc]
  rw [Adjunction.counit_naturality, reassoc_of% hU, ← reassoc_of% hσ,
    Iso.hom_inv_id_app_assoc]

end AlgebraicGeometry.ProEtale
