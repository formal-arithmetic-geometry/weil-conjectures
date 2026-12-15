/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ConjugateCube
public import WeilConjectures.CategoryTheory.Adjunction.MateCube
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareCube
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoSymm
public import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationReduction
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientMate
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientPullback

/-!
# `Rν_*` carries the pro-étale commutation of `Ψ` with pullback to the étale one

Let `φ : Λ →+* Λ'` be a surjective morphism of rings with principal kernel, `Ψ` the derived
extensions of scalars along `φ` and `g : Z ⟶ Y` a morphism of schemes. The commutations
`θ : Ψ Lg^* ⟶ Lg^* Ψ` of the étale and pro-étale derived extensions of scalars with the derived
pullbacks (`AlgebraicGeometry.Etale.derivedExtendScalarsPullbackMap`,
`AlgebraicGeometry.ProEtale.derivedExtendScalarsPullbackMap`) are compatible with the base change
maps of `Rν_*` for `Ψ` and for `Lg^*`: the two composites
`Ψ Lg^* Rν_* K ⟶ Rν_* Lg^* Ψ K` agree
(`ProEtale.derivedExtendScalarsPullbackMap_app_comp_rightDerivedComparisonBaseChange_app`).

The base change maps of `Rν_*` are mates of commutations with `ν^*`, so this is a cube of mates
(`CategoryTheory.mateEquiv_app_cube`): it follows from the cube of the commutations of `Ψ`,
`Lg^*` and `ν^*` with each other.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {φ : Λ →+* Λ'}
  (hφ : Function.Surjective φ) {a : Λ} (ha : RingHom.ker φ = Ideal.span {a})
  {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- **`Rν_*` carries the pro-étale commutation of `Ψ` with pullback to the étale one**, given the
cube of the commutations of `Ψ`, `Lg^*` and `ν^*` with each other (`h`): the two composites
`Ψ Lg^* Rν_* K ⟶ Rν_* Lg^* Ψ K`, built from the commutations `θ` of `Ψ` with `Lg^*` and the base
change maps of `Rν_*` for `Ψ` and for `Lg^*`, agree. -/
theorem derivedExtendScalarsPullbackMap_app_comp_rightDerivedComparisonBaseChange_app_of_cube
    (h : ∀ M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)),
      D(ν^*(Z)[ModuleCat.{u + 1} Λ']).map
          ((Etale.derivedExtendScalarsPullbackMap hφ ha g).app M) ≫
        (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv.app
          ((Etale.derivedExtendScalars hφ ha Y).obj M) ≫
        (L(upperStar (ModuleCat.{u + 1} Λ') g)).map
          ((comparisonUpperStarDerivedExtendScalarsIso hφ ha Y).inv.app M) =
      (comparisonUpperStarDerivedExtendScalarsIso hφ ha Z).inv.app
          ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) g)).obj M) ≫
        (derivedExtendScalars hφ ha Z).map
          ((derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv.app M) ≫
        (derivedExtendScalarsPullbackMap hφ ha g).app (D(ν^*(Y)[ModuleCat.{u + 1} Λ]).obj M))
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} Λ))) :
    (Etale.derivedExtendScalarsPullbackMap hφ ha g).app (R(ν_*(Y)[ModuleCat.{u + 1} Λ]).obj K) ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} Λ') g)).map
          ((derivedExtendScalarsComparisonLowerStarMap hφ ha Y).app K) ≫
        (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} Λ') g).app
          ((derivedExtendScalars hφ ha Y).obj K) =
      (Etale.derivedExtendScalars hφ ha Z).map
          ((rightDerivedComparisonBaseChange (ModuleCat.{u + 1} Λ) g).app K) ≫
        (derivedExtendScalarsComparisonLowerStarMap hφ ha Z).app
          ((L(upperStar (ModuleCat.{u + 1} Λ) g)).obj K) ≫
        R(ν_*(Z)[ModuleCat.{u + 1} Λ']).map ((derivedExtendScalarsPullbackMap hφ ha g).app K) :=
  mateEquiv_app_cube (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ) Y)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ') Y)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ) Z)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ') Z)
    (TwoSquare.mk _ _ _ _ (comparisonUpperStarDerivedExtendScalarsIso hφ ha Y).inv)
    (TwoSquare.mk _ _ _ _ (comparisonUpperStarDerivedExtendScalarsIso hφ ha Z).inv)
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv
    (Etale.derivedExtendScalarsPullbackMap hφ ha g) (derivedExtendScalarsPullbackMap hφ ha g)
    h K

/-- **The cube of the commutations of `Ψ`, `Lg^*` and `ν^*`**, given the cube of the commutations
of the restrictions of scalars `Res`, `Lg^*` and `ν^*` (`h`): the commutations `θ` of `Ψ` with
`Lg^*` and `Ψ ν^* ≅ ν^* Ψ` are mates of the commutations of `Res` with `Lg^*` and with `ν^*`
under `Ψ ⊣ Res`, so this is a cube of mates (`CategoryTheory.mateEquiv_app_cube_converse`). -/
theorem map_derivedExtendScalarsPullbackMap_app_comp_derivedComparisonUpperStarUpperStarIso_of_cube
    (h : ∀ K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ')),
      (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv.app
          ((Sheaf.derivedRestrictScalars Y.smallEtaleTopology φ).obj K) ≫
        (L(upperStar (ModuleCat.{u + 1} Λ) g)).map
          ((derivedRestrictScalarsCompComparisonUpperStarIso φ Y).hom.app K) ≫
        (leftDerivedUpperStarRestrictScalarsIso φ g).hom.app
          ((D(ν^*(Y)[ModuleCat.{u + 1} Λ'])).obj K) =
      D(ν^*(Z)[ModuleCat.{u + 1} Λ]).map
          ((Etale.leftDerivedUpperStarRestrictScalarsIso φ g).hom.app K) ≫
        (derivedRestrictScalarsCompComparisonUpperStarIso φ Z).hom.app
          ((L(Etale.upperStar (ModuleCat.{u + 1} Λ') g)).obj K) ≫
        (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology Z) φ).map
          ((derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv.app K))
    (M : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    D(ν^*(Z)[ModuleCat.{u + 1} Λ']).map
        ((Etale.derivedExtendScalarsPullbackMap hφ ha g).app M) ≫
      (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv.app
        ((Etale.derivedExtendScalars hφ ha Y).obj M) ≫
      (L(upperStar (ModuleCat.{u + 1} Λ') g)).map
        ((comparisonUpperStarDerivedExtendScalarsIso hφ ha Y).inv.app M) =
    (comparisonUpperStarDerivedExtendScalarsIso hφ ha Z).inv.app
        ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) g)).obj M) ≫
      (derivedExtendScalars hφ ha Z).map
        ((derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv.app M) ≫
      (derivedExtendScalarsPullbackMap hφ ha g).app (D(ν^*(Y)[ModuleCat.{u + 1} Λ]).obj M) := by
  have hc := mateEquiv_app_cube_converse (Etale.derivedExtendScalarsAdjunction hφ ha Y)
    (derivedExtendScalarsAdjunction hφ ha Y) (Etale.derivedExtendScalarsAdjunction hφ ha Z)
    (derivedExtendScalarsAdjunction hφ ha Z)
    ((mateEquiv (Etale.derivedExtendScalarsAdjunction hφ ha Y)
      (derivedExtendScalarsAdjunction hφ ha Y)).symm
        (derivedRestrictScalarsCompComparisonUpperStarIso φ Y).hom)
    ((mateEquiv (Etale.derivedExtendScalarsAdjunction hφ ha Z)
      (derivedExtendScalarsAdjunction hφ ha Z)).symm
        (derivedRestrictScalarsCompComparisonUpperStarIso φ Z).hom)
    (Etale.derivedExtendScalarsPullbackMap hφ ha g) (derivedExtendScalarsPullbackMap hφ ha g)
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv
    (fun K ↦ by
      simp only [Etale.derivedExtendScalarsPullbackMap, derivedExtendScalarsPullbackMap,
        Equiv.apply_symm_apply]
      exact h K) M
  rw [← comparisonUpperStarDerivedExtendScalarsIso_hom_eq,
    ← comparisonUpperStarDerivedExtendScalarsIso_hom_eq] at hc
  rw [← cancel_epi ((comparisonUpperStarDerivedExtendScalarsIso hφ ha Z).hom.app
    ((L(Etale.upperStar (ModuleCat.{u + 1} Λ) g)).obj M)), Iso.hom_inv_id_app_assoc]
  dsimp only [Functor.comp_obj, Functor.comp_map] at hc ⊢
  rw [← reassoc_of% hc]
  simp only [← Functor.map_comp, Iso.hom_inv_id_app, Functor.comp_obj]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The cube of the commutations of `Res`, `Lg^*` and `ν^*`**, given the cube of the underived
commutations of the restrictions of scalars, the pullbacks and `ν^*` (`h`): all four functors are
exact, and the derived commutations are induced by the underived ones
(`CategoryTheory.Functor.mapDerivedCategorySquareIso_cube`). -/
theorem derivedComparisonUpperStarUpperStarIso_inv_app_comp_restrictScalars_of_cube
    (h : ∀ X : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ'),
      (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv.app
          ((Sheaf.restrictScalars Y.smallEtaleTopology φ).obj X) ≫
        (upperStar (ModuleCat.{u + 1} Λ) g).map
          ((restrictScalarsCompComparisonUpperStar φ Y).app X) ≫
        (upperStarRestrictScalarsIso φ g).hom.app ((ν^*(Y)[ModuleCat.{u + 1} Λ']).obj X) =
      (ν^*(Z)[ModuleCat.{u + 1} Λ]).map ((Etale.upperStarRestrictScalarsIso φ g).hom.app X) ≫
        (restrictScalarsCompComparisonUpperStar φ Z).app
          ((Etale.upperStar (ModuleCat.{u + 1} Λ') g).obj X) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology Z) φ).map
          ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv.app X))
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ'))) :
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv.app
        ((Sheaf.derivedRestrictScalars Y.smallEtaleTopology φ).obj K) ≫
      (L(upperStar (ModuleCat.{u + 1} Λ) g)).map
        ((derivedRestrictScalarsCompComparisonUpperStarIso φ Y).hom.app K) ≫
      (leftDerivedUpperStarRestrictScalarsIso φ g).hom.app
        ((D(ν^*(Y)[ModuleCat.{u + 1} Λ'])).obj K) =
    D(ν^*(Z)[ModuleCat.{u + 1} Λ]).map
        ((Etale.leftDerivedUpperStarRestrictScalarsIso φ g).hom.app K) ≫
      (derivedRestrictScalarsCompComparisonUpperStarIso φ Z).hom.app
        ((L(Etale.upperStar (ModuleCat.{u + 1} Λ') g)).obj K) ≫
      (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology Z) φ).map
        ((derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv.app K) := by
  have key := Functor.mapDerivedCategorySquareIso_cube
    (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).symm
    (asIso (restrictScalarsCompComparisonUpperStar φ Y))
    (asIso (restrictScalarsCompComparisonUpperStar φ Z))
    (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).symm
    (Etale.upperStarRestrictScalarsIso φ g) (upperStarRestrictScalarsIso φ g)
    (Iso.ext (NatTrans.ext (funext fun X ↦ by simpa using h X))) K
  simp only [Functor.mapDerivedCategorySquareIso_symm, Iso.symm_hom] at key
  have hι := (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) g).inv.naturality
    ((derivedRestrictScalarsCompComparisonUpperStarIso φ Y).hom.app K)
  have hε := (derivedRestrictScalarsCompComparisonUpperStarIso φ Z).hom.naturality
    ((Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ') g).hom.app K)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hι hε
  simp only [derivedComparisonUpperStarUpperStarIso, leftDerivedUpperStarRestrictScalarsIso_hom_app,
    Etale.leftDerivedUpperStarRestrictScalarsIso_hom_app, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Iso.symm_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc, Functor.map_comp]
  have hε' : D(ν^*(Z)[ModuleCat.{u + 1} Λ]).map
        ((Sheaf.derivedRestrictScalars Z.smallEtaleTopology φ).map
          ((Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ') g).inv.app K)) ≫
      (derivedRestrictScalarsCompComparisonUpperStarIso φ Z).hom.app
          ((L(Etale.upperStar (ModuleCat.{u + 1} Λ') g)).obj K) ≫
        (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology Z) φ).map
          (D(ν^*(Z)[ModuleCat.{u + 1} Λ']).map
            ((Etale.leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ') g).hom.app
              K)) =
      (derivedRestrictScalarsCompComparisonUpperStarIso φ Z).hom.app
        ((Etale.upperStar (ModuleCat.{u + 1} Λ') g).mapDerivedCategory.obj K) := by
    rw [← hε, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← reassoc_of% hι, Iso.inv_hom_id_app_assoc, reassoc_of% hε']
  simp only [Functor.mapDerivedCategorySquareIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, NatTrans.comp_app, Category.assoc, Functor.map_comp] at key
  congr 1
  simp only [derivedRestrictScalarsCompComparisonUpperStarIso, Functor.mapDerivedCategorySquareIso,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Functor.map_comp]
  simpa only [Category.assoc] using key =≫ (Sheaf.derivedRestrictScalars _ φ).map
    ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ') g).inv.app
      (D(ν^*(Y)[ModuleCat.{u + 1} Λ']).obj K))

/-- The conjugate of the commutation `Res ν^* ⟶ ν^* Res` of the restriction of scalars with `ν^*`,
under the composite adjunctions of `ν^* ⊣ ν_*` and `Res ⊣ Coext`, is the identity of
`Coext ν_* = ν_* Coext`. -/
lemma conjugateEquiv_restrictScalarsCompComparisonUpperStar (X : Scheme.{u}) :
    conjugateEquiv ((comparisonAdjunction (ModuleCat.{u + 1} Λ') X).comp
        (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology X) φ))
      ((Sheaf.restrictCoextendScalarsAdj X.smallEtaleTopology φ).comp
        (comparisonAdjunction (ModuleCat.{u + 1} Λ) X))
      (restrictScalarsCompComparisonUpperStar φ X) = 𝟙 _ := by
  rw [← iterated_mateEquiv_conjugateEquiv,
    mateEquiv_comparisonAdjunction_restrictScalarsCompComparisonUpperStar]
  exact mateEquiv_restrictCoextendScalarsAdj_id φ X

/-- **The cube of the commutations of `Res`, `g^*` and `ν^*`** of étale and pro-étale sheaves:
the two composites `ν^* g^* Res X ⟶ Res g^* ν^* X` agree. All six commutations are conjugate to
identities, the right adjoints `Coext`, `g_*` and `ν_*` commuting strictly
(`CategoryTheory.conjugateEquiv_cube`). -/
theorem comparisonUpperStarUpperStarIso_inv_app_comp_restrictScalars
    (X : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ')) :
    (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv.app
        ((Sheaf.restrictScalars Y.smallEtaleTopology φ).obj X) ≫
      (upperStar (ModuleCat.{u + 1} Λ) g).map
        ((restrictScalarsCompComparisonUpperStar φ Y).app X) ≫
      (upperStarRestrictScalarsIso φ g).hom.app ((ν^*(Y)[ModuleCat.{u + 1} Λ']).obj X) =
    (ν^*(Z)[ModuleCat.{u + 1} Λ]).map ((Etale.upperStarRestrictScalarsIso φ g).hom.app X) ≫
      (restrictScalarsCompComparisonUpperStar φ Z).app
        ((Etale.upperStar (ModuleCat.{u + 1} Λ') g).obj X) ≫
      (Sheaf.restrictScalars (Scheme.ProEt.topology Z) φ).map
        ((comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv.app X) := by
  refine conjugateEquiv_cube (Sheaf.restrictCoextendScalarsAdj Y.smallEtaleTopology φ)
    (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology Y) φ)
    (Sheaf.restrictCoextendScalarsAdj Z.smallEtaleTopology φ)
    (Sheaf.restrictCoextendScalarsAdj (Scheme.ProEt.topology Z) φ)
    (comparisonAdjunction (ModuleCat.{u + 1} Λ') Y) (comparisonAdjunction (ModuleCat.{u + 1} Λ) Y)
    (comparisonAdjunction (ModuleCat.{u + 1} Λ') Z) (comparisonAdjunction (ModuleCat.{u + 1} Λ) Z)
    (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g)
    (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ') g)
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
    (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv
    (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv
    (restrictScalarsCompComparisonUpperStar φ Y) (restrictScalarsCompComparisonUpperStar φ Z)
    (Etale.upperStarRestrictScalarsIso φ g).hom (upperStarRestrictScalarsIso φ g).hom
    (fun W ↦ ?_) X
  have hcB : conjugateEquiv _ _ (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g).inv =
      𝟙 _ :=
    congrArg Iso.inv ((conjugateIsoEquiv _ _).apply_symm_apply _)
  have hcA : conjugateEquiv _ _ (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ') g).inv =
      𝟙 _ :=
    congrArg Iso.inv ((conjugateIsoEquiv _ _).apply_symm_apply _)
  erw [hcB, hcA]
  rw [conjugateEquiv_restrictScalarsCompComparisonUpperStar,
    conjugateEquiv_restrictScalarsCompComparisonUpperStar,
    conjugateEquiv_upperStarRestrictScalarsIso_hom,
    Etale.conjugateEquiv_upperStarRestrictScalarsIso_hom]
  simp only [Functor.comp_obj, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]
  exact (sheafCompose Y.smallEtaleTopology (ModuleCat.coextendScalars φ)).map_id _

/-- **`Rν_*` carries the pro-étale commutation of `Ψ` with pullback to the étale one**: the two
composites `Ψ Lg^* Rν_* K ⟶ Rν_* Lg^* Ψ K`, built from the commutations `θ` of `Ψ` with `Lg^*`
(`Etale.derivedExtendScalarsPullbackMap`, `ProEtale.derivedExtendScalarsPullbackMap`) and the
base change maps of `Rν_*` for `Ψ` and for `Lg^*`, agree. -/
theorem derivedExtendScalarsPullbackMap_app_comp_rightDerivedComparisonBaseChange_app
    (K : DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} Λ))) :
    (Etale.derivedExtendScalarsPullbackMap hφ ha g).app (R(ν_*(Y)[ModuleCat.{u + 1} Λ]).obj K) ≫
        (L(Etale.upperStar (ModuleCat.{u + 1} Λ') g)).map
          ((derivedExtendScalarsComparisonLowerStarMap hφ ha Y).app K) ≫
        (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} Λ') g).app
          ((derivedExtendScalars hφ ha Y).obj K) =
      (Etale.derivedExtendScalars hφ ha Z).map
          ((rightDerivedComparisonBaseChange (ModuleCat.{u + 1} Λ) g).app K) ≫
        (derivedExtendScalarsComparisonLowerStarMap hφ ha Z).app
          ((L(upperStar (ModuleCat.{u + 1} Λ) g)).obj K) ≫
        R(ν_*(Z)[ModuleCat.{u + 1} Λ']).map ((derivedExtendScalarsPullbackMap hφ ha g).app K) :=
  derivedExtendScalarsPullbackMap_app_comp_rightDerivedComparisonBaseChange_app_of_cube hφ ha g
    (map_derivedExtendScalarsPullbackMap_app_comp_derivedComparisonUpperStarUpperStarIso_of_cube
      hφ ha g (derivedComparisonUpperStarUpperStarIso_inv_app_comp_restrictScalars_of_cube g
        (comparisonUpperStarUpperStarIso_inv_app_comp_restrictScalars g))) K

end AlgebraicGeometry.ProEtale
