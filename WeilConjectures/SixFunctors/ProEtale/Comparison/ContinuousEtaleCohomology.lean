/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FilteredColimit.FunctorCategory
public import WeilConjectures.Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison
public import WeilConjectures.SixFunctors.ProEtale.Comparison.CohomologicalDimension
public import WeilConjectures.SixFunctors.ProEtale.Adic.DerivedLimitEpimorphicTower
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriek
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Products
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
public import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
public import WeilConjectures.CategoryTheory.ExactProductsRoos.SplitEpiTowerUnit
public import WeilConjectures.Algebra.Homology.TowerEvaluationKInjective
public import WeilConjectures.Algebra.Homology.DerivedCategory.TowerLimit
public import WeilConjectures.CategoryTheory.Triangulated.HomotopyLimit.Tower

/-!
# Continuous étale cohomology as pro-étale cohomology

Let `X` be a scheme, `Λ` a commutative ring and `(Fₙ)` an inverse system of sheaves of
`Λ`-modules on `X_ét` with epimorphic transition maps. The *continuous étale cohomology* of
`(Fₙ)` (Jannsen) is the right derived functor of `(Gₙ) ↦ Γ(X_ét, lim Gₙ)` on the abelian category
of inverse systems, evaluated at `(Fₙ)`
(`AlgebraicGeometry.ProEtale.continuousEtaleCohomology`). It is the pro-étale cohomology
`RΓ(X_proét, lim ν^* Fₙ)` (`AlgebraicGeometry.ProEtale.nonempty_continuousEtaleCohomology_iso`).

## Implementation details

Both sides are derived limits of the tower `RΓ(X_ét, Fₙ) = RΓ(X_proét, ν^* Fₙ)`. On the pro-étale
side, the tower `ν^* Fₙ` has epimorphic transitions, so its limit is its derived limit, which
`RΓ(X_proét, -)` preserves. On the étale side, a K-injective resolution `I` of `(Fₙ)` with
injective terms has split epimorphic transitions, so the limit of the tower of complexes
`Γ(X_ét, Iₙ)` computing `RΓ(X_ét, Fₙ)` is its derived limit, and it is `Γ(X_ét, lim I)`.

## References

* [Bhatt–Scholze, *The pro-étale topology for schemes*, Proposition 5.6.2]
* [Jannsen, *Continuous étale cohomology*]
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Pretriangulated

attribute [local instance] isGrothendieckAbelian_tower

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (X : Scheme.{u}) (Λ : Type (u + 1)) [CommRing Λ]

/-- The functor `(Gₙ) ↦ Γ(X_ét, lim Gₙ)` on inverse systems of étale sheaves of `Λ`-modules. -/
noncomputable def limitGlobalSections :
    (ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) ⥤ ModuleCat.{u + 1} Λ :=
  lim ⋙ Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u + 1} Λ)

instance : (limitGlobalSections X Λ).Additive := by
  let L := (lim : (ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) ⥤ _)
  have := preservesBinaryBiproducts_of_preservesBinaryProducts L
  have : L.Additive := Functor.additive_of_preservesBinaryBiproducts L
  dsimp only [limitGlobalSections]
  infer_instance

/-- The continuous étale cohomology of inverse systems of étale sheaves of `Λ`-modules (Jannsen):
the total right derived functor of `(Gₙ) ↦ Γ(X_ét, lim Gₙ)` on the unbounded derived category of
inverse systems. -/
noncomputable def continuousEtaleCohomology :
    DerivedCategory (ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) ⥤
      DerivedCategory (ModuleCat.{u + 1} Λ) :=
  (limitGlobalSections X Λ).rightDerivedFunctor

variable {X Λ}

private theorem hasExactLimitsOfShape_discrete_nat :
    HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u + 1} Λ) :=
  have : HasExactLimitsOfShape (Discrete (ULift.{u + 1} ℕ)) (ModuleCat.{u + 1} Λ) := inferInstance
  HasExactLimitsOfShape.of_domain_equivalence _ (Discrete.equivalence Equiv.ulift)

attribute [local instance] hasExactLimitsOfShape_discrete_nat

/-- On the pro-étale site, `RΓ(X_proét, -)` sends the limit of a tower of sheaves of `Λ`-modules
with epimorphic transitions to a homotopy limit of the derived global sections. -/
lemma isHomotopyLimit_rightDerivedGlobalSections_mapCone_limitCone
    (G : ℕᵒᵖ ⥤ Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))
    (hG : ∀ n : ℕ, Epi (G.map (homOfLE n.le_succ).op)) :
    IsHomotopyLimit ((DerivedCategory.singleFunctor _ 0 ⋙
      rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) X).mapCone (limit.cone G)) := by
  let A := Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ)
  let S := HomologicalComplex.single A (ComplexShape.up ℤ) 0
  let RΓ := (Sheaf.Γ (ProEt.topology X) (ModuleCat.{u + 1} Λ)).rightDerivedFunctor
  have hT (n : ℕ) (i : ℤ) : Epi (((G ⋙ S).map (homOfLE n.le_succ).op).f i) := by
    by_cases hi : i = 0
    · subst hi
      have := hG n
      dsimp [S]
      infer_instance
    · exact IsZero.epi (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi) _
  have h₁ := isHomotopyLimit_mapCone_Q_of_epi hT (isLimitOfPreserves S (limit.isLimit G))
  have : PreservesLimitsOfShape (Discrete ℕ) RΓ :=
    Functor.preservesLimitsOfShape_discrete_rightDerivedFunctor _
  have h₂ := h₁.map RΓ
  refine h₂.of_iso (Functor.isoWhiskerLeft G
      (Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ A 0) RΓ).symm) _
    ((RΓ.mapIso ((DerivedCategory.singleFunctorIsoCompQ A 0).app (limit G))).symm) fun n ↦ ?_
  dsimp
  change RΓ.map _ ≫ RΓ.map _ = RΓ.map _ ≫ RΓ.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg RΓ.map
    ((DerivedCategory.singleFunctorIsoCompQ A 0).inv.naturality (limit.π G (op n)))

/-- On the étale site, the continuous étale cohomology of an inverse system `(Fₙ)` is a homotopy
limit of the derived global sections `RΓ(X_ét, Fₙ)`. -/
lemma exists_isHomotopyLimit_continuousEtaleCohomology
    (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    ∃ c : Cone (F ⋙ DerivedCategory.singleFunctor _ 0 ⋙
        Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) X),
      IsHomotopyLimit c ∧
        Nonempty (c.pt ≅ (continuousEtaleCohomology X Λ).obj
          ((DerivedCategory.singleFunctor _ 0).obj F)) := by
  let S := Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)
  let 𝒯 := ℕᵒᵖ ⥤ S
  let Γ := Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u + 1} Λ)
  let Φ := limitGlobalSections X Λ
  let K := (HomologicalComplex.single 𝒯 (ComplexShape.up ℤ) 0).obj F
  let L := (CochainComplex.kInjectiveResolutionFunctor.{u + 1} 𝒯).obj K
  let ι : K ⟶ L := (CochainComplex.toKInjectiveResolution.{u + 1} 𝒯).app K
  have hι : QuasiIso ι := (CochainComplex.monoQuasiIso_toKInjectiveResolution_app (C := 𝒯) K).2
  let T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u + 1} Λ) ℤ :=
    L.asFunctor ⋙ Γ.mapHomologicalComplex _
  have hT (n : ℕ) (i : ℤ) : Epi ((T.map (homOfLE n.le_succ).op).f i) := by
    have := isSplitEpi_map_of_injective (L.X i) n
    change Epi (Γ.map ((L.X i).map (homOfLE n.le_succ).op))
    infer_instance
  let c₀ : Cone T :=
    { pt := (Φ.mapHomologicalComplex _).obj L
      π :=
        { app n :=
            { f i := Γ.map (limit.π (L.X i) n)
              comm' i j _ := by
                change _ ≫ Γ.map ((L.d i j).app n) = Γ.map (lim.map (L.d i j)) ≫ _
                rw [← Γ.map_comp, ← Γ.map_comp]
                exact congrArg Γ.map (limMap_π (L.d i j) n).symm }
          naturality n m f := by
            refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
            change 𝟙 _ ≫ Γ.map _ = Γ.map _ ≫ Γ.map ((L.X i).map f)
            rw [Category.id_comp, ← Γ.map_comp, limit.w] } }
  have hc₀ : IsLimit c₀ := HomologicalComplex.isLimitOfEval _ _ fun i ↦
    isLimitOfPreserves Γ (limit.isLimit (L.X i))
  have h₁ := DerivedCategory.isHomotopyLimit_mapCone_Q_of_epi hT hc₀
  let Q := DerivedCategory.Q (C := S)
  let RΓ := Γ.rightDerivedFunctor
  have hL (n : ℕᵒᵖ) : CochainComplex.IsKInjective (L.asFunctor.obj n) :=
    tower_evaluation_isKInjective S L n
  -- `Γ(X_ét, Lₙ)` computes `RΓ(X_ét, Lₙ)`, `Lₙ` being K-injective
  let α := Functor.whiskerLeft (L.asFunctor ⋙ HomotopyCategory.quotient S (.up ℤ))
    Γ.rightDerivedFunctorUnit
  have : IsIso α := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    have := hL n
    dsimp [α]
    infer_instance
  let e₁ : T ⋙ DerivedCategory.Q ≅ L.asFunctor ⋙ Q ⋙ RΓ :=
    Functor.isoWhiskerLeft L.asFunctor
        (Functor.isoWhiskerLeft (Γ.mapHomologicalComplex _)
          (DerivedCategory.quotientCompQhIso _).symm ≪≫
        Functor.isoWhiskerRight (Γ.mapHomotopyCategoryFactors (.up ℤ)).symm
          DerivedCategory.Qh) ≪≫
      asIso α ≪≫
      Functor.isoWhiskerLeft L.asFunctor
        (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso S) RΓ)
  -- the resolution `K ⟶ L` is a quasi-isomorphism at each level
  let β := Functor.whiskerRight
    (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map ι) (Q ⋙ RΓ)
  have : IsIso β := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    have : QuasiIso (((evaluation ℕᵒᵖ S).obj n).mapHomologicalComplex (.up ℤ) |>.map ι) :=
      (HomologicalComplex.quasiIso_iff_evaluation ι).1 hι n
    have : IsIso (Q.map ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map ι).app n)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 this
    dsimp [β]
    infer_instance
  let γ : K.asFunctor ≅ F ⋙ HomologicalComplex.single S (.up ℤ) 0 :=
    NatIso.ofComponents
      (fun n ↦ (HomologicalComplex.singleMapHomologicalComplex ((evaluation ℕᵒᵖ S).obj n)
        (.up ℤ) 0).app F)
      fun {n m} f ↦ by
        refine HomologicalComplex.to_single_hom_ext ?_
        dsimp
        simp only [HomologicalComplex.single_map_f_self]
        rfl
  let E : T ⋙ DerivedCategory.Q ≅
      F ⋙ DerivedCategory.singleFunctor S 0 ⋙ Etale.rightDerivedGlobalSections _ X :=
    e₁ ≪≫ (asIso β).symm ≪≫ Functor.isoWhiskerRight γ (Q ⋙ RΓ) ≪≫
      Functor.isoWhiskerLeft F
        (Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ S 0).symm RΓ)
  refine ⟨(Cone.postcompose E.hom).obj (DerivedCategory.Q.mapCone c₀),
    h₁.of_iso E _ (Iso.refl _) fun n ↦ by simp, ⟨?_⟩⟩
  have : IsIso (DerivedCategory.Q.map ι) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hι
  exact (Φ.rightDerivedFunctorObjQIso L).symm ≪≫
    Φ.rightDerivedFunctor.mapIso (asIso (DerivedCategory.Q.map ι)).symm ≪≫
    Φ.rightDerivedFunctor.mapIso ((DerivedCategory.singleFunctorIsoCompQ 𝒯 0).app F).symm

/-- Continuous étale cohomology is pro-étale cohomology (Bhatt–Scholze, Proposition 5.6.2):
for an inverse system `(Fₙ)` of étale sheaves of `Λ`-modules with epimorphic transition maps, the
continuous étale cohomology of `(Fₙ)` is `RΓ(X_proét, lim ν^* Fₙ)`. -/
theorem nonempty_continuousEtaleCohomology_iso
    (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (hF : ∀ n : ℕ, Epi (F.map (homOfLE n.le_succ).op)) :
    Nonempty ((continuousEtaleCohomology X Λ).obj ((DerivedCategory.singleFunctor _ 0).obj F) ≅
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) X).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (limit (F ⋙ comparisonUpperStar (ModuleCat.{u + 1} Λ) X)))) := by
  let A := ModuleCat.{u + 1} Λ
  let S := Sheaf X.smallEtaleTopology A
  let ν := comparisonUpperStar A X
  let adj := derivedComparisonAdjunction A X
  -- `RΓ(X_ét, -) ⟶ RΓ(X_proét, ν^* -)`, an isomorphism on bounded below complexes
  let η : Etale.rightDerivedGlobalSections A X ⟶
      ν.mapDerivedCategory ⋙ rightDerivedGlobalSections A X :=
    (Functor.leftUnitor _).inv ≫ Functor.whiskerRight adj.unit _ ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (comparisonLowerStarCompRightDerivedGlobalSectionsIso A X).hom
  let η' := Functor.whiskerLeft (F ⋙ DerivedCategory.singleFunctor S 0) η
  have : IsIso η' := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    have := isIso_derivedComparisonAdjunction_unit_app A X
      ((DerivedCategory.singleFunctor S 0).obj (F.obj n))
      ((DerivedCategory.Plus.singleFunctor S 0).obj (F.obj n)).property
    dsimp [η', η]
    infer_instance
  let E : F ⋙ DerivedCategory.singleFunctor S 0 ⋙ Etale.rightDerivedGlobalSections A X ≅
      (F ⋙ ν) ⋙ DerivedCategory.singleFunctor _ 0 ⋙ rightDerivedGlobalSections A X :=
    (Functor.associator _ _ _).symm ≪≫ asIso η' ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (ν.mapDerivedCategorySingleFunctor 0) _ ≪≫
        Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm
  obtain ⟨c, hc, ⟨eπ⟩⟩ := exists_isHomotopyLimit_continuousEtaleCohomology F
  have hp := isHomotopyLimit_rightDerivedGlobalSections_mapCone_limitCone (F ⋙ ν)
    fun n ↦ by
      have := hF n
      dsimp
      infer_instance
  obtain ⟨f, -⟩ := IsHomotopyLimit.exists_iso_of_iso E hc hp
  exact ⟨eπ.symm ≪≫ f⟩

end AlgebraicGeometry.ProEtale
