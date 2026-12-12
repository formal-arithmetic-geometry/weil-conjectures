/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.InternalDerivedScalarComparisons
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Localizing
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.Compatibility
public import WeilConjectures.TateTwist.Integral
public import WeilConjectures.CategoryTheory.ModuleObjects.EllAdicRationalization
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.PadicSubfieldLocalizing
import WeilConjectures.AlgebraicGeometry.Cartesian.CartesianCoefficientsFiniteFree
import WeilConjectures.RepresentationTheory.WeilGroupLattice

/-!
# `ℚ̄_ℓ` lies in the localizing closure of `Dᵇc(-, 𝒪_E)`

For a finite subextension `E ⊆ ℚ̄_ℓ` of `ℚ_ℓ` and a scheme `Y`, the `𝒪_{E,Y}`-module `ℚ̄_{ℓ,Y}` is
the sequential colimit of the modules `F_{m,Y}` along a monotone cofinal sequence `(F_m)` of finite
subextensions containing `E` (`PadicAlgCl.exists_monotone_cofinal_finiteIntermediateField`). Each
`F_{m,Y}` is a finite direct sum of copies of `E_Y`, which lies in `Loc(Dᵇc(Y, 𝒪_E))`
(`localizingBoundedConstructible_padicSubfieldCoefficient`), and a sequential colimit is a
homotopy colimit (`DerivedCategory.prop_singleFunctor_of_isColimit`), so `ℚ̄_{ℓ,Y}` lies in
`Loc(Dᵇc(Y, 𝒪_E))` (`localizingBoundedConstructible_padicIntegersPadicAlgClCoefficient`).
-/

@[expose] public section

universe u w

open CategoryTheory Limits MonoidalCategory MonObj

open scoped CategoryTheory.Obj

namespace PadicAlgCl

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Every finite subextension `E ⊆ ℚ̄_ℓ` of `ℚ_ℓ` lies below a monotone sequence of finite
subextensions which is cofinal among all finite subextensions. -/
theorem exists_monotone_cofinal_finiteIntermediateField (E : FiniteIntermediateField ℓ) :
    ∃ F : ℕ → FiniteIntermediateField ℓ, Monotone F ∧ (∀ m, E ≤ F m) ∧
      ∀ K : FiniteIntermediateField ℓ, ∃ m, K ≤ F m := by
  obtain ⟨E', hmono, hfin, hcov⟩ := exists_monotone_finiteDimensional_cover (ℓ := ℓ)
  have := hfin
  refine ⟨fun m ↦ ⟨E.1 ⊔ E' m, inferInstance⟩,
    fun a b h ↦ sup_le_sup_left (hmono h) E.1, fun m ↦ le_sup_left (a := E.1), fun K ↦ ?_⟩
  obtain ⟨t, ht⟩ := IntermediateField.essFiniteType_iff.1
    (inferInstance : Algebra.EssFiniteType ℚ_[ℓ] K.1)
  choose n hn using hcov
  exact ⟨t.sup n, Subtype.coe_le_coe.1 (ht ▸ IntermediateField.adjoin_le_iff.2 fun x hx ↦
    le_sup_right (a := E.1) (hmono (Finset.le_sup hx) (hn x)))⟩

end PadicAlgCl

namespace Profinite

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The inclusions `𝒪̲_E ⟶ E̲ ⟶ ℚ̲̄_ℓ` compose to the inclusion `𝒪̲_E ⟶ ℚ̲̄_ℓ`. -/
lemma padicIntegersRingObjToContinuousMapRingObj_comp_padicSubfieldRingObjToPadicAlgCl :
    AlgebraicGeometry.ProEtale.padicIntegersRingObjToContinuousMapRingObj.{u} ℓ E ≫
        padicSubfieldRingObjToPadicAlgCl ℓ E =
      padicIntegersRingObjToPadicAlgCl ℓ E.1 := by
  rw [AlgebraicGeometry.ProEtale.padicIntegersRingObjToContinuousMapRingObj,
    padicSubfieldRingObjToPadicAlgCl, padicIntegersRingObjToPadicAlgCl, ← Functor.map_comp]
  rfl

end Profinite

namespace DerivedCategory

/-- A localizing property of `D(A)` containing an object `X` of `A` placed in degree `0` contains
the finite direct sums `Xⁿ`, placed in degree `0`. -/
lemma prop_singleFunctor_biproduct {A : Type*} [Category A] [Abelian A] [HasFiniteBiproducts A]
    [HasDerivedCategory.{w} A] (P : ObjectProperty (DerivedCategory A)) [P.IsLocalizing]
    {X : A} (hX : P ((singleFunctor A 0).obj X)) (n : ℕ) :
    P ((singleFunctor A 0).obj (⨁ fun _ : Fin n ↦ X)) :=
  P.prop_of_iso ((singleFunctor A 0).mapBiproduct _).symm
    (P.prop_of_isColimit ((biproduct.isColimit fun _ : Fin n ↦
      (singleFunctor A 0).obj X).whiskerEquivalence (Discrete.equivalence Equiv.ulift.{w, 0}))
        fun _ ↦ hX)

end DerivedCategory

namespace AlgebraicGeometry.ProEtale.CondensedRing

section ComapRegular

variable {C : Type*} [Category C] [MonoidalCategory C] {R S S' : C} [MonObj R] [MonObj S]
  [MonObj S']

/-- A morphism of algebras `s : S ⟶ S'` under `R` is an `R`-linear map between the restricted
regular modules. -/
private noncomputable def comapRegularMap (φ : R ⟶ S) (φ' : R ⟶ S') [IsMonHom φ] [IsMonHom φ']
    (s : S ⟶ S') [IsMonHom s] (h : φ ≫ s = φ') :
    (Mod.comap φ).obj (Mod.regular S) ⟶ (Mod.comap φ').obj (Mod.regular S') :=
  Mod.Hom.mk' s (by
    subst h
    exact (by simp only [Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def,
      comp_whiskerRight, whisker_exchange_assoc] :
        (φ ▷ S ≫ μ[S]) ≫ s = R ◁ s ≫ (φ ≫ s) ▷ S' ≫ μ[S']))

end ComapRegular

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ) (Y : Scheme.{u})

/-- A monotone sequence `F_m ⊇ E` of finite subextensions, cofinal among all finite
subextensions. -/
private noncomputable def stageField : ℕ → PadicAlgCl.FiniteIntermediateField ℓ :=
  (PadicAlgCl.exists_monotone_cofinal_finiteIntermediateField E).choose

private lemma monotone_stageField : Monotone (stageField ℓ E) :=
  (PadicAlgCl.exists_monotone_cofinal_finiteIntermediateField E).choose_spec.1

private lemma le_stageField (m : ℕ) : E ≤ stageField ℓ E m :=
  (PadicAlgCl.exists_monotone_cofinal_finiteIntermediateField E).choose_spec.2.1 m

private lemma exists_le_stageField (K : PadicAlgCl.FiniteIntermediateField ℓ) :
    ∃ m, K ≤ stageField ℓ E m :=
  (PadicAlgCl.exists_monotone_cofinal_finiteIntermediateField E).choose_spec.2.2 K

/-- The sequence `m ↦ F_m` as a functor. -/
private noncomputable abbrev stageFieldFunctor : ℕ ⥤ PadicAlgCl.FiniteIntermediateField ℓ :=
  (monotone_stageField ℓ E).functor

private instance : (stageFieldFunctor ℓ E).Final :=
  Functor.final_of_exists_of_isFiltered _
    (fun K ↦ ⟨_, ⟨homOfLE (exists_le_stageField ℓ E K).choose_spec⟩⟩)
    (fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

/-- The diagram `m ↦ F_{m,Y}` of abelian sheaves. -/
private noncomputable abbrev stageRingDiagram : ℕ ⥤ Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1} :=
  stageFieldFunctor ℓ E ⋙ Profinite.padicSubfieldRingObjFunctor ℓ ⋙ upperStarFromPoint Y

/-- The diagram `m ↦ F_{m,Y}` of `E_Y`-modules. -/
private noncomputable def stageDiagram :
    ℕ ⥤ Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (padicSubfieldRingObj Y ℓ E) where
  obj m := (Mod.comap (padicSubfieldRingObjMap Y ℓ (le_stageField ℓ E m))).obj
    (Mod.regular (padicSubfieldRingObj Y ℓ (stageField ℓ E m)))
  map {m n} g := comapRegularMap (padicSubfieldRingObjMap Y ℓ (le_stageField ℓ E m))
    (padicSubfieldRingObjMap Y ℓ (le_stageField ℓ E n))
    (padicSubfieldRingObjMap Y ℓ (monotone_stageField ℓ E (leOfHom g)))
    (coefficientMap_comp _ _ Y).symm
  map_id m := (Mod.forget _).map_injective ((stageRingDiagram ℓ E Y).map_id m)
  map_comp g g' := (Mod.forget _).map_injective ((stageRingDiagram ℓ E Y).map_comp g g')

/-- The cocone `F_{m,Y} ⟶ ℚ̄_{ℓ,Y}` of `E_Y`-modules. -/
private noncomputable def stageCocone : Cocone (stageDiagram ℓ E Y) :=
  Cocone.mk (QuotientChange.B₀ (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) Y)
    { app m := comapRegularMap (padicSubfieldRingObjMap Y ℓ (le_stageField ℓ E m))
        (padicSubfieldRingObjToPadicAlgCl Y ℓ E)
        (padicSubfieldRingObjToPadicAlgCl Y ℓ (stageField ℓ E m))
        (padicSubfieldRingObjMap_comp_toPadicAlgCl Y ℓ (le_stageField ℓ E m))
      naturality _ _ _ := (Mod.forget _).map_injective
        ((padicSubfieldRingObjMap_comp_toPadicAlgCl Y ℓ _).trans (Category.comp_id _).symm) }

/-- `ℚ̄_{ℓ,Y} = colim_m F_{m,Y}` as `E_Y`-modules: the restriction of `ℚ̄_{ℓ,Y} = colim_F F_Y`
along the final functor `m ↦ F_m`, reflected by the forgetful functor. -/
private noncomputable def isColimitStageCocone : IsColimit (stageCocone ℓ E Y) :=
  isColimitOfReflects (Mod.forget _) (((IsColimit.precomposeHomEquiv
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by simp) _).symm
      ((Functor.Final.isColimitWhiskerEquiv (stageFieldFunctor ℓ E) _).symm
        (isColimitPadicAlgClRingObjCocone Y ℓ))).ofIsoColimit
    (Cocone.ext (Iso.refl _) fun _ ↦ by
      simp [stageCocone, comapRegularMap, Profinite.padicAlgClRingObjCocone]))

/-- `ℚ̄_{ℓ,Y} = colim_m F_{m,Y}` as `𝒪_{E,Y}`-modules, restricting scalars along `𝒪_{E,Y} ⟶ E_Y`. -/
private noncomputable def isColimitIntegralStageCocone :
    IsColimit ((Mod.comap (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ E)
      Y)).mapCocone (stageCocone ℓ E Y)) :=
  isColimitOfPreserves _ (isColimitStageCocone ℓ E Y)

/-- The coefficient `ℚ̄_{ℓ,Y}`, viewed as an `𝒪_{E,Y}`-module in degree `0`, lies in the localizing
closure `Loc(Dᵇc(Y, 𝒪_E))`: it is the sequential colimit of the `𝒪_{E,Y}`-modules `F_{m,Y}`, each
a finite direct sum of copies of `E_Y`, which lies in `Loc(Dᵇc(Y, 𝒪_E))` by
`localizingBoundedConstructible_padicSubfieldCoefficient`. -/
theorem localizingBoundedConstructible_padicIntegersPadicAlgClCoefficient :
    localizingBoundedConstructible (Profinite.padicIntegersRingObj ℓ E.1) Y
      (QuotientChange.B (Profinite.padicIntegersRingObjToPadicAlgCl ℓ E.1) Y) := by
  have := AB5OfSize_of_univLE.{0, 0} (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y))
  have hc :=
    Profinite.padicIntegersRingObjToContinuousMapRingObj_comp_padicSubfieldRingObjToPadicAlgCl ℓ E
  refine (localizingBoundedConstructible _ Y).prop_of_iso
    ((DerivedCategory.singleFunctor _ 0).mapIso ((comapCoefficientMapCompIso _ _ _ hc Y).app _))
    (DerivedCategory.prop_singleFunctor_of_isColimit _ (isColimitIntegralStageCocone ℓ E Y)
      fun m ↦ ?_)
  obtain ⟨⟨b⟩, hb, -⟩ := cartesianCoefficients_finiteFree.{u} ℓ (le_stageField ℓ E m)
  obtain ⟨-, e, -⟩ := hb b
  exact (localizingBoundedConstructible _ Y).prop_of_iso
    ((DerivedCategory.singleFunctor _ 0).mapIso ((Mod.comap _).mapBiproduct _).symm ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso ((Mod.comap _).mapIso (e Y)))
    (DerivedCategory.prop_singleFunctor_biproduct _
      (localizingBoundedConstructible_padicSubfieldCoefficient ℓ E Y) _)

end AlgebraicGeometry.ProEtale.CondensedRing
