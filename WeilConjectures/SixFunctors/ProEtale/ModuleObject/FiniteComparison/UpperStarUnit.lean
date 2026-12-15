/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Sites.SheafComposePushforwardMonoidal
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Monoidal
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UnitChangeOfRings
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.UpperStar
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.MonoidalModule

/-!
# The comparison of the finite-coefficient models with pullback and the units

Let `T` be a finite discrete commutative ring, `f : X ⟶ Y` a morphism of schemes and
`Φ_X : Mod(T̲_X) ≌ Sh(X_proét, T)` the comparison of the two models of pro-étale sheaves with
finite coefficients (`ProEtale.finiteCoefficientModEquivalence`), with unit identification
`U_X : Φ_X(T̲_X) ≅ T_X` (`ProEtale.finiteCoefficientModEquivalenceUnitIso`). We show that the
commutation `f^* ⋙ Φ_X ≅ Φ_Y ⋙ f^*` (`ProEtale.upperStarFiniteCoefficientModEquivalenceIso`) is
compatible with the unit comparisons of the two pullbacks and with `U`
(`ProEtale.upperStarFiniteCoefficientModEquivalenceIso_hom_app_unit_comp`).

The commutation is the conjugate of the commutation of `Φ` with the pushforwards, which is the
identity on underlying abelian sheaves, so the statement reduces to an equality of maps
`Φ_Y(T̲_Y) ⟶ f_* T_X` (`CategoryTheory.conjugateIsoEquiv_symm_inv_app_comp_eq`). Such maps are
determined by the image of the unit section on underlying abelian sheaves
(`ProEtale.finiteCoefficientModEquivalence_unit_hom_ext`), and both sides send it to the unit
section of `f_* T_X`: on the condensed side, the unit of `f^* ⊣ f_*` at `T̲_Y` followed by the
unit comparison of `f^*` is `η_f : T̲_Y ⟶ f_* T̲_X` on underlying sheaves
(`ProEtale.CondensedRing.upperStarLowerStarAdjunction_unit_app_hom_comp_map_η_hom`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Obj

namespace CategoryTheory

section Conjugate

variable {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- The conjugate `(conjugateEquiv adj₁ adj₂).symm e : L₂ ⟶ L₁` of `e : R₁ ⟶ R₂` carries a
morphism `l₁ : L₁ c ⟶ d` to `l₂ : L₂ c ⟶ d` as soon as `e` carries the transpose of `l₁` to the
transpose of `l₂`. -/
lemma conjugateEquiv_symm_app_comp_eq_of_homEquiv (e : R₁ ⟶ R₂) {c : C} {d : D}
    (l₁ : L₁.obj c ⟶ d) (l₂ : L₂.obj c ⟶ d)
    (he : adj₁.homEquiv _ _ l₁ ≫ e.app d = adj₂.homEquiv _ _ l₂) :
    ((conjugateEquiv adj₁ adj₂).symm e).app c ≫ l₁ = l₂ := by
  apply (adj₂.homEquiv _ _).injective
  rw [← he, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, ← unit_conjugateEquiv_symm, Category.assoc, ← e.naturality,
    Category.assoc]

end Conjugate

section Equivalence

variable {C' D' C D : Type*} [Category* C'] [Category* D'] [Category* C] [Category* D]
  {Lc : C' ⥤ D'} {Rc : D' ⥤ C'} (adjc : Lc ⊣ Rc) {Lf : C ⥤ D} {Rf : D ⥤ C} (adjf : Lf ⊣ Rf)
  (EY : C' ≌ C) (EX : D' ≌ D) (e : Rc ⋙ EY.functor ≅ EX.functor ⋙ Rf)

/-- Let `e : Rc ⋙ E_Y ≅ E_X ⋙ Rf` be a commutation of equivalences `E_Y`, `E_X` with right
adjoints `Rc`, `Rf`, and `Lc ⋙ E_X ≅ E_Y ⋙ Lf` the conjugate commutation with the left adjoints.
The latter carries `l₁ : Lf (E_Y c) ⟶ d` to `l₂ : E_X (Lc c) ⟶ d` as soon as the transposes
`E_Y c ⟶ Rf d` agree: `E_Y(η_c) ≫ e ≫ Rf(l₂) = η_{E_Y c} ≫ Rf(l₁)`. -/
lemma conjugateIsoEquiv_symm_inv_app_comp_eq {c : C'} {d : D} (l₁ : Lf.obj (EY.functor.obj c) ⟶ d)
    (l₂ : EX.functor.obj (Lc.obj c) ⟶ d)
    (h : EY.functor.map (adjc.unit.app c) ≫ e.hom.app (Lc.obj c) ≫ Rf.map l₂ =
      adjf.unit.app _ ≫ Rf.map l₁) :
    ((conjugateIsoEquiv (adjc.comp EX.toAdjunction) (EY.toAdjunction.comp adjf)).symm
      (Iso.inverseCompIso (Iso.isoCompInverse e ≪≫ Functor.associator _ _ _))).inv.app c ≫ l₁ =
      l₂ := by
  apply conjugateEquiv_symm_app_comp_eq_of_homEquiv
  apply EY.functor.map_injective
  rw [← cancel_mono (e.hom.app (EX.inverse.obj d) ≫ Rf.map (EX.counit.app d))]
  simp only [Functor.id_obj, Functor.comp_obj, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_unit, Equivalence.toAdjunction_unit, Functor.map_comp,
    Iso.inverseCompIso_inv_app, Functor.comp_map, Iso.trans_inv, NatTrans.comp_app,
    Functor.associator_inv_app, Iso.isoCompInverse_inv_app, Category.id_comp, Category.assoc,
    Equivalence.fun_inv_map, Equivalence.counitInv_functor_comp, Category.comp_id,
    Iso.inv_hom_id_app_assoc, Equivalence.functor_unit_comp_assoc, Iso.inv_hom_id_app_map]
  rw [← h]
  congr 1
  have := e.hom.naturality (EX.unit.app (Lc.obj c) ≫ EX.inverse.map l₂)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at this
  rw [reassoc_of% this, ← Functor.map_comp, ← Functor.map_comp]
  simp

end Equivalence

end CategoryTheory

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For the strong monoidal structure `CondensedRing.monoidal_upperStar` of the pullback of module
objects, the unit comparison `f^* Λ_Y ⟶ Λ_X`, preceded by the unit of the extension of scalars,
is `α_f : f^* Λ_Y ⟶ Λ_X` on underlying sheaves. -/
lemma extendUnitHom_comp_η_upperStar_hom :
    Mod.extendUnitHom (condensedPullbackHom Λ f)
        (((f)^*[Ab.{u + 1}].mapMod (condensedRingObj Λ Y)).obj (𝟙_ _)) ≫
      (η (upperStar Λ f)).hom =
      condensedPullbackHom Λ f := by
  have e : η (upperStar Λ f) =
      (Mod.extendScalars (condensedPullbackHom Λ f)).map
        (η ((f)^*[Ab.{u + 1}].mapMod (condensedRingObj Λ Y))) ≫
      η (Mod.extendScalars (condensedPullbackHom Λ f)) := Functor.OplaxMonoidal.comp_η _ _
  have h₁ : (η ((f)^*[Ab.{u + 1}].mapMod (condensedRingObj Λ Y))).hom = 𝟙 _ := rfl
  have h₂ : (η (Mod.comap (asIso (condensedPullbackHom Λ f)).inv)).hom =
      condensedPullbackHom Λ f := IsIso.inv_inv (f := condensedPullbackHom Λ f)
  rw [e, Mod.comp_hom']
  erw [Mod.extendUnitHom_extendScalarsMap_assoc, Functor.Monoidal.transport_η]
  rw [Mod.comp_hom', Iso.symm_inv, reassoc_of% (Mod.extendUnitHom_extendScalarsIsoComapInv_hom_app
    (condensedPullbackHom Λ f) (𝟙_ _)), h₁, h₂, Category.id_comp]

/-- For the strong monoidal structure `CondensedRing.monoidal_upperStar` of the pullback of module
objects, the unit of `f^* ⊣ f_*` at `Λ_Y` followed by `f_*` of the unit comparison
`f^* Λ_Y ⟶ Λ_X` is `η_f : Λ_Y ⟶ f_* Λ_X` on underlying sheaves. -/
@[reassoc]
lemma upperStarLowerStarAdjunction_unit_app_hom_comp_map_η_hom :
    ((upperStarLowerStarAdjunction Λ f).unit.app (𝟙_ _)).hom ≫ (f)_*[Ab.{u + 1}].map
      (η (upperStar Λ f)).hom =
      condensedPushforwardHom Λ f := by
  simp only [Functor.id_obj, Functor.comp_obj, upperStarLowerStarAdjunction,
    Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Adjunction.comp_unit_app, Functor.comp_map,
    Functor.mapMod_map, Functor.whiskerLeft_app, Category.assoc, Mod.comp_hom',
    Adjunction.mapModAdjunction_unit_app_hom, Mod.comap_map_hom, Mod.homMk_hom]
  have h₀ : ((comapPullbackHomCompIso Λ f).hom.app ((upperStar Λ f).obj (𝟙_ _))).hom = 𝟙 _ := rfl
  rw [h₀]
  erw [Category.id_comp]
  rw [← Functor.map_comp, Mod.extendRestrictAdjunction_unit_app_hom,
    extendUnitHom_comp_η_upperStar_hom]
  rfl

end AlgebraicGeometry.ProEtale.CondensedRing

namespace AlgebraicGeometry.ProEtale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (T : Type) [TopologicalSpace T] [CommRing T]
  [IsTopologicalRing T] [DiscreteTopology T] [Finite T]

variable (X) in
/-- Two morphisms out of `Φ_X(T̲_X)`, where `Φ_X` is `finiteCoefficientModEquivalence`, agree as
soon as they agree on the unit section `ℤ ⟶ T̲_X` of the underlying abelian sheaf. -/
lemma finiteCoefficientModEquivalence_unit_hom_ext
    {N : Sheaf (Scheme.ProEt.topology X) (ModuleCat.{u + 1} (ULift.{u + 1} T))}
    {a b : (finiteCoefficientModEquivalence X T).functor.obj (𝟙_ _) ⟶ N}
    (h : (MonObj.one : 𝟙_ _ ⟶ condensedRingObj (Profinite.continuousMapRingObj T) X) ≫
        (sheafCompose (Scheme.ProEt.topology X)
          (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map a =
      (MonObj.one : 𝟙_ _ ⟶ condensedRingObj (Profinite.continuousMapRingObj T) X) ≫
        (sheafCompose (Scheme.ProEt.topology X)
          (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map b) : a = b := by
  let E := finiteCoefficientModEquivalence X T
  rw [← cancel_mono (E.counitInv.app N), ← E.fullyFaithfulFunctor.map_preimage (a ≫ _),
    ← E.fullyFaithfulFunctor.map_preimage (b ≫ _)]
  congr 1
  apply Mod.regular_hom_ext
  have e (x : 𝟙_ _ ⟶ E.inverse.obj N) : x.hom = (sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map (E.functor.map x) := rfl
  rw [e, e, E.fullyFaithfulFunctor.map_preimage, E.fullyFaithfulFunctor.map_preimage,
    Functor.map_comp, Functor.map_comp, reassoc_of% h]

omit [TopologicalSpace T] [IsTopologicalRing T] [DiscreteTopology T] [Finite T] in
/-- The identification of the underlying abelian sheaf of the pushforward of a sheaf of
`T`-modules with the pushforward of its underlying abelian sheaf is compatible with the units of
the lax monoidal functors involved. -/
lemma ε_sheafCompose_forget₂_comp_map_ε_lowerStar :
    ε (sheafCompose (Scheme.ProEt.topology Y)
          (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})) ≫
      (sheafCompose (Scheme.ProEt.topology Y)
          (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        (ε (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)) =
      ε (ProEtale.lowerStar Ab.{u + 1} f) ≫ (ProEtale.lowerStar Ab.{u + 1} f).map
        (ε (sheafCompose (Scheme.ProEt.topology X)
          (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1}))) := by
  have h := NatTrans.IsMonoidal.unit (τ := (Functor.sheafPushforwardContinuousCompSheafComposeIso
    (MorphismProperty.Over.pullback @WeaklyEtale ⊤ f) (Scheme.ProEt.topology Y)
    (Scheme.ProEt.topology X) (A := ModuleCat.{u + 1} (ULift.{u + 1} T))
    (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).hom)
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε] at h
  exact h

/-- The commutation `f^* ⋙ Φ_X ≅ Φ_Y ⋙ f^*` of the finite-coefficient comparison with the
pullbacks is compatible with the unit comparisons. -/
theorem upperStarFiniteCoefficientModEquivalenceIso_hom_app_unit_comp :
    (upperStarFiniteCoefficientModEquivalenceIso f T).hom.app (𝟙_ _) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
          (finiteCoefficientModEquivalenceUnitIso Y T).hom ≫
        (Functor.Monoidal.εIso (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)).inv =
      (finiteCoefficientModEquivalence X T).functor.map
          (Functor.Monoidal.εIso
            (CondensedRing.upperStar (Profinite.continuousMapRingObj T) f)).inv ≫
        (finiteCoefficientModEquivalenceUnitIso X T).hom := by
  rw [upperStarFiniteCoefficientModEquivalenceIso, Iso.symm_hom]
  apply conjugateIsoEquiv_symm_inv_app_comp_eq
  apply finiteCoefficientModEquivalence_unit_hom_ext Y T
  have hR : (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).unit.app
      ((finiteCoefficientModEquivalence Y T).functor.obj (𝟙_ _)) ≫
        (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
          ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map
            (finiteCoefficientModEquivalenceUnitIso Y T).hom ≫
          (Functor.Monoidal.εIso
            (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f)).inv) =
      (finiteCoefficientModEquivalenceUnitIso Y T).hom ≫
        ε (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f) := by
    rw [Functor.map_comp, ← Category.assoc]
    erw [Adjunction.unit_naturality]
    rw [Category.assoc]
    erw [Adjunction.unit_app_unit_comp_map_η]
  have hlow (M) : (sheafCompose (Scheme.ProEt.topology Y)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((lowerStarFiniteCoefficientModEquivalenceIso f T).hom.app M) = 𝟙 _ := rfl
  have hΦ {M N} (x : M ⟶ N) : (sheafCompose (Scheme.ProEt.topology Y)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence Y T).functor.map x) = x.hom := rfl
  have hΦX {M N} (x : M ⟶ N) : (sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((finiteCoefficientModEquivalence X T).functor.map x) = x.hom := rfl
  have hpush {M N} (y : M ⟶ N) : (sheafCompose (Scheme.ProEt.topology Y)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        ((ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) f).map y) =
      (ProEtale.lowerStar Ab.{u + 1} f).map ((sheafCompose (Scheme.ProEt.topology X)
        (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map y) := rfl
  have h := congrArg (fun g ↦ ε (ProEtale.lowerStar Ab.{u + 1} f) ≫
      (ProEtale.lowerStar Ab.{u + 1} f).map g)
    (one_comp_map_finiteCoefficientModEquivalenceUnitIso_hom X T)
  simp only [Functor.map_comp] at h
  rw [hR, Functor.map_comp, Functor.map_comp, hlow]
  erw [Category.id_comp]
  rw [(sheafCompose (Scheme.ProEt.topology Y)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map_comp
      (finiteCoefficientModEquivalenceUnitIso Y T).hom,
    reassoc_of% (one_comp_map_finiteCoefficientModEquivalenceUnitIso_hom Y T),
    ε_sheafCompose_forget₂_comp_map_ε_lowerStar, hΦ, hpush, Functor.map_comp, Functor.map_comp,
    hΦX, Functor.Monoidal.εIso_inv,
    CondensedRing.upperStarLowerStarAdjunction_unit_app_hom_comp_map_η_hom_assoc,
    reassoc_of% (IsMonHom.one_hom (condensedPushforwardHom (Profinite.continuousMapRingObj T) f))]
  exact (Category.assoc _ _ _).trans h

end AlgebraicGeometry.ProEtale
