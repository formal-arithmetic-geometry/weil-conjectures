/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsSMul
public import WeilConjectures.CategoryTheory.Monoidal.Rigid.TraceTransport
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit
public import WeilConjectures.PoincareDuality.Biduality.Reduction
public import WeilConjectures.SixFunctors.Etale.Derived.LocalOperatorUnit
public import WeilConjectures.TraceFormula.IntegralReductionIterate
public import WeilConjectures.TraceFormula.PointConstantModule

/-!

# The reduction modulo `ℓⁿ` on the point preserves traces

Let `s = Spec k` with `k` separably closed. The reduction modulo `ℓⁿ` on the point followed by the
derived global sections, `N ↦ RΓ(s, N_{𝒪_E ⧸ ℓⁿ})`
(`ProEtale.CondensedRing.PadicIntegersRingObj.pointReduction`), carries the categorical trace of
an endomorphism of a dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧`, a scalar `a ∈ 𝒪_E`, to the trace of the
corresponding endomorphism in `D(𝒪_E ⧸ ℓⁿ)`, the scalar `a mod ℓⁿ`
(`ProEtale.CondensedRing.PadicIntegersRingObj.trace_eq_algebraMap_of_pointReduction`).

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'
  pointConstantModuleMonoidal

section SepClosed

variable [IsSepClosed k]

variable (k) in
/-- The reduction modulo `ℓⁿ` on the point, read in `D(𝒪_E ⧸ ℓⁿ)`, is the sections over the point
of the reduction in the ambient derived category of module objects over `(𝒪_E ⧸ ℓⁿ)̲`. -/
noncomputable def pointReductionSectionsIso :
    pointReduction ℓ k E n ≅
      integersModPowReductionAmbient ℓ E n (point k) ⋙
        (pointModuleSections ℓ k E n).mapDerivedCategory :=
  Functor.isoWhiskerRight
      (boundedConstructibleIntegersModPowReductionCompatibility (point k).left ℓ E.1 n)
      ((pointModIntegersModPowEquivalence ℓ k E n).functor.mapDerivedCategory ⋙
        R(ν_*((point k).left)[ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)]) ⋙
        Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
          (point k).left) ≪≫
    Functor.isoWhiskerLeft (integersModPowReductionAmbient ℓ E n (point k))
      (Functor.isoWhiskerLeft (pointModIntegersModPowEquivalence ℓ k E n).functor.mapDerivedCategory
          (comparisonLowerStarCompRightDerivedGlobalSectionsIso _ (point k).left ≪≫
            (Sheaf.Γ (Scheme.ProEt.topology (point k).left)
              (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))
              ).rightDerivedFunctorIsoMapDerivedCategory) ≪≫
        Functor.mapDerivedCategoryCompIso _ _ ≪≫
        Functor.mapDerivedCategoryNatIso (pointModuleSectionsIso ℓ k E n).symm)

variable (k) in
/-- The counit `c RΓ(s, K) ⟶ K` of the derived adjunction between constant module objects and
sections over the point. -/
noncomputable def pointSectionsCounit :
    (pointModuleSections ℓ k E n).mapDerivedCategory ⋙
        (pointConstantModule ℓ k E n).leftDerivedFunctor ⟶ 𝟭 _ :=
  Functor.whiskerLeft _ (pointConstantModule ℓ k E n).leftDerivedFunctorIsoMapDerivedCategory.hom ≫
    (Functor.mapDerivedCategoryCompIso _ _).hom ≫
    Functor.mapDerivedCategoryNatTrans (pointConstantModuleAdjunction ℓ k E n).counit ≫
    (Functor.mapDerivedCategoryIdIso _).hom

variable (k) in
/-- The comparison `c RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ⟶ N ⊗ᴸ (𝒪_E ⧸ ℓⁿ)̲` between the constant module objects
on the sections of the reduction and the reduction, given by the counit of `c ⊣ Γ(s, -)`. -/
noncomputable def pointReductionCounit :
    pointReduction ℓ k E n ⋙ (pointConstantModule ℓ k E n).leftDerivedFunctor ⟶
      integersModPowReductionAmbient ℓ E n (point k) :=
  Functor.whiskerRight (pointReductionSectionsIso ℓ k E n).hom _ ≫
    Functor.whiskerLeft (integersModPowReductionAmbient ℓ E n (point k))
      (pointSectionsCounit ℓ k E n)

instance isIso_pointReductionCounit_app
    (N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧) :
    IsIso ((pointReductionCounit ℓ k E n).app N) := by
  have hfp (m : ℤ) : IsIso ((pointConstantModuleAdjunction ℓ k E n).counit.app
      ((DerivedCategory.homologyFunctor _ m).obj
        ((boundedConstructibleIntegersModPowReduction (point k).left ℓ E.1 n ⋙
          (boundedConstructible _).ι).obj N))) := by
    obtain ⟨p, q, g, ⟨e⟩⟩ := isFinitelyPresented_upperStar_of_isConstructibleModuleObject
      (Profinite.integersModPowRingObj ℓ E.1 n) (Field.toIsField k) IsField.isSepClosed_toField
      (((mem_boundedConstructible_iff _ _).1
        ((boundedConstructibleIntegersModPowReduction (point k).left ℓ E.1 n).obj N).property).2 m)
      (𝟙 _)
    exact isIso_pointConstantModuleAdjunction_counit_app ℓ k E n
      ⟨p, q, g, ⟨((upperStarId _ _).app _).symm ≪≫ e⟩⟩
  have hA : IsIso ((Functor.mapDerivedCategoryNatTrans
      (pointConstantModuleAdjunction ℓ k E n).counit).app
        ((integersModPowReductionAmbient ℓ E n (point k)).obj N)) :=
    Functor.isIso_mapDerivedCategoryNatTrans_app _ _ fun m ↦
      NatTrans.isIso_app_of_iso _ ((DerivedCategory.homologyFunctor _ m).mapIso
        ((boundedConstructibleIntegersModPowReductionCompatibility (point k).left ℓ E.1 n).app
          N).symm)
  dsimp only [pointReductionCounit, pointSectionsCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

/-! ### Scalars -/

variable (k) in
/-- The `𝒪_E`-linear structure on `𝒪̲_E`-module objects on the point, `a` acting through the
constant global section `a`. -/
noncomputable abbrev pointModIntegralLinear : Linear (integers ℓ E.1) (PointModIntegral ℓ k E) :=
  modLinear (Profinite.padicIntegersRingObj ℓ E.1) (padicIntegersConstRingHom ℓ E) (point k).left

/-- The constant global sections `𝒪_E ⧸ ℓⁿ →+* Γ (𝒪_E ⧸ ℓⁿ)̲` of the condensed ring
`(𝒪_E ⧸ ℓⁿ)̲`, from the universe-lifted coefficient ring. -/
noncomputable def integersModPowCoeffConstRingHom :
    integersModPowCoeff.{u} ℓ E.1 n →+* MonObj.Γ (Profinite.integersModPowRingObj.{u} ℓ E.1 n) :=
  (Profinite.continuousMapConstRingHom (PadicAlgCl.integersModPow ℓ E.1 n)).comp
    ULift.ringEquiv.toRingHom

variable (k) in
/-- The `𝒪_E ⧸ ℓⁿ`-linear structure on `(𝒪_E ⧸ ℓⁿ)̲`-module objects on the point. -/
noncomputable abbrev pointModIntegersModPowLinear :
    Linear (integersModPowCoeff.{u} ℓ E.1 n) (PointModIntegersModPow ℓ k E n) :=
  modLinear (Profinite.integersModPowRingObj ℓ E.1 n) (integersModPowCoeffConstRingHom ℓ E n)
    (point k).left

omit [Fact ℓ.Prime] [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- A linear functor followed by a conjugation sends the scalar `r` to the scalar `r`. -/
private lemma conjRingEquiv_mapEndRingHom_asHom {R : Type*} [Ring R] {C D : Type*} [Category C]
    [Category D] [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] (F : C ⥤ D)
    [F.Additive] [F.Linear R] {X : C} {Y : D} (α : F.obj X ≅ Y) {x : End X} {r : R}
    (hx : x.asHom = r • 𝟙 X) : (α.conjRingEquiv (F.mapEndRingHom X x)).asHom = r • 𝟙 Y := by
  rw [Iso.conjRingEquiv_apply]
  change α.inv ≫ F.map x.asHom ≫ α.hom = _
  rw [hx, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

omit [IsSepClosed k] [Fact (ringChar k).Prime] in
/-- The integral scalar `a` on the unit of `Dᵇc(s)⟦𝒪_E⟧` is the multiplication by `a` in the
ambient derived category. -/
lemma ι_map_integersUnitEndRingHom (a : integers ℓ E.1) :
    letI := pointModIntegralLinear ℓ k E
    (boundedConstructible _).ι.map (integersUnitEndRingHom ℓ k E a).asHom = a • 𝟙 _ := by
  let := pointModIntegralLinear ℓ k E
  have hx : (pointIntegersUnitEndRingHom ℓ k E a).asHom = a • 𝟙 _ := by
    rw [Mod.linearOfRingHom_smul_id]
    exact Mod.regularEndRingHom_asHom _
  have h₁ := congrArg End.asHom (RingEquiv.apply_symm_apply (RingEquiv.ofBijective
    ((ObjectProperty.ι _).mapEndRingHom
      (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)))
    ((ObjectProperty.fullyFaithfulι _).mulEquivEnd _).bijective)
    ((asIso (Functor.LaxMonoidal.ε
      (DerivedCategory.Qh (C := PointModIntegral ℓ k E)))).symm.conjRingEquiv
      ((pointSingleFunctorIntegral ℓ k E).mapEndRingHom _ (pointIntegersUnitEndRingHom ℓ k E a))))
  exact h₁.trans (conjRingEquiv_mapEndRingHom_asHom (pointSingleFunctorIntegral ℓ k E) _ hx)

omit [IsSepClosed k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The reduction modulo `ℓⁿ` of module objects sends the multiplication by `a ∈ 𝒪_E` to the
multiplication by `a mod ℓⁿ`. -/
lemma extendScalars_integersModPowReduction_map_smul_id (X : PointModIntegral ℓ k E)
    (a : integers ℓ E.1) :
    letI := pointModIntegralLinear ℓ k E
    letI := pointModIntegersModPowLinear ℓ k E n
    (Mod.extendScalars (integersModPowReduction (point k).left ℓ E.1 n)).map (a • 𝟙 X) =
      integersModPowCoeffMk ℓ E n a • 𝟙 _ := by
  let := pointModIntegralLinear ℓ k E
  let := pointModIntegersModPowLinear ℓ k E n
  have h : (constRingHom (Profinite.padicIntegersRingObj ℓ E.1) (padicIntegersConstRingHom ℓ E)
      (point k).left a).hom ≫ integersModPowReduction (point k).left ℓ E.1 n =
      (constRingHom (Profinite.integersModPowRingObj ℓ E.1 n)
        (integersModPowCoeffConstRingHom ℓ E n) (point k).left
          (integersModPowCoeffMk ℓ E n a)).hom := by
    rw [constRingHom_hom, constRingHom_hom, Category.assoc, ← Functor.map_comp,
      ← MonObj.Γ.map_hom, Γ_map_padicIntegersConstRingHom_reduction]
    rfl
  rw [Mod.linearOfRingHom_smul_id, Mod.linearOfRingHom_smul_id,
    Mod.extendScalars_map_smulNatTrans_app, h]

omit [IsSepClosed k] [Fact (ringChar k).Prime] in
/-- The reduction sends the integral scalar `a` on the unit to the multiplication by `a mod ℓⁿ`. -/
lemma integersModPowReductionAmbient_map_integersUnitEndRingHom (a : integers ℓ E.1) :
    letI := pointModIntegersModPowLinear ℓ k E n
    (integersModPowReductionAmbient ℓ E n (point k)).map (integersUnitEndRingHom ℓ k E a).asHom =
      integersModPowCoeffMk ℓ E n a • 𝟙 _ := by
  let := pointModIntegralLinear ℓ k E
  let := pointModIntegersModPowLinear ℓ k E n
  exact (congrArg L(Mod.extendScalars (integersModPowReduction (point k).left ℓ E.1 n)).map
    (ι_map_integersUnitEndRingHom ℓ E a)).trans
      (Functor.leftDerivedFunctor_map_smul_id (integersModPowCoeffMk ℓ E n) _
        (extendScalars_integersModPowReduction_map_smul_id ℓ E n) _ a)

omit [IsSepClosed k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The sections over the point are `𝒪_E ⧸ ℓⁿ`-linear. -/
lemma pointModuleSections_linear :
    letI := pointModIntegersModPowLinear ℓ k E n
    (pointModuleSections ℓ k E n).Linear (integersModPowCoeff.{u} ℓ E.1 n) := by
  let := pointModIntegersModPowLinear ℓ k E n
  have key (N : PointModIntegersModPow ℓ k E n) (t : integersModPowCoeff.{u} ℓ E.1 n) :
      (pointModuleSections ℓ k E n).map (t • 𝟙 N) = t • 𝟙 _ := by
    ext x
    rw [Mod.linearOfRingHom_smul_id]
    exact (finiteCoefficientModEquivalence_smul (point k).left (PadicAlgCl.integersModPow ℓ E.1 n)
      N _ t.down x).symm
  refine ⟨fun {M N} f t ↦ ?_⟩
  have hf : t • f = f ≫ (t • 𝟙 N) := by rw [Linear.comp_smul, Category.comp_id]
  rw [hf, Functor.map_comp, key, Linear.comp_smul, Category.comp_id]

omit [Fact ℓ.Prime] [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- If `P ≅ F ⋙ S` with `S` linear and `F` sends `x` to the scalar `r`, then so does `P`. -/
private lemma map_comp_eq_smul_of_iso {R : Type*} [Ring R] {C A D : Type*} [Category C]
    [Category A] [Category D] [Preadditive A] [Preadditive D] [Linear R A] [Linear R D]
    {P : C ⥤ D} {F : C ⥤ A} {S : A ⥤ D} [S.Additive] [S.Linear R] (ψ : P ≅ F ⋙ S) {X : C}
    (x : X ⟶ X) (r : R) (hx : F.map x = r • 𝟙 _) {Y : D} (φ : P.obj X ⟶ Y) :
    P.map x ≫ φ = r • φ := by
  have h₁ : P.map x = ψ.hom.app X ≫ (F ⋙ S).map x ≫ ψ.inv.app X := by
    rw [← NatTrans.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  have h₂ : (F ⋙ S).map x = r • 𝟙 ((F ⋙ S).obj X) := by
    rw [Functor.comp_map, hx, Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl
  rw [h₁, h₂, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.smul_comp,
    Iso.hom_inv_id_app, Category.id_comp]

omit [Fact (ringChar k).Prime] in
/-- The reduction on the point sends the scalar `a ∈ 𝒪_E` on the unit to the scalar
`a mod ℓⁿ`. -/
lemma pointReduction_map_integersUnitEndRingHom_comp (a : integers ℓ E.1)
    {Y : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))}
    (φ : (pointReduction ℓ k E n).obj (𝟙_ _) ⟶ Y) :
    (pointReduction ℓ k E n).map (integersUnitEndRingHom ℓ k E a).asHom ≫ φ =
      integersModPowCoeffMk ℓ E n a • φ := by
  let := pointModIntegersModPowLinear ℓ k E n
  have := pointModuleSections_linear ℓ E n (k := k)
  exact map_comp_eq_smul_of_iso (pointReductionSectionsIso ℓ k E n) _ _
    (integersModPowReductionAmbient_map_integersUnitEndRingHom ℓ E n a) φ

omit [IsSepClosed k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- Composing with the scalar `c` on the unit of `D(R)` is multiplying by `c`. -/
lemma _root_.DerivedCategory.comp_algebraMap_tensorUnit {R : Type (u + 1)} [CommRing R] (c : R)
    {Y : DerivedCategory (ModuleCat.{u + 1} R)} (φ : Y ⟶ 𝟙_ _) :
    φ ≫ (algebraMap R (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} R)))) c).asHom = c • φ := by
  rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom, Linear.comp_smul,
    Category.comp_id]

variable (k) in
/-- The reduction on the point sends the unit to the unit. -/
noncomputable def pointReductionUnitIso :
    (pointReduction ℓ k E n).obj (𝟙_ _) ≅
      𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))) :=
  (Etale.rightDerivedGlobalSections _ (point k).left).mapIso
      (etaleReductionUnitIso ℓ E.1 n (point k)) ≪≫
    Etale.rightDerivedGlobalSectionsUnitIsoOfIsSepClosed (integersModPowCoeff.{u} ℓ E.1 n) k

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] in
/-- The derived constant module objects are faithful on the endomorphisms of the unit. -/
lemma injective_leftDerivedPointConstantModule_unitEnd :
    letI := leftDerivedPointConstantModuleBraided ℓ k E n
    Function.Injective fun t : 𝟙_ (DerivedCategory (ModuleCat.{u + 1}
        (integersModPowCoeff.{u} ℓ E.1 n))) ⟶ 𝟙_ _ ↦
      Functor.LaxMonoidal.ε (pointConstantModule ℓ k E n).leftDerivedFunctor ≫
        (pointConstantModule ℓ k E n).leftDerivedFunctor.map t ≫
          Functor.OplaxMonoidal.η (pointConstantModule ℓ k E n).leftDerivedFunctor :=
  fun t t' h ↦ (pointConstantModule ℓ k E n).leftDerivedFunctor.map_injective (by
    simpa only [cancel_epi, cancel_mono] using h)

end SepClosed

omit [Fact (ringChar k).Prime] in
/-- **The reduction modulo `ℓⁿ` carries integral traces on the point to traces modulo `ℓⁿ`**: if
an isomorphism `RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ≅ M` intertwines the reduction of an endomorphism `f` of a
dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧` with an endomorphism `g` of a dualizable `M ∈ D(𝒪_E ⧸ ℓⁿ)`, and the
trace of `f` is the scalar `a ∈ 𝒪_E`, then the trace of `g` is the reduction of `a` modulo `ℓⁿ`. -/
theorem trace_eq_algebraMap_of_pointReduction [IsSepClosed k]
    {N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧} [HasRightDual N]
    {M : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))} [HasRightDual M]
    (f : N ⟶ N) (g : M ⟶ M) (e : (pointReduction ℓ k E n).obj N ≅ M)
    (h : (pointReduction ℓ k E n).map f ≫ e.hom = e.hom ≫ g) (a : integers ℓ E.1)
    (ha : trace f = (integersUnitEndRingHom ℓ k E a).asHom) :
    trace g = (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
      (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
      (integersModPowCoeffMk ℓ E n a)).asHom := by
  let := leftDerivedIntegersModPowReductionBraided ℓ E n (point k)
  let := leftDerivedPointConstantModuleBraided ℓ k E n
  have hγ : (pointReduction ℓ k E n).map (integersUnitEndRingHom ℓ k E a).asHom ≫
      (pointReductionUnitIso ℓ k E n).hom = (pointReductionUnitIso ℓ k E n).hom ≫
        (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom :=
    (pointReduction_map_integersUnitEndRingHom_comp ℓ E n a _).trans
      (DerivedCategory.comp_algebraMap_tensorUnit _ _).symm
  have h₁ := MonoidalCategory.trace_transport (integersModPowReductionAmbient ℓ E n (point k))
    (pointConstantModule ℓ k E n).leftDerivedFunctor (pointReduction ℓ k E n)
    (pointReductionCounit ℓ k E n) f g e h
  have h₂ := MonoidalCategory.unit_transport (integersModPowReductionAmbient ℓ E n (point k))
    (pointConstantModule ℓ k E n).leftDerivedFunctor (pointReduction ℓ k E n)
    (pointReductionCounit ℓ k E n) (integersUnitEndRingHom ℓ k E a).asHom _
    (pointReductionUnitIso ℓ k E n) hγ
  exact injective_leftDerivedPointConstantModule_unitEnd ℓ E n (h₁.trans ((congrArg
    (fun x ↦ Functor.LaxMonoidal.ε (integersModPowReductionAmbient ℓ E n (point k)) ≫
      (integersModPowReductionAmbient ℓ E n (point k)).map x ≫
        Functor.OplaxMonoidal.η (integersModPowReductionAmbient ℓ E n (point k))) ha).trans h₂))

omit [Fact (ringChar k).Prime] in
/-- If an isomorphism `RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ≅ M` intertwines the reduction of an endomorphism `f`
of a dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧` with an endomorphism `g` of a dualizable `M ∈ D(𝒪_E ⧸ ℓⁿ)`,
then the trace of `f` is a scalar `a ∈ 𝒪_E` and the trace of `g` is its reduction modulo `ℓⁿ`. -/
theorem exists_trace_eq_and_trace_eq_of_pointReduction [IsSepClosed k]
    {N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧} [HasRightDual N]
    {M : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))} [HasRightDual M]
    (f : N ⟶ N) (g : M ⟶ M) (e : (pointReduction ℓ k E n).obj N ≅ M)
    (h : (pointReduction ℓ k E n).map f ≫ e.hom = e.hom ≫ g) :
    ∃ a : integers ℓ E.1, trace f = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace g = (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
        (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
        (integersModPowCoeffMk ℓ E n a)).asHom := by
  obtain ⟨a, ha⟩ := surjective_integersUnitEndRingHom ℓ k E (End.of (trace f))
  replace ha : trace f = (integersUnitEndRingHom ℓ k E a).asHom := by rw [ha]
  exact ⟨a, ha, trace_eq_algebraMap_of_pointReduction ℓ E n f g e h a ha⟩

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
