/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTensorUnitLevels
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTensorUnitLevelIso
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPureModel
public import WeilConjectures.AlgebraicGeometry.System.SystemEvaluationFlat
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorSection

/-!
# The level unit constraint on unit scalar chain maps

A chain map `ev_n O ⊗ X ⟶ X` out of the total tensor product with the level `n` evaluation of the
coefficient complex is *unit scalar* (`IsUnitScalar`) if it sends `1 ⊗ x` to `x`. Unit scalar
chain maps are unique (`IsUnitScalar.ext`) and compatible with chain isomorphisms
(`IsUnitScalar.conj`). If `X` is K-flat and isomorphic to the level `n` evaluation of a K-flat
complex of strict systems with flat terms, the level unit constraint `levelTensorUnitIso` at `X`
is, through the total-tensor model, the localization of any unit scalar chain map
(`levelTensorUnitIso_hom_app_Q_of_isUnitScalar`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Opposite

namespace WeilConjectures.SemilinearSections

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{u + 1})

/-- Pure tensors are linear in the first factor. -/
theorem tensorSection_smul_left (M N : Mod.{u + 1, u, u + 1} J R) (U : Cᵒᵖ)
    (b : R.obj.obj U) (x : M.val.obj U) (y : N.val.obj U) :
    tensorSection.{u + 1, u, u + 1} J R M N U (b • x) y =
      b • tensorSection.{u + 1, u, u + 1} J R M N U x y := by
  unfold tensorSection
  erw [← TensorProduct.smul_tmul', map_smul, map_smul]

end WeilConjectures.SemilinearSections

namespace CategoryTheory.Functor

variable {𝒟 : Type*} [Category* 𝒟]

/-- Transport of a computation of a natural transformation `λ : T(U, -) ⟶ 𝟭` along isomorphisms
`e : X ≅ Y` and `f : Y ≅ Z`, and along a morphism `cm` compatible with `e` through `tX`, `tY`. -/
lemma unitor_transport (T : 𝒟 × 𝒟 ⥤ 𝒟) {U V X Y Z A B : 𝒟}
    (ε : (curry.obj T).obj U ⟶ 𝟭 𝒟) (lu : V ⟶ U) (e : X ≅ Y) (f : Y ≅ Z)
    (tX : A ⟶ T.obj (V, X)) (tY : B ⟶ T.obj (V, Y)) (cm : A ⟶ B) (q : B ⟶ Y)
    (hc : cm ≫ tY = tX ≫ T.map (Prod.mkHom (𝟙 V) e.hom))
    (hq : tY ≫ T.map (Prod.mkHom lu f.hom) ≫ ε.app Z ≫ f.inv = q) :
    tX ≫ T.map (Prod.mkHom lu (𝟙 X)) ≫ ε.app X = cm ≫ q ≫ e.inv := by
  have h₁ := ε.naturality f.hom
  have h₂ := ε.naturality e.hom
  dsimp at h₁ h₂
  have hs (a : V ⟶ U) (b : Y ⟶ Z) :
      T.map (Prod.mkHom a b) = T.map (Prod.mkHom a (𝟙 Y)) ≫ T.map (Prod.mkHom (𝟙 U) b) := by
    rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  have hs' (a : V ⟶ U) (b : X ⟶ Y) :
      T.map (Prod.mkHom (𝟙 V) b) ≫ T.map (Prod.mkHom a (𝟙 Y)) =
        T.map (Prod.mkHom a (𝟙 X)) ≫ T.map (Prod.mkHom (𝟙 U) b) := by
    rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp]
    simp
  rw [← hq, hs]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, Iso.hom_inv_id_assoc, reassoc_of% hc, reassoc_of% hs', reassoc_of% h₂,
    Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The level `n` evaluation of the coefficient complex `unitComplex`. -/
abbrev levelUnitComplex (S : Scheme.{u}) (n : ℕ) :
    CochainComplex (SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)) ℤ :=
  ((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj (unitComplex l E S)

/-- A chain map `ev_n O ⊗ X ⟶ X` out of the total tensor product is *unit scalar* if it sends
the pure tensor `1 ⊗ x` to `x`, for every section `x` of every term of `X`. -/
def IsUnitScalar (S : Scheme.{u}) (n : ℕ)
    {X : CochainComplex (SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)) ℤ}
    (φ : (SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)).obj (levelUnitComplex l E S n, X) ⟶ X) : Prop :=
  ∀ (k : ℤ) (hk : 0 + k = k) (U : S.ProEtᵒᵖ) (x : (X.X k).val.obj U),
    (φ.f k).val.app U
      ((SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
        (SpTowerShriek.B l E S n) (levelUnitComplex l E S n) X 0 k k hk).val.app U
        (SemilinearSections.tensorSection.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
          (SpTowerShriek.B l E S n)
          ((SpTowerShriek.ev l E S n).obj ((unitComplex l E S).X 0)) (X.X k) U
          ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop))
              (1 : (systemRing l E S).obj.obj (op (n, U.unop)))) x)) = x

/-- Unit scalar chain maps are unique: maps out of the total tensor product with the level unit
complex are determined by their values on the pure tensors `1 ⊗ x`. -/
theorem IsUnitScalar.ext {S : Scheme.{u}} {n : ℕ}
    {X : CochainComplex (SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)) ℤ}
    {φ ψ : (SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)).obj (levelUnitComplex l E S n, X) ⟶ X}
    (hφ : IsUnitScalar l E S n φ) (hψ : IsUnitScalar l E S n ψ) : φ = ψ := by
  ext k : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = k := by simpa using hpq
    apply SpTowerProjection.ordinaryTensor_hom_ext
    intro U s x
    let s₁ : ((SpTowerShriek.ev l E S n).obj ((unitComplex l E S).X 0)).val.obj U :=
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop))
          (1 : (systemRing l E S).obj.obj (op (n, U.unop)))
    obtain ⟨a, rfl⟩ : ∃ a : (SpTowerShriek.B l E S n).obj.obj U, s = a • s₁ := by
      refine ⟨(HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (coefficient S (Arings l E S))).hom.val.app (op (n, U.unop)) s, ?_⟩
      have e₁ : (HomologicalComplex.singleObjXSelf (.up ℤ) 0
          (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop))
          ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (coefficient S (Arings l E S))).hom.val.app (op (n, U.unop)) s) = s := by
        rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
          ← SheafOfModules.comp_val, Iso.hom_inv_id]
        rfl
      have e₂ (c : (systemRing l E S).obj.obj (op (n, U.unop))) :
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop)) c =
          c • (HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop))
              (1 : (systemRing l E S).obj.obj (op (n, U.unop))) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      refine e₁.symm.trans ((e₂ _).trans ?_)
      exact (SemilinearSections.evaluation_smul_apply.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
        (SpTowerShriek.B l E S) (SpTowerShriek.tau l E S) n ((unitComplex l E S).X 0) U _
        _).symm
    have h₁ (χ : (SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
        (SpTowerShriek.B l E S n)).obj (levelUnitComplex l E S n, X) ⟶ X)
        (hχ : IsUnitScalar l E S n χ) :
        (SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
          (SpTowerShriek.B l E S n) (levelUnitComplex l E S n) X 0 q q hpq ≫ χ.f q).val.app U
          (SemilinearSections.tensorSection.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
            (SpTowerShriek.B l E S n)
            ((SpTowerShriek.ev l E S n).obj ((unitComplex l E S).X 0)) (X.X q) U (a • s₁) x) =
          a • x := by
      rw [SemilinearSections.tensorSection_smul_left, map_smul]
      exact congrArg (a • ·) (hχ q hpq U x)
    exact (h₁ φ hφ).trans (h₁ ψ hψ).symm
  · let := SheafOfModules.isMonoidal_W_independentCoefficients (SpTowerShriek.B l E S n)
    let := SheafOfModules.monoidalCategory (SpTowerShriek.B l E S n)
    let := SheafOfModules.preservesZeroMorphisms_curriedTensor_independentCoefficients
      (SpTowerShriek.B l E S n)
    have hz : Limits.IsZero ((levelUnitComplex l E S n).X p) :=
      Functor.map_isZero (SpTowerShriek.ev l E S n)
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (coefficient S (Arings l E S)) p hp)
    exact ((MonoidalCategory.curriedTensor _).map_isZero hz).obj _ |>.eq_of_src _ _

/-- Unit scalar chain maps are compatible with chain isomorphisms. -/
theorem IsUnitScalar.conj {S : Scheme.{u}} {n : ℕ}
    {X Y : CochainComplex (SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)) ℤ} (g : X ≅ Y)
    {φ : (SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)).obj (levelUnitComplex l E S n, Y) ⟶ Y}
    (hφ : IsUnitScalar l E S n φ) :
    IsUnitScalar l E S n ((SemilinearSections.totalTensor.{u + 1, u, u + 1}
      (Scheme.ProEt.topology S) (SpTowerShriek.B l E S n)).map (Prod.mkHom (𝟙 _) g.hom) ≫
        φ ≫ g.inv) := by
  intro k hk U x
  let := SheafOfModules.isMonoidal_W_independentCoefficients (SpTowerShriek.B l E S n)
  let := SheafOfModules.monoidalCategory (SpTowerShriek.B l E S n)
  have h₁ : SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n) (levelUnitComplex l E S n) X 0 k k hk ≫
        ((SemilinearSections.totalTensor.{u + 1, u, u + 1}
          (Scheme.ProEt.topology S) (SpTowerShriek.B l E S n)).map
            (Prod.mkHom (𝟙 _) g.hom)).f k =
      SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
          (SpTowerShriek.B l E S n) (𝟙 _) (g.hom.f k) ≫
        SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
          (SpTowerShriek.B l E S n) (levelUnitComplex l E S n) Y 0 k k hk := by
    simp only [SemilinearSections.tensorSummand, SemilinearSections.totalTensor,
      WeilConjectures.coefficientTotalTensor, SemilinearSections.ordinaryTensorHom,
      Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    erw [HomologicalComplex.ι_mapBifunctorMap]
    simp [MonoidalCategory.id_tensorHom]
  have key := congrArg (fun t ↦ t ≫ φ.f k ≫ g.inv.f k) h₁
  simp only [Category.assoc] at key
  have key' := congrArg (fun t ↦ t.val.app U
    (SemilinearSections.tensorSection.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n) ((SpTowerShriek.ev l E S n).obj ((unitComplex l E S).X 0))
      (X.X k) U ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop))
          (1 : (systemRing l E S).obj.obj (op (n, U.unop)))) x)) key
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ConcreteCategory.comp_apply] at key'
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  rw [key']
  erw [SpTowerProjection.ordinaryTensorHom_tensorSection]
  erw [hφ k hk U ((g.hom.f k).val.app U x)]
  rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
    ← HomologicalComplex.comp_f, Iso.hom_inv_id]
  rfl

/-- The chain map of `exists_tensorUnitIso_levelModel` is unit scalar. -/
theorem isUnitScalar_of_smul {S : Scheme.{u}} {n : ℕ}
    {P : CochainComplex (SpTowerShriek.S l E S) ℤ}
    {m : (SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
        (SpTowerShriek.B l E S n)).obj
          (levelUnitComplex l E S n,
            ((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P) ⟶
        ((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P}
    (hm : ∀ (k : ℤ) (hk : 0 + k = k) (U : S.ProEtᵒᵖ)
          (a : (systemRing l E S).obj.obj (op (n, U.unop))) (x : (P.X k).val.obj (op (n, U.unop))),
        (m.f k).val.app U
          ((SemilinearSections.tensorSummand.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
            (SpTowerShriek.B l E S n)
            (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj (unitComplex l E S))
            (((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P) 0 k k hk).val.app U
            (SemilinearSections.tensorSection.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
              (SpTowerShriek.B l E S n)
              ((SpTowerShriek.ev l E S n).obj ((unitComplex l E S).X 0))
              ((SpTowerShriek.ev l E S n).obj (P.X k)) U
              ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
                (coefficient S (Arings l E S))).inv.val.app (op (n, U.unop)) a) x)) =
          (a • x : (P.X k).val.obj (op (n, U.unop)))) :
    IsUnitScalar l E S n m := by
  intro k hk U x
  have h := hm k hk U 1 x
  rw [one_smul] at h
  exact h

/-- **The level unit constraint on unit scalar chain maps.** Let `X` be a K-flat complex at
level `n` which is isomorphic to the level `n` evaluation of a K-flat complex of strict systems
with flat terms. Through the total-tensor model of the level tensor product and `levelUnitIso`,
the level unit constraint at `X` is the localization of any unit scalar chain map
`ev_n O ⊗ X ⟶ X`. -/
theorem levelTensorUnitIso_hom_app_Q_of_isUnitScalar (b : SpTowerShriek.Base l E)
    (S : Scheme.{u}) (n : ℕ)
    {L : proEtaleDerivedCategory S (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E S}
    (adj : L ⊣ SpTowerShriek.Ev l E S n) [IsIso adj.unit]
    (P : CochainComplex (SpTowerShriek.S l E S) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := coefficientSequenceTopology (Scheme.ProEt.topology S)) (R := systemRing l E S) P)
    (hPf : SemilinearSections.flatTerms.{u + 1, u, u + 1}
      (coefficientSequenceTopology (Scheme.ProEt.topology S)) (systemRing l E S) P)
    {X : CochainComplex (SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)) ℤ}
    (hX : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := Scheme.ProEt.topology S) (R := SpTowerShriek.B l E S n) X)
    (g : X ≅ ((SpTowerShriek.ev l E S n).mapHomologicalComplex (.up ℤ)).obj P)
    {φ : (SemilinearSections.totalTensor.{u + 1, u, u + 1} (Scheme.ProEt.topology S)
      (SpTowerShriek.B l E S n)).obj (levelUnitComplex l E S n, X) ⟶ X}
    (hφ : IsUnitScalar l E S n φ) :
    (SemilinearSections.tensorModelIso.{u + 1, u, u + 1} _ _ ((b.calculus S).levelClosed n)
        ((b.calculus S).levelTensorModels n) (levelUnitComplex l E S n) X
        (((b.calculus S).tensorEvaluationModel n).kflat _ (unitComplex_isKFlat l E b S)
          (unitComplex_flatTerms l E S)) hX).hom ≫
      ((b.calculus S).levelClosed n).tensor.map
        (Prod.mkHom (levelUnitIso l E S n).inv (𝟙 _)) ≫
      (levelTensorUnitIso l E b S n adj).hom.app (DerivedCategory.Q.obj X) =
    DerivedCategory.Q.map φ := by
  obtain ⟨m, hm, hQ⟩ := exists_tensorUnitIso_levelModel l E b S n P hP hPf
  obtain rfl := hφ.ext l E ((isUnitScalar_of_smul l E hm).conj l E g)
  rw [ev_map_tensorUnitIso_hom_app l E b S n adj, Category.assoc] at hQ
  erw [Iso.inv_hom_id_app_assoc] at hQ
  rw [Functor.map_comp, Functor.map_comp]
  refine Functor.unitor_transport _ _ _ (DerivedCategory.Q.mapIso g)
    ((Functor.mapDerivedCategoryFactors (SpTowerShriek.ev l E S n)).app P).symm _ _ _ _ ?_ hQ
  have h := ((b.calculus S).levelTensorModels n).comparison.hom.naturality
    (X := (⟨levelUnitComplex l E S n, ((b.calculus S).tensorEvaluationModel n).kflat _
      (unitComplex_isKFlat l E b S) (unitComplex_flatTerms l E S)⟩, ⟨X, hX⟩))
    (Y := (⟨levelUnitComplex l E S n, ((b.calculus S).tensorEvaluationModel n).kflat _
      (unitComplex_isKFlat l E b S) (unitComplex_flatTerms l E S)⟩,
      ⟨_, ((b.calculus S).tensorEvaluationModel n).kflat _ hP hPf⟩))
    (Prod.mkHom (𝟙 _) (ObjectProperty.homMk g.hom))
  simp only [Functor.comp_map, Functor.prod_map, CategoryTheory.Functor.map_id] at h
  exact h

end AlgebraicGeometry.ProEtale.SpTowerCalculus
