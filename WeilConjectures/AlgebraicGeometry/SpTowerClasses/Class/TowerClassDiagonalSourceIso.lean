/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonalSourceLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.PowerSystemOrdinaryCokernel
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.TowerReductionMateInvertible
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Finite
public import WeilConjectures.AlgebraicGeometry.SemilinearScalarExtensionBasisIso
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Scalar.TowerScalarExtensionExact
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTensorGeometryExistence

/-!
# The supported source of the diagonal is `Δ_* O_E`

Let `Δ : P ⟶ P ×_S P` be the diagonal of the projective line, `θ : Δ_* ℤ ⟶ Δ_* O_E` the map of
towers given by the supported quotient maps and `a : E(ord(Δ_* ℤ)) ⟶ Δ_* O_E` the ordinary map
adjoint to `θ`. We show that `a` is an isomorphism and deduce the tower diagonal class.

For a basis `b` of `O_E/ℓ^{n+1}` over `ℤ/ℓ^{n+1}`, the map `ord(Δ_* ℤ)_n^ι ⟶ (Δ_* O_E)_n`,
`y ↦ ∑ i, b i • θ'(y i)`, is an isomorphism, because both sides are cokernels of `ℓ^{n+1}` on
`(Δ_* ℤ)^ι`: the target through the basis presentation of `O_E/ℓ^{n+1}` on `P` and the exactness of
`Δ_*`. Hence the sheafified tensor product `O_E ⊗ ord(Δ_* ℤ)` maps isomorphically to `Δ_* O_E`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerClasses.Diagonal.ofCoefficientPullback`: the tower diagonal
  class attached to a geometry of the diagonal with a normalized coefficient pullback.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.isIso_diagonalSourceBasisMap`: the levelwise basis
  map is an isomorphism.
* `AlgebraicGeometry.ProEtale.SpTowerClasses.isIso_diagonalSourceMap`: `a` is an isomorphism.
* `AlgebraicGeometry.ProEtale.SpTowerClasses.nonempty_diagonal`: every geometry of the diagonal
  carries a tower diagonal class for normalized Chern data.

## Implementation details

`Diagonal.ofCoefficientPullback` identifies the supported source with `Δ_* O_E` through the
ordinary map `a` adjoint to the supported quotient maps.
-/

@[expose] public noncomputable section
set_option autoImplicit false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

variable {l : ℕ} [Fact l.Prime] {E : Type u} [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {b : SpTowerShriek.Base l E} {S : Scheme.{u}}

/-- The scalar generator sends the integer section `k` of the level `n` ring to the integer
section `k` of `O_E/ℓ^{n+1}`. -/
theorem scalarGenerator_intCast_heq (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ)
    (k : ULift.{u + 1} ℤ) :
    HEq ((scalarGenerator l E T).val.app (op (n, U.unop))
        (k.down : ((Rrings l T).obj (op n)).obj.obj U))
      (k.down : (SpTowerShriek.B l E T n).obj.obj U) := by
  refine ((scalarGenerator_existsUnique l E T).exists.choose_spec _ _).trans ?_
  rw [map_intCast]

/-- The action of a constant `β` on the level `n` coefficient sheaf is multiplication by the
constant section `β` of the coefficient system ring. -/
theorem levelConstant_smul_coefficient (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ)
    (β : ULift.{u + 1} (SpTowerShriek.R l E n))
    (x : (SemilinearSections.systemRing.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
      (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T)).obj.obj (op (n, U.unop))) :
    levelConstant l E T n U β •
        (show ((SpTowerShriek.ev l E T n).obj (coefficient T (Arings l E T))).val.obj U from x) =
      (show ((SpTowerShriek.ev l E T n).obj (coefficient T (Arings l E T))).val.obj U from
        systemConstant l E T n U β * x) := by
  refine (SemilinearSections.evaluation_smul_apply.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
    (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T) n (coefficient T (Arings l E T)) U
      (levelConstant l E T n U β) x).trans ?_
  rfl

/-- Applying the adjoint of the coefficient pullback to `β • k` and pushing forward gives the
section `β * k` on the chart of the diagonal. -/
theorem pushEvaluation_unit_smul_heq
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ)
    (β : ULift.{u + 1} (SpTowerShriek.R l E n))
    (U : (diagonalSurface S).ProEtᵒᵖ) (k : ULift.{u + 1} ℤ) :
    HEq (((g.ordinaryPushEvaluation n).hom.app
        (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))).val.app U
        (((SpTowerShriek.ev l E (diagonalSurface S) n).map
          (g.ordinaryAdjunction.homEquiv _ _ p.iso.hom)).val.app U
          (levelConstant l E (diagonalSurface S) n U β •
            (show ((SpTowerShriek.ev l E (diagonalSurface S) n).obj (coefficient
              (diagonalSurface S) (Arings l E (diagonalSurface S)))).val.obj U from
              (scalarGenerator l E (diagonalSurface S)).val.app (op (n, U.unop))
                (k.down : ((Rrings l (diagonalSurface S)).obj (op n)).obj.obj U)))))
      ((constantSection (Scheme.ProEt.topology (ProjectiveLine S)) _ (chart (diagonalImmersion S) U)
          β : (SpTowerShriek.B l E (ProjectiveLine S) n).obj.obj (chart (diagonalImmersion S) U)) *
        (k.down : (SpTowerShriek.B l E (ProjectiveLine S) n).obj.obj
          (chart (diagonalImmersion S) U))) := by
  let W := diagonalSurface S
  let kR : ((Rrings l W).obj (op n)).obj.obj U := k.down
  let z := (scalarGenerator l E W).val.app (op (n, U.unop)) kR
  have hk : (show (SpTowerShriek.B l E W n).obj.obj U from z) =
      (k.down : (SpTowerShriek.B l E W n).obj.obj U) :=
    eq_of_heq (scalarGenerator_intCast_heq W n U k)
  refine (p.normalization n U (show (SpTowerShriek.B l E W n).obj.obj U from
      systemConstant l E W n U β * (show (SemilinearSections.systemRing.{u + 1, u, u + 1}
        (Scheme.ProEt.topology W) (SpTowerShriek.B l E W) (SpTowerShriek.tau l E W)).obj.obj
          (op (n, U.unop)) from z)) _ ?_).trans ?_
  · exact heq_of_eq (levelConstant_smul_coefficient W n U β _).symm
  · apply heq_of_eq
    change (Scheme.proEtaleConstantDirectImageMap.{u, u + 2} (diagonalImmersion S)
      CommRingCat.{u + 1} (CommRingCat.of.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))).hom.app
        U ((constantSection (Scheme.ProEt.topology W) _ U β : (SpTowerShriek.B l E W n).obj.obj U) *
          (show (SpTowerShriek.B l E W n).obj.obj U from z)) = _
    rw [map_mul, hk, map_intCast]
    congr 1
    exact ConcreteCategory.congr_hom (toSheafify_comp_proEtaleConstantDirectImageMap_app
      (diagonalImmersion S) CommRingCat.{u + 1}
        (CommRingCat.of (ULift.{u + 1} (SpTowerShriek.R l E n))) U) β

/-- The direct image of the quotient map followed by multiplication by `β` sends the constant
integral section `k` to the section `β * k` on the chart of the diagonal. -/
theorem directImageMap_comp_coefficientMul_heq (n : ℕ)
    (β : ULift.{u + 1} (SpTowerShriek.R l E n))
    (U : (diagonalSurface S).ProEtᵒᵖ) (k : ULift.{u + 1} ℤ) :
    HEq ((toSheafify (Scheme.ProEt.topology (diagonalSurface S))
        ((Functor.const (diagonalSurface S).ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S) AddCommGrpCat.{u + 1}
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫
        (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).map
          (finiteQuotient l E (ProjectiveLine S) n ≫
            coefficientMul l E (ProjectiveLine S) n β)).hom).app U k)
      ((constantSection (Scheme.ProEt.topology (ProjectiveLine S)) _ (chart (diagonalImmersion S) U)
          β : (SpTowerShriek.B l E (ProjectiveLine S) n).obj.obj (chart (diagonalImmersion S) U)) *
        (k.down : (SpTowerShriek.B l E (ProjectiveLine S) n).obj.obj
          (chart (diagonalImmersion S) U))) := by
  let P := ProjectiveLine S
  let V := chart (diagonalImmersion S) U
  have hσ := ConcreteCategory.congr_hom (toSheafify_comp_proEtaleConstantDirectImageMap_app
    (diagonalImmersion S) AddCommGrpCat.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ)) U) k
  have hL : HEq ((finiteQuotient l E P n).hom.app V
      ((toSheafify (Scheme.ProEt.topology P) ((Functor.const P.ProEtᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app V k))
      (k.down : (SpTowerShriek.B l E P n).obj.obj V) :=
    (finiteQuotient_existsUnique l E P n).exists.choose_spec _ k
  change HEq ((coefficientMul l E P n β).hom.app V ((finiteQuotient l E P n).hom.app V
    ((Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S) AddCommGrpCat.{u + 1}
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.app U
        ((toSheafify (Scheme.ProEt.topology (diagonalSurface S))
          ((Functor.const (diagonalSurface S).ProEtᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app U k)))) _
  have hσ' : (Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S)
      AddCommGrpCat.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.app U
        ((toSheafify (Scheme.ProEt.topology (diagonalSurface S))
          ((Functor.const (diagonalSurface S).ProEtᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app U k) =
      (toSheafify (Scheme.ProEt.topology P) ((Functor.const P.ProEtᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app V k := hσ
  rw [hσ']
  have hq : (show (SpTowerShriek.B l E P n).obj.obj V from (finiteQuotient l E P n).hom.app V
      ((toSheafify (Scheme.ProEt.topology P) ((Functor.const P.ProEtᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app V k)) =
      (k.down : (SpTowerShriek.B l E P n).obj.obj V) := eq_of_heq hL
  apply heq_of_eq
  rw [coefficientMul_hom_app_apply]
  change (constantSection (Scheme.ProEt.topology P) _ V β : (SpTowerShriek.B l E P n).obj.obj V) *
    (show (SpTowerShriek.B l E P n).obj.obj V from (finiteQuotient l E P n).hom.app V
      ((toSheafify (Scheme.ProEt.topology P) ((Functor.const P.ProEtᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app V k)) = _
  rw [hq]

/-- The unit of the diagonal geometry followed by the action of a constant `β` of `O_E/ℓ^{n+1}`
is the supported quotient map followed by multiplication by `β`. -/
theorem diagonalUnitTower_comp_coefficientSmul (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ)
    (β : ULift.{u + 1} (SpTowerShriek.R l E n)) :
    (diagonalUnitTower c p).app (op n) ≫ (diagonalPushLevelForgetIso c g n).hom ≫
        coefficientSmul l E (diagonalSurface S) n ((SpTowerShriek.ev l E (diagonalSurface S) n).obj
          (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) β ≫
        (diagonalPushLevelEvalIso g n).hom =
      Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S) AddCommGrpCat.{u + 1}
          (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫
        (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).map
          (finiteQuotient l E (ProjectiveLine S) n ≫
            coefficientMul l E (ProjectiveLine S) n β) := by
  apply Sheaf.hom_ext
  refine sheafify_hom_ext (Scheme.ProEt.topology (diagonalSurface S)) _ _ ?_ ?_
  · exact ObjectProperty.FullSubcategory.property _
  ext U k
  apply eq_of_heq
  refine HEq.trans (toSheafify_comp_coefficientSmul_heq_map c g n β _ _ U k _ _
    (forgetIso_diagonalUnitTower_heq c p n U k)) ?_
  exact (pushEvaluation_unit_smul_heq p n β U k).trans
    (directImageMap_comp_coefficientMul_heq n β U k).symm

/-- The ordinary map `ord(Δ_* ℤ) ⟶ Δ_* O_E` adjoint to the diagonal source tower. -/
abbrev diagonalSourceAdjunct (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) :
    diagonalReducedSource c ⟶ (SemilinearSections.res.{u + 1, u, u + 1}
      (coefficientSystemMap l E (diagonalSurface S))).obj
        (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))) :=
  (c.reduction.model.adjunction.homEquiv _ _).symm (diagonalSourceTower c p)

/-- At level `n`, the unit of the reduction adjunction followed by the ordinary adjunct
`ord(Δ_* ℤ) ⟶ Δ_* O_E` is the supported quotient map. -/
theorem unit_comp_diagonalSourceAdjunct (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) :
    (c.reduction.model.adjunction.unit.app
        ((constant (diagonalSurface S)).obj (diagonalIntegralSource S))).app (op n) ≫
      (c.reduction.forget.F.map (diagonalSourceAdjunct c p)).app (op n) =
        diagonalSourceLevel c g n := by
  have h := (c.reduction.model.adjunction.homEquiv_unit _ _
    (diagonalSourceAdjunct c p)).symm.trans
      ((c.reduction.model.adjunction.homEquiv _ _).apply_symm_apply (diagonalSourceTower c p))
  exact (NatTrans.comp_app _ _ _).symm.trans (congrArg (fun φ ↦ φ.app (op n)) h)

/-- The supported quotient map followed by the action of a constant `β` of `O_E/ℓ^{n+1}` is the
direct image of the multiplication by `β`. -/
theorem diagonalSourceLevel_comp_coefficientSmul (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ)
    (β : ULift.{u + 1} (SpTowerShriek.R l E n)) :
    diagonalSourceLevel c g n ≫ (diagonalPushLevelForgetIso c g n).hom ≫
        coefficientSmul l E (diagonalSurface S) n ((SpTowerShriek.ev l E (diagonalSurface S) n).obj
          (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) β ≫
        (diagonalPushLevelEvalIso g n).hom =
      (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).map
        (finiteQuotient l E (ProjectiveLine S) n ≫ coefficientMul l E (ProjectiveLine S) n β) := by
  have := closedIntegralUnit_epi (diagonalImmersion S)
  rw [← cancel_epi (Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S)
    AddCommGrpCat.{u + 1} (AddCommGrpCat.of (ULift.{u + 1} ℤ))),
    reassoc_of% directImageMap_comp_diagonalSourceLevel c p n]
  exact diagonalUnitTower_comp_coefficientSmul c p n β

/-- The map `ord(Δ_* ℤ)_n^ι ⟶ (Δ_* O_E)_n`, `y ↦ ∑ i, b i • a(y i)`. -/
def diagonalSourceBasisMap (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n)) :
    Sheaf.addPi ((c.reduction.forget.F.obj (diagonalReducedSource c)).obj (op n)) ι ⟶
      (levelAb l E (diagonalSurface S) n).obj ((SpTowerShriek.ev l E (diagonalSurface S) n).obj
        (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) :=
  ∑ i, Sheaf.addPiProj _ i ≫ (c.reduction.forget.F.map (diagonalSourceAdjunct c p)).app (op n) ≫
    (diagonalPushLevelForgetIso c g n).hom ≫
      coefficientSmul l E (diagonalSurface S) n ((SpTowerShriek.ev l E (diagonalSurface S) n).obj
        (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S))))) (β i)

/-- On `ι`-fold sums, the unit of the reduction adjunction followed by the map
`y ↦ ∑ i, b i • a(y i)` is the direct image of the basis map `ℤ^ι ⟶ O_E/ℓ^{n+1}`. -/
theorem addPiMap_unit_comp_diagonalSourceBasisMap (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n)) :
    Sheaf.addPiMap ((c.reduction.model.adjunction.unit.app
        ((constant (diagonalSurface S)).obj (diagonalIntegralSource S))).app (op n)) ι ≫
      diagonalSourceBasisMap c p n β ≫ (diagonalPushLevelEvalIso g n).hom =
        (lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)).map
          (basisQuotient (ProjectiveLine S) n β) := by
  rw [diagonalSourceBasisMap, Preadditive.sum_comp, Preadditive.comp_sum, basisQuotient,
    Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc,
    Sheaf.addPiMap_comp_addPiProj, Category.assoc,
    reassoc_of% unit_comp_diagonalSourceAdjunct c p n,
    diagonalSourceLevel_comp_coefficientSmul c p n (β i), Functor.map_comp, Functor.map_comp]
  rfl

/-- The map `y ↦ ∑ i, b i • a(y i)` is an isomorphism for a basis `b` of `O_E/ℓ^{n+1}` over
`ℤ/ℓ^{n+1}`. -/
theorem isIso_diagonalSourceBasisMap (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (hβ : Function.Bijective fun t : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (t i) * β i) :
    IsIso (diagonalSourceBasisMap c p n β) := by
  classical
  let Δ := lowerStar AddCommGrpCat.{u + 1} (diagonalImmersion S)
  let X := (constant (diagonalSurface S)).obj (diagonalIntegralSource S)
  have := SmoothOfRelativeDimension.smooth 1 (ProjectiveLine S ↘ S)
  have : LocallyOfFinitePresentation (ProjectiveLine S ↘ S) := inferInstance
  have : LocallyOfFinitePresentation (diagonalImmersion S) :=
    (inferInstance : LocallyOfFinitePresentation (pullback.diagonal (ProjectiveLine S ↘ S)))
  have := preservesFiniteColimits_lowerStar_of_isFinite_ab (diagonalImmersion S)
  obtain ⟨hz, ⟨hc⟩⟩ := powerSystem_ordinary_cokernel l (diagonalSurface S) c.reduction X
  let ev := (evaluation ℕᵒᵖ (DiagonalAb (diagonalSurface S))).obj (op n)
  have hX := Sheaf.isColimitAddPiCokernelCofork (isColimitCoforkMapOfIsColimit' ev hz hc) ι
  have hP := isColimitCoforkMapOfIsColimit' Δ _
    (isColimitBasisQuotient (ProjectiveLine S) n β hβ)
  have : IsIso (diagonalSourceBasisMap c p n β ≫ (diagonalPushLevelEvalIso g n).hom) := by
    refine cokernel_comparison_isIso hX hP ?_ _
      (addPiMap_unit_comp_diagonalSourceBasisMap c p n β)
    change Sheaf.addPiMap ((l ^ (n + 1)) • 𝟙 _) ι =
      Sheaf.addPiMap (Δ.map ((l ^ (n + 1)) • 𝟙 _)) ι
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact IsIso.of_isIso_comp_right _ (diagonalPushLevelEvalIso g n).hom

/-- A basis of `O_E/ℓ^{n+1}` over `ℤ/ℓ^{n+1}` remains a basis on the sections of the coefficient
system rings. -/
theorem coefficientSystemMap_basis_bijective (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ)
    {ι : Type (u + 1)} [Fintype ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (hβ : Function.Bijective fun t : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (t i) * β i) :
    Function.Bijective fun t : ι → (SemilinearSections.systemRing.{u + 1, u, u + 1}
        (Scheme.ProEt.topology T) (fun n ↦ (Rrings l T).obj (op n))
        (fun n ↦ (Rrings l T).map (homOfLE (Nat.le_succ n)).op)).obj.obj (op (n, U.unop)) ↦
      ∑ i, (coefficientSystemMap l E T).hom.app (op (n, U.unop)) (t i) *
        systemConstant l E T n U (β i) := by
  rw [coefficientSystemMap_app]
  exact constantSheaf_bijective_sum_basis (Scheme.ProEt.topology T)
    (ULift.{u + 1} (ZMod (l ^ (n + 1)))) (ULift.{u + 1} (SpTowerShriek.R l E n))
    (coefficientRingHom l E n) β hβ U

/-- The action of a constant `β` on the level `n` evaluation agrees with the action of the constant
section `β` on the underlying system. -/
theorem levelConstant_smul_eq_of_heq (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ)
    (β : ULift.{u + 1} (SpTowerShriek.R l E n)) {M : Systems T (Arings l E T)}
    (z : ((SpTowerShriek.ev l E T n).obj M).val.obj U)
    (w : M.val.obj (op (n, U.unop))) (h : HEq z w) :
    levelConstant l E T n U β • z = systemConstant l E T n U β • w := by
  obtain rfl : z = w := eq_of_heq h
  exact SemilinearSections.evaluation_smul_apply.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
    (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T) n M U _ _

/-- For a basis `b` of `O_E/ℓ^{n+1}` over `ℤ/ℓ^{n+1}`, the map `y ↦ ∑ i, b i • a(y i)` is bijective
on sections. -/
theorem diagonalSourceBasisMap_bijective (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (hβ : Function.Bijective fun t : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (t i) * β i) (U : (diagonalSurface S).ProEtᵒᵖ) :
    Function.Bijective ((diagonalSourceBasisMap c p n β).hom.app U) := by
  have := isIso_diagonalSourceBasisMap c p n β hβ
  have : IsIso (diagonalSourceBasisMap c p n β).hom :=
    (sheafToPresheaf _ _).map_isIso (diagonalSourceBasisMap c p n β)
  exact ConcreteCategory.bijective_of_isIso _

/-- The map `ord(Δ_* ℤ)_n^ι ⟶ (Δ_* O_E)_n` sends `y` to `∑ i, β i • a(y i)` on sections. -/
theorem diagonalSourceBasisMap_apply (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (β : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (U : (diagonalSurface S).ProEtᵒᵖ)
    (y : ι → (diagonalReducedSource c).val.obj (op (n, U.unop))) :
    (diagonalSourceBasisMap c p n β).hom.app U
        (fun i ↦ eqToHom (c.reduction.forget.sections _ n U).symm (y i)) =
      ∑ i, systemConstant l E (diagonalSurface S) n U (β i) •
        (show (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))).val.obj
          (op (n, U.unop)) from (diagonalSourceAdjunct c p).val.app (op (n, U.unop)) (y i)) := by
  rw [diagonalSourceBasisMap, Sheaf.Hom.sum_hom_app_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let F := c.reduction.forget
  let a := diagonalSourceAdjunct c p
  let X := op (n, U.unop)
  have hm := ConcreteCategory.congr_hom (transport_addHom (F.sections _ n U) (F.sections _ n U)
    (((F.F.map a).app (op n)).hom.app U)
    (AddCommGrpCat.ofHom (a.val.app X).hom.toAddMonoidHom) (F.morphisms a n U))
      (eqToHom (F.sections _ n U).symm (y i))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl] at hm
  have hz : HEq ((diagonalPushLevelForgetIso c g n).hom.hom.app U
      (((F.F.map a).app (op n)).hom.app U (eqToHom (F.sections _ n U).symm (y i))))
      (show (g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))).val.obj
        X from a.val.app X (y i)) :=
    (diagonalPushLevelForgetIso_hom_heq c g n U _).trans
      ((finiteBoundary_cast_heq _ _).symm.trans (heq_of_eq hm))
  exact levelConstant_smul_eq_of_heq _ n U (β i) _ _ hz

/-- The ordinary source map `E(ord(Δ_* ℤ)) ⟶ Δ_* O_E` attached to the diagonal source tower is an
isomorphism. -/
theorem isIso_diagonalSourceMap (c : Chern l E (diagonalSurface S))
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) :
    IsIso (diagonalSourceMap c g (diagonalSourceTower c p)) := by
  have := b.finite
  apply c.scalar.isIso_homEquiv_symm_of_basis
  rintro ⟨⟨n, U⟩⟩
  obtain ⟨ι, _, β, hβ⟩ := exists_bijective_sum_coefficientRingHom l E n
  refine ⟨ι, inferInstance, fun i ↦ systemConstant l E (diagonalSurface S) n (op U) (β i),
    coefficientSystemMap_basis_bijective (diagonalSurface S) n (op U) β hβ, ?_⟩
  let e := (eqToIso (c.reduction.forget.sections (diagonalReducedSource c) n (op U))).symm
  have hcast : Function.Bijective
      (fun (y : ι → (diagonalReducedSource c).val.obj (op (n, U))) i ↦ e.hom (y i)) :=
    (Equiv.piCongrRight fun _ ↦ e.addCommGroupIsoToAddEquiv.toEquiv).bijective
  let M := g.push.obj (coefficient (ProjectiveLine S) (Arings l E (ProjectiveLine S)))
  let cM : ((levelAb l E (diagonalSurface S) n).obj
      ((SpTowerShriek.ev l E (diagonalSurface S) n).obj M)).obj.obj (op U) →
        M.val.obj (op (n, U)) := fun x ↦ x
  have hcM : Function.Bijective cM := ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩
  have key := hcM.comp ((diagonalSourceBasisMap_bijective c p n β hβ (op U)).comp hcast)
  convert key using 1
  funext y
  exact (diagonalSourceBasisMap_apply c p n β (op U) y).symm

/-- The tower diagonal class of normalized Chern data on `P ×_S P`, attached to a geometry of the
diagonal `Δ : P ⟶ P ×_S P` with a normalized coefficient pullback. -/
def Diagonal.ofCoefficientPullback (c : Chern l E (diagonalSurface S)) (hc : c.Normalized l E)
    {g : SpTowerShriek.Geometry l E b (diagonalImmersion S)}
    (p : CoefficientPullback l E b (diagonalImmersion S) g) : Diagonal l E b S c :=
  have := b.finite
  have := isIso_scalar_epsilon c
  have := isIso_diagonalSourceMap c p
  Diagonal.ofSupportedSource c hc g p inferInstance
    (asIso (diagonalSourceMap c g (diagonalSourceTower c p)))
    (diagonalSourceMap_diagonalSourceTower c p)

/-- Every geometry of the diagonal `Δ : P ⟶ P ×_S P` carries a tower diagonal class for
normalized Chern data on `P ×_S P`. -/
theorem nonempty_diagonal (c : Chern l E (diagonalSurface S)) (hc : c.Normalized l E)
    (g : SpTowerShriek.Geometry l E b (diagonalImmersion S)) :
    Nonempty (Diagonal l E b S c) :=
  ⟨Diagonal.ofCoefficientPullback c hc (nonempty_coefficientPullback l E g).some⟩

end AlgebraicGeometry.ProEtale.SpTowerClasses
