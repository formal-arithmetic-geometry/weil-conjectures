/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientDiagrams

/-! # The projection-normalized integral root map
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open MonObj
open scoped CategoryTheory.Obj
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients

private theorem freeUnit_tensorMap
    {C : Type*} [Category C] [MonoidalCategory C]
    {R S : C} [MonObj R] [MonObj S] (a : R ⟶ S) [IsMonHom a]
    {M N : C} (f : M ⟶ N) :
    (Mod.freeForgetAdjunction R).unit.app M ≫ (a ⊗ₘ f) =
      f ≫ (Mod.freeForgetAdjunction S).unit.app N := by
  change ((λ_ M).inv ≫ η[R] ▷ M ≫ 𝟙 _) ≫ (a ⊗ₘ f) =
    f ≫ (λ_ N).inv ≫ η[S] ▷ N ≫ 𝟙 _
  simp only [Category.comp_id]
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, IsMonHom.one_hom,
    ← MonoidalCategory.whisker_exchange]
  rw [← Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality]
  rw [Category.assoc]

/-- The cone over the integral twist system, with underlying integral scalars
forgotten, given at level `n` by the `n`-th root-limit projection followed by the
free-module unit. -/
private def integralRootsCone (l : ℕ) [Fact l.Prime]
    (X : Scheme.{u}) (E : PadicAlgCl.FiniteIntermediateField l) :
    Cone (spIntegralTwistSystem X l E ⋙ Mod.forget
      (C := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (D := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj.{u} l E.val) X)) :=
  let T := spIntegralTwistSystem X l E
  let U := Mod.forget
    (C := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (D := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj.{u} l E.val) X)
  { pt := Scheme.purTwistZlOne X l
    π := NatTrans.ofOpSequence
      (fun n ↦ limit.π (Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime))
        (op n) ≫
          (Mod.freeForgetAdjunction (condensedRingObj (spEllPointRingObj l E n) X)).unit.app
            (Scheme.proEtaleRootsOfUnitySheaf X (l ^ (n + 1)))) (by
        intro n
        dsimp only [Functor.const_obj_map]
        erw [Category.id_comp]
        dsimp only [T, U, Functor.comp_map, spIntegralTwistSystem]
        rw [Functor.ofOpSequence_map_homOfLE_succ]
        have ht := (spIntegralLevelTransition_existsUnique X l E n).exists.choose_spec
        change (spIntegralLevelTransition X l E n).hom = _ at ht
        change _ = _ ≫ (spIntegralLevelTransition X l E n).hom
        rw [ht]
        rw [Category.assoc, freeUnit_tensorMap]
        rw [← Category.assoc]
        congr 1
        simpa only [Scheme.proEtaleRootsOfUnityTower,
          Functor.ofOpSequence_map_homOfLE_succ] using
            (limit.w (Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime))
              (homOfLE (Nat.le_succ n)).op).symm) }

/-- The root-to-integral-line map, the limit lift of the root-limit projections
followed by the free-module units. No local choice of a root generator is made. -/
@[no_expose] def diagonalIntegralRootsHom (l : ℕ) [Fact l.Prime]
    (X : Scheme.{u}) (E : PadicAlgCl.FiniteIntermediateField l) :
    Scheme.purTwistZlOne X l ⟶ (spIntegralTwist X l E).X :=
  (isLimitOfPreserves (Mod.forget
    (C := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (D := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj.{u} l E.val) X))
      (limit.isLimit (spIntegralTwistSystem X l E))).lift (integralRootsCone l X E)

/-- The root-to-integral-line map is fixed by every finite projection. -/
theorem diagonalIntegralRootsHom_π (l : ℕ) [Fact l.Prime]
    (X : Scheme.{u}) (E : PadicAlgCl.FiniteIntermediateField l) (n : ℕ) :
    diagonalIntegralRootsHom l X E ≫ (limit.π (spIntegralTwistSystem X l E) (op n)).hom =
      limit.π (Scheme.proEtaleRootsOfUnityTower X l (Fact.out : l.Prime)) (op n) ≫
        (Mod.freeForgetAdjunction (condensedRingObj (spEllPointRingObj l E n) X)).unit.app
          (Scheme.proEtaleRootsOfUnitySheaf X (l ^ (n + 1))) :=
  (isLimitOfPreserves (Mod.forget
    (C := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (D := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.padicIntegersRingObj.{u} l E.val) X))
      (limit.isLimit (spIntegralTwistSystem X l E))).fac (integralRootsCone l X E) (op n)

/-- The projection-normalized integral root map. By `diagonalIntegralRoots_unique` it is
the only one. -/
def diagonalIntegralRoots (l : ℕ) [Fact l.Prime]
    (X : Scheme.{u}) (E : PadicAlgCl.FiniteIntermediateField l) : IntegralRoots l E X :=
  ⟨diagonalIntegralRootsHom l X E, diagonalIntegralRootsHom_π l X E⟩

/-- The finite projections determine the integral root comparison uniquely.
-/
theorem diagonalIntegralRoots_unique (l : ℕ) [Fact l.Prime]
    (X : Scheme.{u}) (E : PadicAlgCl.FiniteIntermediateField l)
    (r s : IntegralRoots l E X) : r = s := by
  have h : r.hom = s.hom := by
    apply (isLimitOfPreserves
      (Mod.forget (C := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (D := Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.padicIntegersRingObj.{u} l E.val) X))
      (limit.isLimit (spIntegralTwistSystem X l E))).hom_ext
    intro n
    change r.hom ≫ (limit.π (spIntegralTwistSystem X l E) n).hom =
      s.hom ≫ (limit.π (spIntegralTwistSystem X l E) n).hom
    rw [r.projections n.unop, s.projections n.unop]
  cases r
  cases s
  cases h
  rfl

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
