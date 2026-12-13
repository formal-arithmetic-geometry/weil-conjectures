/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassFinite
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Scalar.TowerScalarExtensionExact
public import WeilConjectures.CategoryTheory.Sites.SheafAddPi
public import WeilConjectures.AlgebraicGeometry.System.SystemEvaluationFlat

/-!
# The coefficient sheaf `O_E/ℓ^{n+1}` as a quotient of `ℤ^ι`

Let `b` be a basis of `O_E/ℓ^{n+1}` over `ℤ/ℓ^{n+1}`. On the pro-étale site of a scheme, the map
`ℤ^ι ⟶ O_E/ℓ^{n+1}`, `k ↦ ∑ i, k i • b i`, of sheaves of abelian groups is a cokernel of the
multiplication by `ℓ^{n+1}`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerClasses.coefficientSmul`: multiplication by a constant
  section on the underlying sheaf of a sheaf of `O_E/ℓ^{n+1}`-modules.
* `AlgebraicGeometry.ProEtale.SpTowerClasses.basisQuotient`: the map `ℤ^ι ⟶ O_E/ℓ^{n+1}`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.isColimit_basisQuotient`: it is a cokernel of the
  multiplication by `ℓ^{n+1}`.

## Implementation details

The map factors through the cokernel, and the factorization is locally bijective: locally,
sections of `ℤ^ι` are constant, and a constant family `k` is sent to zero exactly when all
`k i` are divisible by `ℓ^{n+1}`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The constant section `a` of `O_E/ℓ^{n+1}`, as a section of the ring of the level `n`
module sheaves. -/
abbrev levelConstant (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ)
    (a : ULift.{u + 1} (SpTowerShriek.R l E n)) :
    (SemilinearSections.ring.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
      (SpTowerShriek.B l E T n)).obj.obj U :=
  constantSection (Scheme.ProEt.topology T) _ U a

/-- Multiplication by a constant section of `O_E/ℓ^{n+1}` on the underlying sheaf of abelian
groups of a sheaf of `O_E/ℓ^{n+1}`-modules. -/
def coefficientSmul (T : Scheme.{u}) (n : ℕ)
    (M : SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
      (SpTowerShriek.B l E T n)) (a : ULift.{u + 1} (SpTowerShriek.R l E n)) :
    (finiteForget l E T n).obj M ⟶ (finiteForget l E T n).obj M where
  hom :=
    { app U := AddCommGrpCat.ofHom (show M.val.obj U →+ M.val.obj U from
        { toFun := fun x ↦ levelConstant l E T n U a • x
          map_zero' := smul_zero _
          map_add' := smul_add _ })
      naturality U V f := by
        ext x
        change (levelConstant l E T n V a • M.val.map f (show M.val.obj U from x) :
            M.val.obj V) = M.val.map f (levelConstant l E T n U a • (show M.val.obj U from x))
        rw [M.val.map_smul]
        congr 1
        exact (map_constantSection _ _ f a).symm }

@[simp]
theorem coefficientSmul_hom_app_apply (T : Scheme.{u}) (n : ℕ)
    (M : SemilinearSections.Mod.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
      (SpTowerShriek.B l E T n)) (a : ULift.{u + 1} (SpTowerShriek.R l E n)) (U : T.ProEtᵒᵖ)
    (x : M.val.obj U) :
    (coefficientSmul l E T n M a).hom.app U x =
      (levelConstant l E T n U a • x : M.val.obj U) :=
  rfl

/-- The constant section `a` of `O_E/ℓ^{n+1}`, as a section of the coefficient system ring. -/
abbrev systemConstant (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ)
    (a : ULift.{u + 1} (SpTowerShriek.R l E n)) :
    (SemilinearSections.systemRing.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
      (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T)).obj.obj (op (n, U.unop)) :=
  constantSection (Scheme.ProEt.topology T) _ U a

/-- Multiplication by a constant section of `O_E/ℓ^{n+1}` on the level `n` coefficient sheaf. -/
def coefficientMul (T : Scheme.{u}) (n : ℕ) (a : ULift.{u + 1} (SpTowerShriek.R l E n)) :
    (finiteForget l E T n).obj ((SpTowerShriek.ev l E T n).obj (coefficient T (Arings l E T))) ⟶
      (finiteForget l E T n).obj ((SpTowerShriek.ev l E T n).obj
        (coefficient T (Arings l E T))) where
  hom :=
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (systemConstant l E T n U a))
      naturality U V f := by
        ext x
        let R := (SemilinearSections.systemRing.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
          (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T)).obj
        let y : R.obj (op (n, U.unop)) := x
        let r : R.obj (op (n, U.unop)) →+* R.obj (op (n, V.unop)) :=
          (R.map ((Prod.sectR n T.ProEt).map f.unop).op).hom
        change systemConstant l E T n V a * r y = r (systemConstant l E T n U a * y)
        rw [map_mul]
        congr 1
        exact ((SemilinearSections.evaluation_ring_map_apply.{u + 1, u, u + 1} _ _ _ n f
          (systemConstant l E T n U a)).trans (map_constantSection _ _ f a)).symm }

/-- Multiplication by a constant `a` of `O_E/ℓ^{n+1}` acts on sections by multiplying with the
constant section `a`. -/
theorem coefficientMul_hom_app_apply (T : Scheme.{u}) (n : ℕ)
    (a : ULift.{u + 1} (SpTowerShriek.R l E n)) (U : T.ProEtᵒᵖ)
    (x : (SemilinearSections.systemRing.{u + 1, u, u + 1} (Scheme.ProEt.topology T)
      (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T)).obj.obj (op (n, U.unop))) :
    (coefficientMul l E T n a).hom.app U x = systemConstant l E T n U a * x :=
  rfl

/-- The constant integer section `k` of the level `n` integers. -/
abbrev integerSection (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ) (k : ℤ) :
    ((abEvaluation T n).obj (integers T)).obj.obj U :=
  (toSheafify (Scheme.ProEt.topology T)
    ((Functor.const T.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app U (ULift.up k)

variable {l E} in
/-- The map `ℤ^ι ⟶ O_E/ℓ^{n+1}`, `k ↦ ∑ i, k i • b i`, at level `n`. -/
def basisQuotient (T : Scheme.{u}) (n : ℕ) {ι : Type (u + 1)} [Fintype ι]
    (b : ι → ULift.{u + 1} (SpTowerShriek.R l E n)) :
    Sheaf.addPi ((abEvaluation T n).obj (integers T)) ι ⟶
      (finiteForget l E T n).obj ((SpTowerShriek.ev l E T n).obj
        (coefficient T (Arings l E T))) :=
  ∑ i, Sheaf.addPiProj _ i ≫ finiteQuotient l E T n ≫ coefficientMul l E T n (b i)

variable {l E}

/-- The quotient map sends the constant integer section `k` to the constant section `k` of
`O_E/ℓ^{n+1}`. -/
theorem finiteQuotient_integerSection (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ) (k : ℤ) :
    (finiteQuotient l E T n).hom.app U (integerSection T n U k) =
      systemConstant l E T n U (k : ULift.{u + 1} (SpTowerShriek.R l E n)) := by
  have h := (finiteQuotient_existsUnique l E T n).exists.choose_spec U (ULift.up k)
  refine (eq_of_heq h).trans ?_
  exact (map_intCast (constantSection (Scheme.ProEt.topology T)
    (ULift.{u + 1} (SpTowerShriek.R l E n)) U) k).symm

/-- The basis map sends constant integer sections `k i` to the constant section `∑ i, k i * b i`. -/
theorem basisQuotient_integerSection (T : Scheme.{u}) (n : ℕ) {ι : Type (u + 1)} [Fintype ι]
    (b : ι → ULift.{u + 1} (SpTowerShriek.R l E n)) (U : T.ProEtᵒᵖ) (k : ι → ℤ) :
    (basisQuotient T n b).hom.app U (fun i ↦ integerSection T n U (k i)) =
      systemConstant l E T n U (∑ i, (k i : ULift.{u + 1} (SpTowerShriek.R l E n)) * b i) := by
  rw [basisQuotient, Sheaf.Hom.sum_hom_app_apply]
  unfold systemConstant
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (coefficientMul l E T n (b i)).hom.app U
    ((finiteQuotient l E T n).hom.app U (integerSection T n U (k i))) = _
  rw [coefficientMul_hom_app_apply, finiteQuotient_integerSection]
  change constantSection (Scheme.ProEt.topology T) (ULift.{u + 1} (SpTowerShriek.R l E n)) U
      (b i) * constantSection (Scheme.ProEt.topology T) (ULift.{u + 1} (SpTowerShriek.R l E n)) U
        (k i : ULift.{u + 1} (SpTowerShriek.R l E n)) =
    constantSection (Scheme.ProEt.topology T) (ULift.{u + 1} (SpTowerShriek.R l E n)) U
      ((k i : ULift.{u + 1} (SpTowerShriek.R l E n)) * b i)
  rw [← map_mul, mul_comm]

/-- The ring map `ℤ/ℓ^{n+1} ⟶ O_E/ℓ^{n+1}` sends the image of an integer `k` to the image of `k`. -/
theorem coefficientRingHom_intCast (n : ℕ) (k : ℤ) :
    coefficientRingHom l E n (k : ULift.{u + 1} (ZMod (l ^ (n + 1)))) =
      (k : ULift.{u + 1} (SpTowerShriek.R l E n)) :=
  map_intCast _ k

/-- A family of integers whose combination with a basis vanishes is divisible by `ℓ^{n+1}`. -/
theorem dvd_of_sum_intCast_mul_eq_zero (n : ℕ) {ι : Type (u + 1)} [Fintype ι]
    (b : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (hb : Function.Bijective fun a : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (a i) * b i) (k : ι → ℤ)
    (hk : ∑ i, (k i : ULift.{u + 1} (SpTowerShriek.R l E n)) * b i = 0) (i : ι) :
    ((l ^ (n + 1) : ℕ) : ℤ) ∣ k i := by
  have h := hb.1 (a₁ := fun i ↦ (k i : ULift.{u + 1} (ZMod (l ^ (n + 1))))) (a₂ := 0) (by
    simp only [coefficientRingHom_intCast, Pi.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hk)
  have hi := congrArg (fun a ↦ (a i).down) h
  simp only [Pi.zero_apply] at hi
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hi

/-- The `m`-th multiple of the constant integer section `k` is the constant section `m * k`. -/
theorem integerSection_nsmul (T : Scheme.{u}) (n : ℕ) (U : T.ProEtᵒᵖ) (m : ℕ) (k : ℤ) :
    m • integerSection T n U k = integerSection T n U (m * k) := by
  have h := map_nsmul (ConcreteCategory.hom ((toSheafify (Scheme.ProEt.topology T)
    ((Functor.const T.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app U)) m (ULift.up k)
  have hk : m • (ULift.up k : ULift.{u + 1} ℤ) = ULift.up ((m : ℤ) * k) :=
    ULift.ext (by simp)
  rw [hk] at h
  exact h.symm

/-- A family of sections of the integers killed by the basis map is locally divisible by
`ℓ^{n+1}`. -/
theorem basisQuotient_kernel (T : Scheme.{u}) (n : ℕ) {ι : Type (u + 1)} [Fintype ι]
    (b : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (hb : Function.Bijective fun a : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (a i) * b i) {V : T.ProEt}
    (x : ι → ((abEvaluation T n).obj (integers T)).obj.obj (op V))
    (hx : (basisQuotient T n b).hom.app (op V) x = 0) :
    Presheaf.imageSieve (Sheaf.addPiMap ((l ^ (n + 1)) • 𝟙 _) ι).hom x ∈
      Scheme.ProEt.topology T V := by
  let J := Scheme.ProEt.topology T
  let Z := (abEvaluation T n).obj (integers T)
  let S : J.Cover V := Finset.univ.inf fun i ↦ ⟨_, Presheaf.imageSieve_mem J (toSheafify J
    ((Functor.const T.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) (x i)⟩
  apply J.transitive S.condition
  intro W h hh
  have hk (i : ι) : ∃ a : ULift.{u + 1} ℤ, (toSheafify J ((Functor.const T.ProEtᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app (op W) a = Z.obj.map h.op (x i) :=
    (Finset.inf_le (Finset.mem_univ i) : S ≤ _) h hh
  choose a ha using hk
  have hxW : (Sheaf.addPi Z ι).obj.map h.op x = fun i ↦ integerSection T n (op W) (a i).down := by
    funext i
    exact (ha i).symm
  have h0 : (basisQuotient T n b).hom.app (op W) (fun i ↦ integerSection T n (op W) (a i).down)
      = 0 := by
    rw [← hxW]
    have := ConcreteCategory.congr_hom ((basisQuotient T n b).hom.naturality h.op) x
    refine this.trans ?_
    change ((finiteForget l E T n).obj ((SpTowerShriek.ev l E T n).obj
      (coefficient T (Arings l E T)))).obj.map h.op ((basisQuotient T n b).hom.app (op V) x) = 0
    rw [hx, map_zero]
  rw [basisQuotient_integerSection] at h0
  have hmem := Presheaf.equalizerSieve_mem J
    (toSheafify J ((Functor.const T.ProEtᵒᵖ).obj
      (CommRingCat.of (ULift.{u + 1} (SpTowerShriek.R l E n)))))
    (∑ i, ((a i).down : ULift.{u + 1} (SpTowerShriek.R l E n)) * b i) 0 (by
      rw [map_zero]
      exact h0)
  refine J.superset_covering ?_ hmem
  intro W' h' hh'
  have hsum : ∑ i, ((a i).down : ULift.{u + 1} (SpTowerShriek.R l E n)) * b i = 0 := hh'
  have hd := dvd_of_sum_intCast_mul_eq_zero n b hb (fun i ↦ (a i).down) hsum
  choose m hm using hd
  refine ⟨fun i ↦ integerSection T n (op W') (m i), ?_⟩
  funext i
  change ((l ^ (n + 1)) • 𝟙 Z).hom.app (op W') (integerSection T n (op W') (m i)) =
    Z.obj.map (h' ≫ h).op (x i)
  rw [Sheaf.nsmul_hom_app_apply, op_comp, Z.obj.map_comp, ConcreteCategory.comp_apply, ← ha i]
  change (l ^ (n + 1)) • integerSection T n (op W') (m i) =
    Z.obj.map h'.op (integerSection T n (op W) (a i).down)
  rw [integerSection_nsmul, ← hm i]
  exact (ConcreteCategory.congr_hom ((toSheafify J ((Functor.const T.ProEtᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).naturality h'.op) (ULift.up (a i).down))

/-- The basis map is locally surjective. -/
theorem basisQuotient_isLocallySurjective (T : Scheme.{u}) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (b : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (hb : Function.Bijective fun a : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (a i) * b i) :
    Presheaf.IsLocallySurjective (Scheme.ProEt.topology T) (basisQuotient T n b).hom where
  imageSieve_mem {V} z := by
    let J := Scheme.ProEt.topology T
    let η := toSheafify J ((Functor.const T.ProEtᵒᵖ).obj
      (CommRingCat.of (ULift.{u + 1} (SpTowerShriek.R l E n))))
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J η z)
    intro W g ⟨a, ha⟩
    obtain ⟨r, hr⟩ := hb.2 a
    let k : ι → ℤ := fun i ↦ ((r i).down.val : ℤ)
    have hk (i : ι) : ((k i : ULift.{u + 1} (ZMod (l ^ (n + 1))))) = r i := by
      apply ULift.ext
      rw [ULift.down_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    refine ⟨fun i ↦ integerSection T n (op W) (k i), ?_⟩
    rw [basisQuotient_integerSection]
    have hs : ∑ i, (k i : ULift.{u + 1} (SpTowerShriek.R l E n)) * b i = a := by
      rw [← hr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hk i, coefficientRingHom_intCast]
    rw [hs]
    refine ha.trans ?_
    exact (SemilinearSections.evaluation_ring_map_apply.{u + 1, u, u + 1} _ _ _ n g.op z).symm

/-- Multiplication by `ℓ^{n+1}` vanishes on the level `n` coefficient sheaf `O_E/ℓ^{n+1}`. -/
theorem nsmul_coefficient_eq_zero (T : Scheme.{u}) (n : ℕ) :
    (l ^ (n + 1)) • 𝟙 ((finiteForget l E T n).obj ((SpTowerShriek.ev l E T n).obj
      (coefficient T (Arings l E T)))) = 0 := by
  apply Sheaf.hom_ext
  ext U y
  rw [Sheaf.nsmul_hom_app_apply]
  let y' : (SemilinearSections.systemRing.{u + 1, u, u + 1}
    (Scheme.ProEt.topology T) (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T)).obj.obj
      (op (n, U.unop)) := y
  change (l ^ (n + 1)) • y' = 0
  rw [nsmul_eq_mul]
  have h : ((l ^ (n + 1) : ℕ) : (SemilinearSections.systemRing.{u + 1, u, u + 1}
      (Scheme.ProEt.topology T) (SpTowerShriek.B l E T) (SpTowerShriek.tau l E T)).obj.obj
        (op (n, U.unop))) = systemConstant l E T n U ((l ^ (n + 1) : ℕ) :
          ULift.{u + 1} (SpTowerShriek.R l E n)) :=
    (map_natCast (constantSection (Scheme.ProEt.topology T)
      (ULift.{u + 1} (SpTowerShriek.R l E n)) U) _).symm
  have h0 : ((l ^ (n + 1) : ℕ) : ULift.{u + 1} (SpTowerShriek.R l E n)) = 0 :=
    ULift.ext (by simpa using coefficient_annihilates l E n)
  rw [h, h0]
  unfold systemConstant
  rw [map_zero, zero_mul]

/-- Multiplication by `ℓ^{n+1}` on `ℤ^ι` followed by the basis map `ℤ^ι ⟶ O_E/ℓ^{n+1}` is zero. -/
theorem addPiMap_nsmul_comp_basisQuotient (T : Scheme.{u}) (n : ℕ) {ι : Type (u + 1)}
    [Fintype ι] (b : ι → ULift.{u + 1} (SpTowerShriek.R l E n)) :
    Sheaf.addPiMap ((l ^ (n + 1)) • 𝟙 ((abEvaluation T n).obj (integers T))) ι ≫
      basisQuotient T n b = 0 := by
  rw [basisQuotient, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Category.assoc, Sheaf.addPiMap_comp_addPiProj, Category.assoc]
  calc Sheaf.addPiProj _ i ≫ ((l ^ (n + 1)) • 𝟙 _) ≫ finiteQuotient l E T n ≫
        coefficientMul l E T n (b i) =
      Sheaf.addPiProj _ i ≫ finiteQuotient l E T n ≫ ((l ^ (n + 1)) • 𝟙 _) ≫
        coefficientMul l E T n (b i) := by
        simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
    _ = 0 := by rw [nsmul_coefficient_eq_zero, zero_comp, comp_zero, comp_zero]

/-- The map `ℤ^ι ⟶ O_E/ℓ^{n+1}` of a basis is a cokernel of the multiplication by `ℓ^{n+1}`. -/
def isColimitBasisQuotient (T : Scheme.{u}) (n : ℕ) {ι : Type (u + 1)} [Fintype ι]
    (b : ι → ULift.{u + 1} (SpTowerShriek.R l E n))
    (hb : Function.Bijective fun a : ι → ULift.{u + 1} (ZMod (l ^ (n + 1))) ↦
      ∑ i, coefficientRingHom l E n (a i) * b i) :
    IsColimit (CokernelCofork.ofπ _ (addPiMap_nsmul_comp_basisQuotient T n b)) := by
  let J := Scheme.ProEt.topology T
  have : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    preservesLimitsOfSize_shrink.{u + 1, u + 1, u, u + 1} _
  have : J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{u + 1}) := inferInstance
  let f := Sheaf.addPiMap ((l ^ (n + 1)) • 𝟙 ((abEvaluation T n).obj (integers T))) ι
  let Ψ := cokernel.desc f (basisQuotient T n b) (addPiMap_nsmul_comp_basisQuotient T n b)
  have hΨ : (cokernel.π f).hom ≫ Ψ.hom = (basisQuotient T n b).hom :=
    congrArg (fun φ ↦ φ.hom) (cokernel.π_desc f (basisQuotient T n b)
      (addPiMap_nsmul_comp_basisQuotient T n b))
  have := basisQuotient_isLocallySurjective T n b hb
  have hπ : Presheaf.IsLocallySurjective J (cokernel.π f).hom :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := cokernel.π f)).2 inferInstance
  have : IsIso Ψ := by
    apply (Sheaf.isLocallyBijective_iff_isIso Ψ).1
    refine ⟨⟨fun {X} x y hxy ↦ ?_⟩, Presheaf.isLocallySurjective_of_isLocallySurjective_fac J hΨ⟩
    have hd : Ψ.hom.app X (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    refine J.superset_covering ?_ (J.transitive (Presheaf.imageSieve_mem J
      (cokernel.π f).hom (x - y)) (Presheaf.equalizerSieve (x - y) 0) ?_)
    · intro W g hg
      change (cokernel f).obj.map g.op x = (cokernel f).obj.map g.op y
      have hg' : (cokernel f).obj.map g.op (x - y) = (cokernel f).obj.map g.op 0 := hg
      rw [map_sub, map_zero, sub_eq_zero] at hg'
      exact hg'
    · intro W g ⟨d, hd'⟩
      have hbd : (basisQuotient T n b).hom.app (op W) d = 0 := by
        rw [← hΨ]
        change Ψ.hom.app (op W) ((cokernel.π f).hom.app (op W) d) = 0
        rw [hd']
        have := ConcreteCategory.congr_hom (Ψ.hom.naturality g.op) (x - y)
        refine this.trans ?_
        rw [ConcreteCategory.comp_apply, hd, map_zero]
      apply J.superset_covering ?_ (basisQuotient_kernel T n b hb d hbd)
      intro W' h ⟨z, hz⟩
      change (cokernel f).obj.map (h ≫ g).op (x - y) = (cokernel f).obj.map (h ≫ g).op 0
      rw [map_zero, op_comp, (cokernel f).obj.map_comp, ConcreteCategory.comp_apply, ← hd']
      have := ConcreteCategory.congr_hom ((cokernel.π f).hom.naturality h.op) d
      refine this.symm.trans ?_
      change (cokernel.π f).hom.app (op W') ((Sheaf.addPi _ ι).obj.map h.op d) = 0
      rw [← hz]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom)
        (cokernel.condition f)) (op W')) z
  exact IsColimit.ofIsoColimit (cokernelIsCokernel f) (Cofork.ext (asIso Ψ)
    (cokernel.π_desc f (basisQuotient T n b) (addPiMap_nsmul_comp_basisQuotient T n b)))

end AlgebraicGeometry.ProEtale.SpTowerClasses
