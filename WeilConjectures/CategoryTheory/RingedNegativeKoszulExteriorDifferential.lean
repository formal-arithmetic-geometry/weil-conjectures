/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.CategoryTheory.ExteriorKoszulBasisDifferential
public import WeilConjectures.CategoryTheory.SignedKoszulCompletionModel
import WeilConjectures.CategoryTheory.RingedNegativeKoszulSignedDifferential

/-! # Exterior coefficients of the canonical negative tensor differential

Source: Stacks Project, More on Algebra, Tags 0622 and 0664; Algebraization, Tag 0A0E.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe w
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace CategoryTheory

attribute [local irreducible] ringedKoszulScalar ringedNegativeKoszulFactor
  ringedNegativeKoszulBasis ringedNegativeKoszul

private theorem erase_orderEmb {r k : ℕ} (I : Finset (Fin r))
    (hI : I.card = k + 1) (i : Fin (k + 1)) :
    (fun j : Fin k ↦ I.orderEmbOfFin hI (i.succAbove j)) =
      (I.erase (I.orderEmbOfFin hI i)).orderEmbOfFin (by
        rw [Finset.card_erase_of_mem (I.orderEmbOfFin_mem hI i), hI]
        omega) := by
  apply Finset.orderEmbOfFin_unique
  · intro j
    simp only [Finset.mem_erase, ne_eq]
    exact ⟨fun h ↦ Fin.succAbove_ne i j ((I.orderEmbOfFin hI).injective h),
      I.orderEmbOfFin_mem hI _⟩
  · exact (I.orderEmbOfFin hI).strictMono.comp (Fin.strictMono_succAbove i)

private theorem earlier_card {r k : ℕ} (I : Finset (Fin r))
    (hI : I.card = k) (i : Fin k) :
    (I.filter (fun j ↦ j < I.orderEmbOfFin hI i)).card = i.val := by
  classical
  let e := I.orderEmbOfFin hI
  have he : I = Finset.univ.image e := (I.image_orderEmbOfFin_univ hI).symm
  let p : Fin r → Prop := fun j ↦ j < e i
  change (I.filter p).card = i.val
  rw [he, Finset.filter_image]
  simp only [p, e, (I.orderEmbOfFin hI).lt_iff_lt]
  rw [Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective]
  change (Finset.univ.filter (fun j : Fin k ↦ j < i)).card = i.val
  rw [show Finset.univ.filter (fun j : Fin k ↦ j < i) = Finset.Iio i by
    ext j; simp]
  exact Fin.card_Iio i

private theorem boundary_basis {A : Type w} [CommRing A] (r k : ℕ)
    (f : Fin r → A) (I : Set.powersetCard (Fin r) (k + 1)) :
    ExteriorAlgebra.koszulBoundary A r f k
        ((Finsupp.basisSingleOne : Module.Basis (Fin r) A (Fin r →₀ A)).exteriorPower
          (k + 1) I) =
      ∑ i : Fin (k + 1), ((-1 : A) ^ (i.val + 2) * f (I.val.orderEmbOfFin I.property i)) •
        ((Finsupp.basisSingleOne : Module.Basis (Fin r) A (Fin r →₀ A)).exteriorPower k
          ⟨I.val.erase (I.val.orderEmbOfFin I.property i), by
            change (I.val.erase _).card = k
            rw [Finset.card_erase_of_mem (I.val.orderEmbOfFin_mem I.property i), I.property]
            omega⟩) := by
  classical
  let B : Module.Basis (Fin r) A (Fin r →₀ A) := Finsupp.basisSingleOne
  let v : Fin (k + 1) → (Fin r →₀ A) := fun i ↦ B (I.val.orderEmbOfFin I.property i)
  obtain ⟨D, hD1, hrec, huniq, _, _, _, hf, _, _⟩ :=
    ExteriorAlgebra.koszul_differential A (Fin r →₀ A) (Finsupp.linearCombination A f)
  have hcontract : CliffordAlgebra.contractLeft
      (Q := (0 : QuadraticForm A (Fin r →₀ A))) (Finsupp.linearCombination A f) = D := by
    apply huniq
    · exact CliffordAlgebra.contractLeft_one _ _
    · intro x y
      simpa only [Algebra.smul_def] using
        CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm A (Fin r →₀ A)))
          (Finsupp.linearCombination A f) x y
  have hform := hf k v
  have hv (i : Fin (k + 1)) : (Finsupp.linearCombination A f) (v i) =
      f (I.val.orderEmbOfFin I.property i) := by simp [v, B]
  apply Subtype.ext
  change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A (Fin r →₀ A)))
      (Finsupp.linearCombination A f) _ = _
  simp only [Submodule.subtype_apply, exteriorPower.basis_apply, Submodule.coe_sum,
    Submodule.coe_smul, exteriorPower.ιMulti_family_apply_coe, ExteriorAlgebra.ιMulti_family,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [hcontract]
  change D (ExteriorAlgebra.ιMulti A (k + 1) v) = _
  rw [hform]
  simp only [hv, Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have he := erase_orderEmb I.val I.property i
  change ExteriorAlgebra.ιMulti A k (v ∘ i.succAbove) =
    ExteriorAlgebra.ιMulti A k (B ∘ _)
  congr 1
  exact congrArg (B ∘ ·) he

private theorem coefficient_formula {A : Type w} [CommRing A] (r : ℕ)
    (f : Fin r → A) (q : ℤ) (I : exteriorKoszulIndex r q)
    (L : exteriorKoszulIndex r (q + 1)) :
    exteriorKoszulCoefficient r f q I L =
      ∑ i ∈ I.val, if I.val.erase i = L.val then
        (-1 : A) ^ (I.val.filter (fun j ↦ j < i)).card * f i else 0 := by
  classical
  let k := L.val.card
  have hi : I.val.card = k + 1 := by have hI := I.property; have hL := L.property; dsimp [k]; omega
  have hq : ComplexShape.embeddingDownNat.f (k + 1) = q := by
    change -((k + 1 : ℕ) : ℤ) = q
    have hI := I.property
    omega
  have hq' : ComplexShape.embeddingDownNat.f k = q + 1 := L.property.symm
  have hb (j : ℕ) (hj : ComplexShape.embeddingDownNat.f j = q)
      (hI : I.val.card = j) : exteriorKoszulBasis r f q I =
      ModuleCat.ofHom ((LinearMap.id : A →ₗ[A] A).smulRight
        ((Finsupp.basisSingleOne : Module.Basis (Fin r) A (Fin r →₀ A)).exteriorPower
          j ⟨I.val, hI⟩)) ≫
        ((ExteriorAlgebra.koszulComplex A r f).extendXIso
          ComplexShape.embeddingDownNat hj).inv := by
    have he : j = (-q).toNat := by change -(j : ℤ) = q at hj; omega
    rcases he with rfl
    rfl
  have hp (j : ℕ) (hj : ComplexShape.embeddingDownNat.f j = q + 1)
      (hL : L.val.card = j) : exteriorKoszulCoordinate r f (q + 1) L =
      ((ExteriorAlgebra.koszulComplex A r f).extendXIso
          ComplexShape.embeddingDownNat hj).hom ≫
        ModuleCat.ofHom
          (((Finsupp.basisSingleOne : Module.Basis (Fin r) A (Fin r →₀ A)).exteriorPower
            j).coord ⟨L.val, hL⟩) := by
    have he : j = (-(q + 1)).toNat := by
      change -(j : ℤ) = q + 1 at hj
      omega
    rcases he with rfl
    rfl
  unfold exteriorKoszulCoefficient
  rw [hb (k + 1) hq hi, hp k hq' rfl]
  rw [HomologicalComplex.extend_d_eq _ _ hq hq']
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  have hd : (ExteriorAlgebra.koszulComplex A r f).d (k + 1) k =
      ModuleCat.ofHom (ExteriorAlgebra.koszulBoundary A r f k) := by
    dsimp only [ExteriorAlgebra.koszulComplex]
    exact ChainComplex.of_d _ _ k
  rw [hd]
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  change (((Finsupp.basisSingleOne :
    Module.Basis (Fin r) A (Fin r →₀ A)).exteriorPower k).coord ⟨L.val, rfl⟩)
      (ExteriorAlgebra.koszulBoundary A r f k
        (((Finsupp.basisSingleOne : Module.Basis (Fin r) A (Fin r →₀ A)).exteriorPower
          (k + 1)) ⟨I.val, hi⟩)) = _
  rw [boundary_basis]
  simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  apply Finset.sum_bij (fun i _ ↦ I.val.orderEmbOfFin hi i)
  · intro i _
    exact I.val.orderEmbOfFin_mem hi i
  · intro i _ j _ hij
    exact (I.val.orderEmbOfFin hi).injective hij
  · intro i hi'
    obtain ⟨j, hj⟩ := (show i ∈ Set.range (I.val.orderEmbOfFin hi) from
      (I.val.range_orderEmbOfFin hi).symm ▸ hi')
    exact ⟨j, Finset.mem_univ j, hj⟩
  · intro i _
    rw [earlier_card I.val hi i]
    have hsign : (-1 : A) ^ (i.val + 2) = (-1 : A) ^ i.val := by
      rw [pow_add, neg_one_sq, mul_one]
    simp only [hsign, smul_eq_mul]
    by_cases h : I.val.erase (I.val.orderEmbOfFin hi i) = L.val
    · simp [h]
    · simp [h, Ne.symm h, Subtype.ext_iff]

private theorem scalar_sum_comp
    {C : Type w} [SmallCategory C] {T : GrothendieckTopology C}
    (O : Sheaf T CommRingCat.{w}) {A : Type w} [CommRing A]
    (ρ : A →+* End (SheafOfModules.unit
      ((sheafCompose T (forget₂ CommRingCat RingCat)).obj O)))
    {M : ringedSiteModules ((sheafCompose T (forget₂ CommRingCat RingCat)).obj O)}
    {r : ℕ} (I : Finset (Fin r)) (c : Fin r → A)
    (f : SheafOfModules.unit
      ((sheafCompose T (forget₂ CommRingCat RingCat)).obj O) ⟶ M) :
    (ρ (∑ i ∈ I, c i)).asHom ≫ f = ∑ i ∈ I, (ρ (c i)).asHom ≫ f := by
  rw [map_sum, End.sum_asHom]
  exact Preadditive.sum_comp I (fun i ↦ (ρ (c i)).asHom) f

/-- The differential of a specified negative pure tensor has the actual exterior
contraction coefficients. This fixes every basis map in advance and concerns one
boundary of one negative tensor; there is no choice of coordinates or duality.

Source: Stacks Project, more-algebra.tex, Tags 0622 and 0664;
algebraization.tex, Tag 0A0E. -/
theorem ringedNegativeKoszulBasis_exterior_d
    {C : Type w} [SmallCategory C] {T : GrothendieckTopology C}
    (O : Sheaf T CommRingCat.{w}) {A : Type w} [CommRing A]
    (ρ : A →+* End (SheafOfModules.unit
      ((sheafCompose T (forget₂ CommRingCat RingCat)).obj O)))
    (r : ℕ) (a : Fin r → A)
    (s : Fin r → (O.obj ⋙ forget CommRingCat).sections)
    (hρ : ∀ i, ρ (a i) = ringedKoszulScalar O (s i))
    (n : ℕ) (q : ℤ) (I : exteriorKoszulIndex r q) :
    ringedNegativeKoszulBasis O r s n I.val q ≫
        (ringedNegativeKoszul O r s n).d q (q + 1) =
      ∑ L : exteriorKoszulIndex r (q + 1),
        (ρ (exteriorKoszulCoefficient r (fun i ↦ a i ^ (n + 1)) q I L)).asHom ≫
          ringedNegativeKoszulBasis O r s n L.val (q + 1) := by
  classical
  rw [ringedNegativeKoszulBasis_signed_d O ρ r a s hρ n q I]
  simp only [coefficient_formula, scalar_sum_comp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have he : q + 1 = -((I.val.erase i).card : ℤ) := by
    have hcard : (I.val.erase i).card = I.val.card - 1 := Finset.card_erase_of_mem hi
    have hI : q = -(I.val.card : ℤ) := I.property
    have hpos : 0 < I.val.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  symm
  rw [Finset.sum_eq_single ⟨I.val.erase i, he⟩]
  · simp only [ite_true]
  · intro L _ hL
    have hne : I.val.erase i ≠ L.val := by
      intro h
      exact hL (Subtype.ext h.symm)
    simp only [ite_eq_right hne, map_zero, End.zero_asHom, zero_comp]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end CategoryTheory
