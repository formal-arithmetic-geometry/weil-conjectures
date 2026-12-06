/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RingTheory.Finiteness.Cardinality
public import WeilConjectures.CategoryTheory.DerivedCategory.Perfect
public import WeilConjectures.CategoryTheory.DerivedCategory.TraceLaws

/-!
# Filtered additivity of the trace for complexes of projective modules

Let `R` be a commutative ring. This file extends filtered additivity of the categorical trace in
`D(R)` (`DerivedCategory.trace_eq_trace_add_trace_of_shortExact`) from short exact sequences of
bounded complexes of finitely generated free modules to bounded complexes of finitely generated
projective modules.

## Main results

- `DerivedCategory.trace_eq_algebraMap_sum_negOnePow_trace_prodMap`: the trace of a chain
  endomorphism `v` of a bounded complex `P` is the alternating sum of the traces of
  `v ^ i × 0` on `P ^ i × N ^ i`, for modules `N ^ i` making `P ^ i × N ^ i` finite free.
- `DerivedCategory.trace_eq_trace_add_trace_of_shortExact_of_projective`: filtered additivity of
  the trace for a short exact sequence of bounded complexes whose outer terms are finitely
  generated projective in each degree.

## Implementation details

Mathlib's `LinearMap.trace` vanishes on modules without a finite basis, so the terms of a complex
of projective modules are made free by adding complements `N ^ i` with zero differential and zero
endomorphism (`DerivedCategory.padComplex`). The trace does not change, by cyclicity of the trace
applied to the inclusion of `P` into the padded complex and the projection back.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace DerivedCategory

variable {R : Type u} [CommRing R]

/-- A finitely generated projective module `M` has a complement `N` such that `M × N` is finite
free; `N` may be taken to be zero if `M` is. -/
lemma exists_free_prod (M : ModuleCat.{u} R) [Module.Projective R M] [Module.Finite R M] :
    ∃ N : ModuleCat.{u} R, Module.Free R (M × N) ∧ Module.Finite R (M × N) ∧
      (Subsingleton M → Subsingleton N) := by
  by_cases hM : Subsingleton M
  · exact ⟨ModuleCat.of R PUnit, inferInstance, inferInstance, fun _ ↦ inferInstance⟩
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hexact : Function.Exact (LinearMap.ker π).subtype π := fun x ↦ by simp
  let e := (hexact.splitSurjectiveEquiv (Submodule.subtype_injective _) ⟨s, hs⟩).1
  let e' : (M × LinearMap.ker π) ≃ₗ[R] (Fin n → R) :=
    (LinearEquiv.prodComm R _ _).trans e.symm
  exact ⟨ModuleCat.of R (LinearMap.ker π), Module.Free.of_equiv e'.symm,
    Module.Finite.equiv e'.symm, fun h ↦ (hM h).elim⟩

/-- The complex with terms `P ^ i × N ^ i` and differential `d × 0`. -/
noncomputable def padComplex (P : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ → ModuleCat.{u} R) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X i := ModuleCat.of R (P.X i × N i)
  d i j := ModuleCat.ofHom ((P.d i j).hom.prodMap (0 : N i →ₗ[R] N j))
  shape i j h := by
    ext1
    refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> simp [P.shape i j h]
  d_comp_d' i j k _ _ := by
    ext1
    refine LinearMap.ext fun x ↦ Prod.ext ?_ ?_ <;> simp [← ModuleCat.comp_apply]

/-- The inclusion `P ⟶ padComplex P N`, `x ↦ (x, 0)`. -/
noncomputable def padInl (P : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ → ModuleCat.{u} R) :
    P ⟶ padComplex P N where
  f i := ModuleCat.ofHom (LinearMap.inl R _ _)
  comm' i j _ := by
    ext x
    simp [padComplex]

/-- The projection `padComplex P N ⟶ P`, `(x, y) ↦ x`. -/
noncomputable def padFst (P : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ → ModuleCat.{u} R) :
    padComplex P N ⟶ P where
  f i := ModuleCat.ofHom (LinearMap.fst R _ _)
  comm' i j _ := by
    ext ⟨x, y⟩
    simp [padComplex]

@[reassoc (attr := simp)]
lemma padInl_padFst (P : CochainComplex (ModuleCat.{u} R) ℤ) (N : ℤ → ModuleCat.{u} R) :
    padInl P N ≫ padFst P N = 𝟙 P := by
  ext i x
  rfl

lemma hom_f_padFst_comp_comp_padInl {P : CochainComplex (ModuleCat.{u} R) ℤ}
    (N : ℤ → ModuleCat.{u} R) (v : P ⟶ P) (i : ℤ) :
    ((padFst P N ≫ v ≫ padInl P N).f i).hom = (v.f i).hom.prodMap 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rfl

/-- A complex that vanishes outside a finite set of degrees is bounded. -/
lemma exists_isStrictlyGE_isStrictlyLE (P : CochainComplex (ModuleCat.{u} R) ℤ) (s : Finset ℤ)
    (hs : ∀ i ∉ s, IsZero (P.X i)) : ∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b := by
  let B : ℕ := s.sup Int.natAbs
  have h (i : ℤ) (hi : B < i.natAbs) : IsZero (P.X i) :=
    hs i fun hi' ↦ by have : i.natAbs ≤ B := Finset.le_sup (f := Int.natAbs) hi'; omega
  refine ⟨-(B : ℤ), B, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ h i (by omega)
  · rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ h i (by omega)

variable [HasDerivedCategory.{u} (ModuleCat.{u} R)]
  [Abelian.HasFunctorialFlatResolution (ModuleCat.{u} R)]

/-- The trace of a chain endomorphism `v` of a complex `P` vanishing outside a finite set `s` of
degrees is the alternating sum over `s` of the traces of `v ^ i × 0` on `P ^ i × N ^ i`, for
modules `N ^ i` vanishing outside `s` and making `P ^ i × N ^ i` finite free. -/
theorem trace_eq_algebraMap_sum_negOnePow_trace_prodMap
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (v : P ⟶ P) (N : ℤ → ModuleCat.{u} R)
    (s : Finset ℤ) (hs : ∀ i ∉ s, IsZero (P.X i) ∧ IsZero (N i))
    (hfree : ∀ i, Module.Free R (P.X i × N i)) (hfin : ∀ i, Module.Finite R (P.X i × N i))
    (K : DerivedCategory (ModuleCat.{u} R)) [HasRightDual K] (w : K ⟶ K)
    (e : K ≅ Q.obj P) (hw : w ≫ e.hom = e.hom ≫ Q.map v) :
    letI := braidedCategory' (ModuleCat.{u} R)
    MonoidalCategory.trace w =
      (algebraMap R (End (𝟙_ (DerivedCategory (ModuleCat.{u} R))))
        (∑ i ∈ s, (i.negOnePow : ℤ) •
          LinearMap.trace R (P.X i × N i) ((v.f i).hom.prodMap 0))).asHom := by
  let := braidedCategory' (ModuleCat.{u} R)
  have hzero (i : ℤ) (hi : i ∉ s) : IsZero ((padComplex P N).X i) := by
    have := ModuleCat.subsingleton_of_isZero (hs i hi).1
    have := ModuleCat.subsingleton_of_isZero (hs i hi).2
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R (P.X i × N i))
  obtain ⟨a, b, _, _⟩ := exists_isStrictlyGE_isStrictlyLE _ s hzero
  have : HasRightDual (Q.obj (padComplex P N)) :=
    (IsPerfect.isDualizable (isPerfect_Q_obj _ a b fun i ↦
      have := hfree i
      have := hfin i
      ⟨Module.Projective.of_free (R := R) (P := P.X i × N i),
        inferInstanceAs (Module.Finite R (P.X i × N i))⟩)).some
  have : HasRightDual (Q.obj P) := hasRightDualOfIso e.symm
  rw [trace_eq_of_iso e w (Q.map v) hw]
  have key : MonoidalCategory.trace (Q.map v) =
      MonoidalCategory.trace (Q.map (padFst P N ≫ v ≫ padInl P N)) := by
    rw [Functor.map_comp, trace_comp_comm, Functor.map_comp, Category.assoc,
      ← Functor.map_comp, padInl_padFst, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [key, trace_eq_algebraMap_sum_negOnePow_linearMapTrace (padComplex P N)
    (padFst P N ≫ v ≫ padInl P N) s hzero hfree hfin _ _ (Iso.refl _)
    (by rw [Iso.refl_hom, Category.id_comp, Category.comp_id])]
  simp only [hom_f_padFst_comp_comp_padInl]
  rfl

/-- Filtered additivity of the trace for complexes of projective modules: let
`0 → P' → P → P'' → 0` be a short exact sequence `S` of complexes of `R`-modules vanishing
outside a finite set of degrees, with `P'` and `P''` finitely generated projective in each
degree, and let `φ = (v', v, v'')` be an endomorphism of `S`. Then the categorical traces in
`D(R)` satisfy `tr (v ∣ P) = tr (v' ∣ P') + tr (v'' ∣ P'')`. -/
theorem trace_eq_trace_add_trace_of_shortExact_of_projective
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ)) (hS : S.ShortExact) (φ : S ⟶ S)
    (s : Finset ℤ) (hs : ∀ i ∉ s, IsZero (S.X₂.X i))
    (hproj₁ : ∀ i, Module.Projective R (S.X₁.X i)) (hfin₁ : ∀ i, Module.Finite R (S.X₁.X i))
    (hproj₃ : ∀ i, Module.Projective R (S.X₃.X i)) (hfin₃ : ∀ i, Module.Finite R (S.X₃.X i))
    (K₁ K₂ K₃ : DerivedCategory (ModuleCat.{u} R)) [HasRightDual K₁] [HasRightDual K₂]
    [HasRightDual K₃] (w₁ : K₁ ⟶ K₁) (w₂ : K₂ ⟶ K₂) (w₃ : K₃ ⟶ K₃)
    (e₁ : K₁ ≅ Q.obj S.X₁) (e₂ : K₂ ≅ Q.obj S.X₂) (e₃ : K₃ ≅ Q.obj S.X₃)
    (hw₁ : w₁ ≫ e₁.hom = e₁.hom ≫ Q.map φ.τ₁) (hw₂ : w₂ ≫ e₂.hom = e₂.hom ≫ Q.map φ.τ₂)
    (hw₃ : w₃ ≫ e₃.hom = e₃.hom ≫ Q.map φ.τ₃) :
    letI := braidedCategory' (ModuleCat.{u} R)
    MonoidalCategory.trace w₂ = MonoidalCategory.trace w₁ + MonoidalCategory.trace w₃ := by
  let := braidedCategory' (ModuleCat.{u} R)
  have hS' (i : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i
  have hexact (i : ℤ) : Function.Exact (S.f.f i) (S.g.f i) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS' i).exact
  have hinj (i : ℤ) : Function.Injective (S.f.f i) := (hS' i).moduleCat_injective_f
  have hsurj (i : ℤ) : Function.Surjective (S.g.f i) := (hS' i).moduleCat_surjective_g
  have hs₁ (i : ℤ) (hi : i ∉ s) : Subsingleton (S.X₁.X i) := by
    have := ModuleCat.subsingleton_of_isZero (hs i hi)
    exact ⟨fun x y ↦ hinj i (Subsingleton.elim _ _)⟩
  have hs₃ (i : ℤ) (hi : i ∉ s) : Subsingleton (S.X₃.X i) := by
    have := ModuleCat.subsingleton_of_isZero (hs i hi)
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj i x
    obtain ⟨y, rfl⟩ := hsurj i y
    rw [Subsingleton.elim x y]
  choose N₁ hfree₁ hfin₁' hN₁ using fun i ↦
    have := hproj₁ i
    have := hfin₁ i
    exists_free_prod (S.X₁.X i)
  choose N₃ hfree₃ hfin₃' hN₃ using fun i ↦
    have := hproj₃ i
    have := hfin₃ i
    exists_free_prod (S.X₃.X i)
  let N₂ (i : ℤ) : ModuleCat.{u} R := ModuleCat.of R (N₁ i × N₃ i)
  let f' (i : ℤ) : (S.X₁.X i × N₁ i) →ₗ[R] (S.X₂.X i × N₂ i) :=
    (S.f.f i).hom.prodMap (LinearMap.inl R _ _)
  let g' (i : ℤ) : (S.X₂.X i × N₂ i) →ₗ[R] (S.X₃.X i × N₃ i) :=
    (S.g.f i).hom.prodMap (LinearMap.snd R _ _)
  have hexact' (i : ℤ) : Function.Exact (f' i) (g' i) := by
    rintro ⟨x, y, z⟩
    constructor
    · intro h
      have h₁ : S.g.f i x = 0 := congrArg Prod.fst h
      have h₂ : z = 0 := congrArg Prod.snd h
      obtain ⟨a, ha⟩ := (hexact i x).1 h₁
      subst h₂
      exact ⟨(a, y), Prod.ext ha rfl⟩
    · rintro ⟨⟨a, b⟩, h⟩
      have h₁ : S.f.f i a = x := congrArg Prod.fst h
      have h₂ : (0 : N₃ i) = z := congrArg Prod.snd (congrArg Prod.snd h)
      subst h₂
      exact Prod.ext ((hexact i x).2 ⟨a, h₁⟩) rfl
  have hinj' (i : ℤ) : Function.Injective (f' i) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    exact Prod.ext (hinj i (congrArg Prod.fst h)) (congrArg Prod.fst (congrArg Prod.snd h))
  have hsurj' (i : ℤ) : Function.Surjective (g' i) := by
    rintro ⟨x, z⟩
    obtain ⟨y, rfl⟩ := hsurj i x
    exact ⟨⟨y, 0, z⟩, rfl⟩
  have hfree₂ (i : ℤ) : Module.Free R (S.X₂.X i × N₂ i) :=
    have := hfree₁ i
    have := hfree₃ i
    Module.Free.of_exact (hexact' i) (hinj' i) (hsurj' i)
  have hfin₂ (i : ℤ) : Module.Finite R (S.X₂.X i × N₂ i) :=
    have := hfin₃' i
    have := hfin₁' i
    Module.Finite.of_exact (hexact' i) (hsurj' i)
  have hzero (i : ℤ) (hi : i ∉ s) (M : ModuleCat.{u} R) [Subsingleton M] : IsZero M :=
    ModuleCat.isZero_of_subsingleton M
  rw [trace_eq_algebraMap_sum_negOnePow_trace_prodMap S.X₁ φ.τ₁ N₁ s
      (fun i hi ↦ have := hs₁ i hi; have := hN₁ i this; ⟨hzero i hi _, hzero i hi _⟩)
      hfree₁ hfin₁' K₁ w₁ e₁ hw₁,
    trace_eq_algebraMap_sum_negOnePow_trace_prodMap S.X₂ φ.τ₂ N₂ s
      (fun i hi ↦ have := hN₁ i (hs₁ i hi); have := hN₃ i (hs₃ i hi);
        ⟨hs i hi, hzero i hi (ModuleCat.of R (N₁ i × N₃ i))⟩)
      hfree₂ hfin₂ K₂ w₂ e₂ hw₂,
    trace_eq_algebraMap_sum_negOnePow_trace_prodMap S.X₃ φ.τ₃ N₃ s
      (fun i hi ↦ have := hs₃ i hi; have := hN₃ i this; ⟨hzero i hi _, hzero i hi _⟩)
      hfree₃ hfin₃' K₃ w₃ e₃ hw₃]
  refine congrArg End.asHom
    ((congrArg (algebraMap R (End (𝟙_ (DerivedCategory (ModuleCat.{u} R))))) ?_).trans
      (map_add _ _ _))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_add]
  have := hfree₁ i
  have := hfree₃ i
  have := hfin₁' i
  have := hfin₃' i
  refine congrArg _ (LinearMap.trace_eq_trace_add_trace_of_exact (hexact' i) (hinj' i)
    (hsurj' i) ?_ ?_)
  · have h := congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom φ.comm₁₂ i)
    refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ rfl
    exact (LinearMap.congr_fun h x).symm
  · have h := congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom φ.comm₂₃ i)
    refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ rfl
    exact LinearMap.congr_fun h x

end DerivedCategory
