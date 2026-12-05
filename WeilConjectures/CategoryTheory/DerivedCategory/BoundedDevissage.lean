/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Triangulated.Functor
public import WeilConjectures.FromJoel.Algebra.Homology.Embedding.ComplementaryTrunc

/-!
# Dévissage of bounded complexes along the stupid filtration

A property of objects of the derived category which is closed under isomorphisms and
extensions holds for every bounded complex whose terms, placed in a single degree, have the
property.

## References

* Stacks Project, Tag 0FCL (stupid filtrations)
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits Pretriangulated

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A complex concentrated in one degree is the single complex on its term. -/
noncomputable def isoSingleOfIsStrictly (K : CochainComplex A ℤ) (n : ℤ)
    [K.IsStrictlyGE n] [K.IsStrictlyLE n] :
    K ≅ (CochainComplex.singleFunctor A n).obj (K.X n) where
  hom := HomologicalComplex.mkHomToSingle (𝟙 _) (fun i hi ↦
    (K.isZero_of_isStrictlyGE n i (by change i + 1 = n at hi; omega)).eq_of_src _ _)
  inv := HomologicalComplex.mkHomFromSingle (𝟙 _) (fun i hi ↦
    (K.isZero_of_isStrictlyLE n i (by change n + 1 = i at hi; omega)).eq_of_tgt _ _)
  hom_inv_id := by
    ext i
    obtain hi | rfl | hi := lt_trichotomy i n
    · exact (K.isZero_of_isStrictlyGE n i hi).eq_of_src _ _
    · simp
    · exact (K.isZero_of_isStrictlyLE n i hi).eq_of_src _ _
  inv_hom_id := by
    apply HomologicalComplex.from_single_hom_ext
    simp

/-- Dévissage along the stupid filtration: a property of objects of the derived category,
closed under isomorphisms and extensions, holds for every bounded complex whose terms,
placed in any single degree, have the property. -/
theorem prop_of_isStrictlyGE_of_isStrictlyLE (P : DerivedCategory A → Prop)
    (hiso : ∀ {X Y : DerivedCategory A}, (X ≅ Y) → P X → P Y)
    (hext : ∀ T ∈ distTriang (DerivedCategory A), P T.obj₁ → P T.obj₃ → P T.obj₂)
    (S : A → Prop) (hS : ∀ {M N : A}, (M ≅ N) → S M → S N) (hS₀ : ∀ M : A, IsZero M → S M)
    (hsingle : ∀ (q : ℤ) (M : A), S M → P (Q.obj ((CochainComplex.singleFunctor A q).obj M)))
    (n : ℕ) (a : ℤ) (K : CochainComplex A ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE (a + n)]
    (hK : ∀ q, S (K.X q)) : P (Q.obj K) := by
  induction n generalizing K with
  | zero =>
    have : K.IsStrictlyLE a := by simpa using (inferInstance : K.IsStrictlyLE (a + (0 : ℕ)))
    exact hiso (Q.mapIso (isoSingleOfIsStrictly K a)).symm (hsingle a _ (hK a))
  | succ n ih =>
    let b : ℤ := a + n
    let ac := ComplexShape.Embedding.embeddingUpInt_areComplementary b (b + 1) rfl
    let T := K.shortComplexStupidTrunc ac
    have hT : T.ShortExact :=
      HomologicalComplex.shortExact_of_degreewise_shortExact _
        (fun i ↦ (K.shortComplexStupidTruncSplitting ac i).shortExact)
    have h₁ : P (Q.obj T.X₁) := by
      have : CochainComplex.IsStrictlyGE T.X₁ (b + 1) :=
        (CochainComplex.isStrictlyGE_iff _ _).2
        (fun i hi ↦ K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE (b + 1)) i
          (fun j hj ↦ by simp at hj; omega))
      have : CochainComplex.IsStrictlyLE T.X₁ (b + 1) :=
        (CochainComplex.isStrictlyLE_iff _ _).2
        (fun i hi ↦ by
          by_cases h : b + 1 ≤ i
          · obtain ⟨j, rfl⟩ : ∃ j : ℕ, b + 1 + j = i := ⟨(i - (b + 1)).toNat, by omega⟩
            exact (K.isZero_of_isStrictlyLE (a + (n + 1 : ℕ)) _ (by omega)).of_iso
              (K.stupidTruncXIso (ComplexShape.embeddingUpIntGE (b + 1)) (i := j) rfl)
          · exact K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE (b + 1)) i
              (fun j hj ↦ by simp at hj; omega))
      exact hiso (Q.mapIso (isoSingleOfIsStrictly T.X₁ (b + 1))).symm
        (hsingle _ _ (hS (K.stupidTruncXIso (ComplexShape.embeddingUpIntGE (b + 1))
          (i := 0) (by simp)).symm (hK _)))
    have h₃ : P (Q.obj T.X₃) := by
      have hX (i : ℤ) : S (T.X₃.X i) := by
        by_cases h : i ≤ b
        · obtain ⟨j, rfl⟩ : ∃ j : ℕ, b - j = i := ⟨(b - i).toNat, by omega⟩
          exact hS (K.stupidTruncXIso (ComplexShape.embeddingUpIntLE b) (i := j) rfl).symm
            (hK _)
        · exact hS₀ _ (K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntLE b) i
            (fun j hj ↦ by simp at hj; omega))
      have : CochainComplex.IsStrictlyGE T.X₃ a :=
        (CochainComplex.isStrictlyGE_iff _ _).2
        (fun i hi ↦ by
          obtain ⟨j, rfl⟩ : ∃ j : ℕ, b - j = i := ⟨(b - i).toNat, by omega⟩
          exact (K.isZero_of_isStrictlyGE a _ hi).of_iso
            (K.stupidTruncXIso (ComplexShape.embeddingUpIntLE b) (i := j) rfl))
      have : CochainComplex.IsStrictlyLE T.X₃ (a + n) :=
        (CochainComplex.isStrictlyLE_iff _ _).2
        (fun i hi ↦ K.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntLE b) i
          (fun j hj ↦ by simp at hj; omega))
      exact ih T.X₃ hX
    exact hext _ (triangleOfSES_distinguished hT) h₁ h₃


end DerivedCategory

namespace CategoryTheory.Pretriangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : D ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] (c : 𝟭 D ⟶ G) [NatTrans.CommShift c ℤ]

/-- For a natural transformation `𝟭 ⟶ G` to a triangulated functor which is compatible with
the shifts, the objects at which it is invertible satisfy two-out-of-three in distinguished
triangles. -/
theorem isIso_app_obj₂_of_distinguished (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : IsIso (c.app T.obj₁)) (h₃ : IsIso (c.app T.obj₃)) : IsIso (c.app T.obj₂) := by
  have hs := NatTrans.shift_app_comm c (1 : ℤ) T.obj₁
  simp only [Functor.commShiftIso_id_hom_app, Functor.id_obj] at hs
  erw [Category.id_comp] at hs
  let φ : T ⟶ G.mapTriangle.obj T := Triangle.homMk _ _ (c.app _) (c.app _) (c.app _)
    (c.naturality T.mor₁) (c.naturality T.mor₂) (by
      dsimp
      rw [hs, ← reassoc_of% (c.naturality T.mor₃)])
  exact isIso₂_of_isIso₁₃ φ hT (G.map_distinguished T hT) h₁ h₃


/-- For a natural transformation `𝟭 ⟶ G` compatible with the shifts, the objects at which it
is invertible are stable under shifts. -/
theorem isIso_app_shift_of_isIso {C : Type*} [Category* C] [HasShift C ℤ] (G : C ⥤ C)
    [G.CommShift ℤ] (c : 𝟭 C ⟶ G) [NatTrans.CommShift c ℤ] (X : C) (n : ℤ)
    (h : IsIso (c.app X)) : IsIso (c.app (X⟦n⟧)) := by
  have hs := NatTrans.shift_app_comm c n X
  simp only [Functor.commShiftIso_id_hom_app, Functor.id_obj] at hs
  erw [Category.id_comp] at hs
  have : IsIso (c.app (X⟦n⟧) ≫ (G.commShiftIso n).hom.app X) := by
    rw [← hs]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((G.commShiftIso n).hom.app X)

end CategoryTheory.Pretriangulated
