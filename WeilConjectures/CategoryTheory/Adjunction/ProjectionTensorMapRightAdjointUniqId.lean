/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionTensorMap
public import WeilConjectures.CategoryTheory.Adjunction.RightAdjointUniqTranspose

/-!
# The tensor map of a right adjoint of a functor isomorphic to the identity

Let `L ⊣ R` be an adjunction of endofunctors of a monoidal category with `ζ : L ≅ 𝟭`, and let
`π : L M ⊗ N ⟶ L (M ⊗ F N)` be an invertible projection map, where `λ : F ≅ 𝟭`, normalized by
`ζ` and `λ`. Then the tensor map `R M ⊗ F N ⟶ R (M ⊗ N)` is, through `R ≅ 𝟭`, the tensor
product of the identifications `R ≅ 𝟭` and `λ : F ≅ 𝟭`
(`CategoryTheory.Adjunction.projectionTensorMap_comp_rightAdjointUniq_id`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {L R F : C ⥤ C} (adj : L ⊣ R)
  (π : ∀ (M N : C), L.obj M ⊗ N ⟶ L.obj (M ⊗ F.obj N)) [∀ M N, IsIso (π M N)]
  (ζ : L ≅ 𝟭 C) (lam : F ≅ 𝟭 C)

/-- **The tensor map of a right adjoint of a functor isomorphic to the identity.** If the
projection map `π` is normalized by `ζ : L ≅ 𝟭` and `λ : F ≅ 𝟭`, then the tensor map
`R M ⊗ F N ⟶ R (M ⊗ N)` followed by `R ≅ 𝟭` is the tensor product of `R ≅ 𝟭` and `λ`. -/
lemma projectionTensorMap_comp_rightAdjointUniq_id
    (hπ : ∀ V M, ζ.inv.app V ▷ M ≫ π V M ≫ L.map (V ◁ lam.hom.app M) = ζ.inv.app (V ⊗ M))
    (A B : C) :
    adj.projectionTensorMap π A B ≫
        (rightAdjointUniq adj (Adjunction.id.ofNatIsoLeft ζ.symm)).hom.app (A ⊗ B) =
      (rightAdjointUniq adj (Adjunction.id.ofNatIsoLeft ζ.symm)).hom.app A ⊗ₘ lam.hom.app B := by
  have hA := comp_rightAdjointUniq_id_hom_app adj ζ (𝟙 (R.obj A))
  rw [Category.id_comp, Functor.map_id, Category.id_comp] at hA
  rw [comp_rightAdjointUniq_id_hom_app, map_projectionTensorMap_comp_counit, hA,
    tensorHom_def', comp_whiskerRight]
  have h := hπ (R.obj A) B
  have hinv : inv (π (R.obj A) B) = L.map (R.obj A ◁ lam.hom.app B) ≫
      ζ.hom.app (R.obj A ⊗ B) ≫ ζ.inv.app (R.obj A) ▷ B := by
    rw [IsIso.inv_eq_of_hom_inv_id]
    rw [← cancel_epi (ζ.inv.app (R.obj A) ▷ B), reassoc_of% h]
    simp
  rw [hinv]
  have hn := ζ.inv.naturality (R.obj A ◁ lam.hom.app B)
  simp only [Functor.id_map] at hn
  simp only [Category.assoc]
  rw [← reassoc_of% hn, Iso.inv_hom_id_app_assoc]
  rfl

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {L R F : C ⥤ C} (adj : L ⊣ R)
  (π : ∀ (M N : C), L.obj M ⊗ N ⟶ L.obj (M ⊗ F.obj N)) [∀ M N, IsIso (π M N)]
  (ζ : L ≅ 𝟭 C) (lam : F ≅ 𝟭 C)

/-- A variant of `CategoryTheory.Adjunction.projectionTensorMap_comp_rightAdjointUniq_id` with the
tensor product written through a bifunctor `T` equal to `curriedTensor C`. The hypothesis
`hT` only serves to state the lemma in the spelling `(T.obj M).obj N` of the tensor product used by
derived categories, which is not syntactically `M ⊗ N`. -/
lemma projectionTensorMap_comp_rightAdjointUniq_id_of_curriedTensor (T : C ⥤ C ⥤ C)
    (hT : T = curriedTensor C)
    (π : ∀ (M N : C), (T.obj (L.obj M)).obj N ⟶ L.obj ((T.obj M).obj (F.obj N)))
    [∀ M N, IsIso (π M N)]
    (hπ : ∀ V M, (T.map (ζ.inv.app V)).app M ≫ π V M ≫ L.map ((T.obj V).map (lam.hom.app M)) =
      ζ.inv.app ((T.obj V).obj M))
    (A B : C) :
    adj.homEquiv _ _ (inv (π (R.obj A) B) ≫ (T.map (adj.counit.app A)).app B) ≫
        (rightAdjointUniq adj (Adjunction.id.ofNatIsoLeft ζ.symm)).hom.app ((T.obj A).obj B) =
      (T.map ((rightAdjointUniq adj (Adjunction.id.ofNatIsoLeft ζ.symm)).hom.app A)).app _ ≫
        (T.obj _).map (lam.hom.app B) := by
  subst hT
  have := projectionTensorMap_comp_rightAdjointUniq_id adj π ζ lam hπ A B
  rw [tensorHom_def] at this
  exact this

end CategoryTheory.Adjunction
