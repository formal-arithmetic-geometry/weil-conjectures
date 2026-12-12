module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.TensorInverseZPowMap

@[expose] public section

namespace CategoryTheory.MonoidalCategory.TensorInverse

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D D' : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  [Category D'] [MonoidalCategory D']

/-- A monoidal natural transformation `β : F ⋙ H ⟶ F'` carries the isomorphisms
`F(L^{⊗ n}) ≅ L'^{⊗ n}` induced by `h : F L ≅ L'` to those induced by `h' : F' L ≅ L''`, through
the isomorphisms `H(L'^{⊗ n}) ≅ L''^{⊗ n}` induced by `k : H L' ≅ L''`, if `β`, `h`, `h'` and `k`
are compatible. -/
lemma app_comp_tensorPowNatMapIso_hom (F : C ⥤ D) (H : D ⥤ D') (F' : C ⥤ D') [F.Monoidal]
    [H.Monoidal] [F'.Monoidal] (β : F ⋙ H ⟶ F') [hβ : NatTrans.IsMonoidal β] {L : C} {L' : D}
    {L'' : D'} (h : F.obj L ≅ L') (h' : F'.obj L ≅ L'') (k : H.obj L' ≅ L'')
    (hk : β.app L ≫ h'.hom = H.map h.hom ≫ k.hom) (n : ℕ) :
    β.app (tensorPowNat L n) ≫ (tensorPowNatMapIso F' h' n).hom =
      H.map (tensorPowNatMapIso F h n).hom ≫ (tensorPowNatMapIso H k n).hom := by
  induction n with
  | zero =>
    have hu := NatTrans.IsMonoidal.unit (τ := β)
    simp only [tensorPowNatMapIso, Iso.symm_hom, Functor.Monoidal.εIso_inv]
    change β.app (𝟙_ C) ≫ _ = _
    rw [← cancel_epi (ε (F ⋙ H)), reassoc_of% hu, Functor.Monoidal.ε_η]
    simp [← Functor.map_comp_assoc]
  | succ n ih =>
    have ht := NatTrans.IsMonoidal.tensor (τ := β) L (tensorPowNat L n)
    simp only [tensorPowNatMapIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
      tensorIso_hom]
    change β.app (L ⊗ tensorPowNat L n) ≫ _ = _
    rw [← cancel_epi (μ (F ⋙ H) L (tensorPowNat L n)), reassoc_of% ht,
      Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, hk, ih, ← tensorHom_comp_tensorHom]
    simp only [Functor.LaxMonoidal.comp_μ, Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc H (μ F _ _), Functor.Monoidal.μ_δ, Functor.map_id,
      Category.id_comp, ← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ_assoc]

end CategoryTheory.MonoidalCategory.TensorInverse
