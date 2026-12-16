/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Braided.Adjunction
public import WeilConjectures.CategoryTheory.Sites.SheafComposeBraided
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistTranspose
public import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Monoidal.RestrictScalarsBraided

/-!
# The change of coefficients of the Tate sheaves is multiplicative

Let `ρ : Λ →+* Λ'` be a morphism of commutative rings of positive characteristics, `X` a scheme
on which both characteristics are invertible, and `Res` the restriction of scalars of étale
sheaves along `ρ`, a lax monoidal functor. The change of coefficients
`Λ_X(1)^{⊗ d} ⟶ Res Λ'_X(1)^{⊗ d}` of the tensor powers of the Tate sheaves
(`AlgebraicGeometry.Etale.tateSheafPowChangeMap`) is built from its value on `Λ_X(1)`
(`AlgebraicGeometry.Etale.tateSheafChangeMap`) by the lax monoidal structure of `Res`:

* `AlgebraicGeometry.Etale.tateSheafPowChangeMap_zero`: for `d = 0` it is the unit
  `ε : 𝟙 ⟶ Res 𝟙`;
* `AlgebraicGeometry.Etale.tateSheafPowChangeMap_succ`: for `d + 1` it is the tensor product of
  the maps for `d` and for `Λ_X(1)`, followed by `μ : Res A ⊗ Res B ⟶ Res (A ⊗ B)`.

Both maps are transposes under the monoidal adjunction `Λ' ⊗_Λ - ⊣ Res`, so this comes down to the
corresponding statements for the identifications `Λ' ⊗_Λ Λ_X(1)^{⊗ d} ≅ Λ'_X(1)^{⊗ d}`
(`AlgebraicGeometry.Etale.sheafExtendScalarsTateSheafPowIso_zero` and
`AlgebraicGeometry.Etale.sheafExtendScalarsTateSheafPowIso_succ`), which use that the extension
of scalars is compatible with the braidings.
-/


@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.Etale

open Scheme

section

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {𝒞 𝒞' C D : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Category 𝒞']
  [MonoidalCategory 𝒞'] [Category C] [MonoidalCategory C] [BraidedCategory C] [Category D]
  [MonoidalCategory D] [BraidedCategory D]

omit [BraidedCategory C] [BraidedCategory D] in
/-- Under a monoidal adjunction `E ⊣ G`, the transpose of `E(A ⊗ B) ≅ E A ⊗ E B ≅ A' ⊗ B'` is the
tensor product of the transposes of `E A ≅ A'` and `E B ≅ B'`, followed by `μ`. -/
private lemma unit_app_tensor_comp_map_aux {E : C ⥤ D} {G : D ⥤ C} [E.Monoidal] [G.LaxMonoidal]
    (adj : E ⊣ G) [adj.IsMonoidal] {A B : C} {A' B' : D} (a : E.obj A ≅ A') (b : E.obj B ≅ B') :
    adj.unit.app (A ⊗ B) ≫ G.map ((Functor.Monoidal.μIso E A B).symm ≪≫ tensorIso a b).hom =
      ((adj.unit.app A ≫ G.map a.hom) ⊗ₘ (adj.unit.app B ≫ G.map b.hom)) ≫ μ G A' B' := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    Functor.map_comp, adj.unit_app_tensor_comp_map_δ_assoc, ← tensorHom_comp_tensorHom,
    Category.assoc, μ_natural]

/-- The bookkeeping behind `sheafExtendScalarsTateSheafPowIso_succ`, in the shape of the
definitions of `tateTwistSheafNatIso` and `sheafExtendScalarsTateTwistSheafIso`: the monoidal
functor `E` is the extension of scalars, `g` and `g'` are the pullbacks from the universal bases,
`L` and `M` are the Tate sheaf and its tensor power there. -/
private lemma sheafExtendScalarsTateSheafPowIso_succ_aux (E : C ⥤ D) (g : 𝒞 ⥤ C) (g' : 𝒞' ⥤ D)
    [E.Monoidal] [g.Monoidal] [g'.Monoidal]
    (hE : ∀ A B : C, E.map (β_ A B).inv ≫ δ E A B = δ E B A ≫ (β_ _ _).inv)
    {L M : 𝒞} {L' M' : 𝒞'} {T P : C} {T' P' N : D} (u : g.obj L ≅ T) (t : g.obj M ≅ P)
    (u' : g'.obj L' ≅ T') (t' : g'.obj M' ≅ P') (c : E.obj T ≅ T') (k₁ : (g ⋙ E).obj M ≅ N)
    (k₂ : g'.obj M' ≅ N) :
    E.mapIso ((Functor.Monoidal.μIso g L M).symm ≪≫ tensorIso u t ≪≫ β_ T P).symm ≪≫
        ((Functor.Monoidal.μIso (g ⋙ E) L M).symm ≪≫
          tensorIso (E.mapIso u ≪≫ c ≪≫ u'.symm) k₁) ≪≫
          ((Functor.Monoidal.μIso g' L' M').symm ≪≫ tensorIso (Iso.refl _) k₂).symm ≪≫
        (Functor.Monoidal.μIso g' L' M').symm ≪≫ tensorIso u' t' ≪≫ β_ T' P' =
      (Functor.Monoidal.μIso E P T).symm ≪≫
        tensorIso (E.mapIso t.symm ≪≫ (k₁ ≪≫ k₂.symm) ≪≫ t') c := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
    tensorIso_hom, tensorIso_inv, Iso.refl_inv, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Category.assoc, Functor.map_comp, comp_δ,
    Functor.Monoidal.μ_δ_assoc]
  rw [← E.map_comp_assoc (μ g L M), Functor.Monoidal.μ_δ, E.map_id, Category.id_comp,
    ← δ_natural_assoc, reassoc_of% (hE T P), tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    ← BraidedCategory.braiding_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  simp

end

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ') (X : Scheme.{u})

/-- Extension of scalars of étale sheaves is compatible with the inverses of the braidings. -/
@[reassoc]
private lemma map_braiding_inv_comp_δ (A B : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (Sheaf.extendScalars X.smallEtaleTopology ρ).map (β_ A B).inv ≫
        Functor.OplaxMonoidal.δ (Sheaf.extendScalars X.smallEtaleTopology ρ) A B =
      Functor.OplaxMonoidal.δ (Sheaf.extendScalars X.smallEtaleTopology ρ) B A ≫
        (β_ _ _).inv := by
  have hb :=
    (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).leftAdjointOplaxMonoidal_δ_braiding A B
  rw [← cancel_epi ((Sheaf.extendScalars X.smallEtaleTopology ρ).map (β_ A B).hom),
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ' X]

/-- The change of coefficients `Λ_X(1) ⟶ Res Λ'_X(1)` of the Tate sheaves: the transpose of
`Λ' ⊗_Λ Λ_X(1) ≅ Λ'_X(1)` (`AlgebraicGeometry.Etale.sheafExtendScalarsTateSheafIso`) under the
extension–restriction adjunction. -/
noncomputable def tateSheafChangeMap :
    tateSheaf Λ X ⟶ (Sheaf.restrictScalars X.smallEtaleTopology ρ).obj (tateSheaf Λ' X) :=
  (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).unit.app (tateSheaf Λ X) ≫
    (Sheaf.restrictScalars X.smallEtaleTopology ρ).map (sheafExtendScalarsTateSheafIso ρ X).hom

variable [NeZero (ringChar Λ)]

/-- The extension of scalars of the tensor powers of the Tate sheaves,
`Λ' ⊗_Λ Λ_X(1)^{⊗ d} ≅ Λ'_X(1)^{⊗ d}`: the identification
`AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso` of the Tate twists, read through
`AlgebraicGeometry.Etale.tateTwistSheafNatIso`. -/
noncomputable def sheafExtendScalarsTateSheafPowIso (d : ℕ) :
    (Sheaf.extendScalars X.smallEtaleTopology ρ).obj (tateSheafPow Λ X d) ≅
      tateSheafPow Λ' X d :=
  (Sheaf.extendScalars X.smallEtaleTopology ρ).mapIso (tateTwistSheafNatIso Λ X d).symm ≪≫
    sheafExtendScalarsTateTwistSheafIso ρ X d ≪≫ tateTwistSheafNatIso Λ' X d

/-- `tateSheafPowChangeMap` is the transpose of `sheafExtendScalarsTateSheafPowIso`. -/
lemma tateSheafPowChangeMap_eq (d : ℕ) :
    tateSheafPowChangeMap ρ X d =
      (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).unit.app (tateSheafPow Λ X d) ≫
        (Sheaf.restrictScalars X.smallEtaleTopology ρ).map
          (sheafExtendScalarsTateSheafPowIso ρ X d).hom := by
  simp only [tateSheafPowChangeMap, sheafExtendScalarsTateSheafPowIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp]
  rw [← (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).unit_naturality_assoc]

/-- For `d = 0`, `Λ' ⊗_Λ 𝟙 ≅ 𝟙` is the unit isomorphism of the monoidal extension of scalars. -/
lemma sheafExtendScalarsTateSheafPowIso_zero :
    sheafExtendScalarsTateSheafPowIso ρ X 0 =
      (Functor.Monoidal.εIso (Sheaf.extendScalars X.smallEtaleTopology ρ)).symm := by
  ext1
  simp only [sheafExtendScalarsTateSheafPowIso, sheafExtendScalarsTateTwistSheafIso,
    tateTwistSheafNatIso, Iso.trans_hom, Iso.symm_hom]
  rw [TensorInverse.zpowMapIso_natCast, TensorInverse.zpowMapIso_natCast,
    TensorInverse.tensorPowNatMapIso, TensorInverse.tensorPowNatMapIso, Iso.symm_symm_eq,
    Functor.mapIso_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Functor.Monoidal.εIso_inv, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.εIso_hom, Functor.OplaxMonoidal.comp_η, ← Functor.map_comp_assoc,
    Functor.Monoidal.ε_η]
  -- `rw` fails here: `𝟙 (𝟙_ _)` is not syntactically a morphism out of `tateSheafPow Λ X 0`.
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The extension of scalars of the tensor powers of the Tate sheaves is multiplicative**:
`Λ' ⊗_Λ (Λ_X(1)^{⊗ d} ⊗ Λ_X(1)) ≅ (Λ' ⊗_Λ Λ_X(1)^{⊗ d}) ⊗ (Λ' ⊗_Λ Λ_X(1)) ≅
Λ'_X(1)^{⊗ d} ⊗ Λ'_X(1)`. -/
lemma sheafExtendScalarsTateSheafPowIso_succ (d : ℕ) :
    sheafExtendScalarsTateSheafPowIso ρ X (d + 1) =
      (Functor.Monoidal.μIso (Sheaf.extendScalars X.smallEtaleTopology ρ) _ _).symm ≪≫
        tensorIso (sheafExtendScalarsTateSheafPowIso ρ X d)
          (sheafExtendScalarsTateSheafIso ρ X) := by
  simp only [sheafExtendScalarsTateSheafPowIso, sheafExtendScalarsTateTwistSheafIso,
    TensorInverse.zpowMapIso_natCast]
  exact sheafExtendScalarsTateSheafPowIso_succ_aux (Sheaf.extendScalars X.smallEtaleTopology ρ)
    (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]
    (toInvertibleExponentBase (Λ := Λ') X)^*[ModuleCat.{u + 1} Λ']
    (map_braiding_inv_comp_δ ρ X) (upperStarTateSheafIso Λ X) (tateTwistSheafNatIso Λ X d)
    (upperStarTateSheafIso Λ' X) (tateTwistSheafNatIso Λ' X d)
    (sheafExtendScalarsTateSheafIso ρ X)
    (TensorInverse.tensorPowNatMapIso _ (sheafExtendScalarsUpperStarTateSheafIso ρ X) d)
    (TensorInverse.tensorPowNatMapIso _ (Iso.refl _) d)

/-- For `d = 0`, the change of coefficients `𝟙 ⟶ Res 𝟙` of the tensor powers of the Tate sheaves
is the unit of the lax monoidal restriction of scalars. -/
lemma tateSheafPowChangeMap_zero :
    tateSheafPowChangeMap ρ X 0 =
      Functor.LaxMonoidal.ε (Sheaf.restrictScalars X.smallEtaleTopology ρ) := by
  rw [tateSheafPowChangeMap_eq, sheafExtendScalarsTateSheafPowIso_zero, Iso.symm_hom,
    Functor.Monoidal.εIso_inv]
  exact (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).unit_app_unit_comp_map_η

/-- **The change of coefficients of the Tate sheaves is multiplicative**: the change of
coefficients `Λ_X(1)^{⊗ (d + 1)} ⟶ Res Λ'_X(1)^{⊗ (d + 1)}` is the tensor product of those for
`Λ_X(1)^{⊗ d}` and `Λ_X(1)`, followed by the lax monoidal structure
`Res A ⊗ Res B ⟶ Res (A ⊗ B)` of the restriction of scalars. -/
lemma tateSheafPowChangeMap_succ (d : ℕ) :
    tateSheafPowChangeMap ρ X (d + 1) =
      (tateSheafPowChangeMap ρ X d ⊗ₘ tateSheafChangeMap ρ X) ≫
        Functor.LaxMonoidal.μ (Sheaf.restrictScalars X.smallEtaleTopology ρ) _ _ := by
  rw [tateSheafPowChangeMap_eq, sheafExtendScalarsTateSheafPowIso_succ,
    tateSheafPowChangeMap_eq]
  exact unit_app_tensor_comp_map_aux (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ) _ _

end AlgebraicGeometry.Etale
