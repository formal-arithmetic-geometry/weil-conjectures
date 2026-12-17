/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateComparisonTransport
public import WeilConjectures.CategoryTheory.Monoidal.KernelAdjunctionUnit

/-!
# Transport of the left projection map along comparison functors

Let `F ⊣ G` be an adjunction with `F : C ⥤ D` strong monoidal and `N : C`. The left projection
map `N ⊗ G M ⟶ G (F N ⊗ M)` (`CategoryTheory.Adjunction.monoidalProjectionLeft`) is the mate of
the comparison `F (N ⊗ X) ⟶ F N ⊗ F X` given by `δ`. Given a second adjunction `F' ⊣ G'`,
comparison functors `ΦC`, `ΦD` with `φ : F ⋙ ΦD ≅ ΦC ⋙ F'`, functors `T'`, `H'` with
identifications `ζC : (N ⊗ -) ⋙ ΦC ≅ ΦC ⋙ T'` and `ζD : (F N ⊗ -) ⋙ ΦD ≅ ΦD ⋙ H'`, and a
transformation `α : T' ⋙ F' ⟶ F' ⋙ H'` which corresponds to `δ` through these identifications,
the comparison `ΦC` carries the left projection map to the mate of `α`, the right adjoints being
compared by the mate of `φ`.

## Main statements

* `CategoryTheory.Adjunction.mateEquiv_tensorLeftδ`: the left projection map is the mate of `δ`.
* `CategoryTheory.Adjunction.map_monoidalProjectionLeft_comp_mateEquiv_app`: the transport of
  the left projection map.
* `CategoryTheory.Adjunction.map_inv_monoidalProjectionLeft_comp_eq`: its inverse form.
* `CategoryTheory.eq_comp_comp_hom_comp_map_inv_of_eq`: rewriting the inverse of `F a ≫ c⁻¹`.
* `CategoryTheory.Functor.map_comp_inv_app_comp_isoWhiskerRight_trans_hom_app`: precomposition
  of a comparison `isoWhiskerRight e Φ ≪≫ ζ` with `Φ` of the inverse of `e`.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.OplaxMonoidal

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- The comparison `F (N ⊗ X) ⟶ F N ⊗ F X` of a strong monoidal functor, as a natural
transformation `(N ⊗ -) ⋙ F ⟶ F ⋙ (F N ⊗ -)`. -/
@[simps]
def tensorLeftδ (N : C) : tensorLeft N ⋙ F ⟶ F ⋙ tensorLeft (F.obj N) where
  app X := δ F N X
  naturality _ _ f := (δ_natural_right F N f).symm

/-- The left projection map `N ⊗ G M ⟶ G (F N ⊗ M)` is the mate of `δ`. -/
theorem mateEquiv_tensorLeftδ (N : C) :
    mateEquiv adj adj (tensorLeftδ N) = adj.monoidalProjectionLeftNatTrans N := by
  ext M
  simp [mateEquiv, monoidalProjectionLeftNatTrans, monoidalProjectionLeft, homEquiv_unit]

variable {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : F' ⊣ G') {ΦC : C ⥤ C'} {ΦD : D ⥤ D'}
  (φ : F ⋙ ΦD ≅ ΦC ⋙ F') {N : C} {T' : C' ⥤ C'} {H' : D' ⥤ D'}
  (ζC : tensorLeft N ⋙ ΦC ≅ ΦC ⋙ T') (ζD : tensorLeft (F.obj N) ⋙ ΦD ≅ ΦD ⋙ H')
  (α : T' ⋙ F' ⟶ F' ⋙ H')

/-- **Transport of the left projection map.** If `α : T' ⋙ F' ⟶ F' ⋙ H'` corresponds to
`δ : F (N ⊗ X) ⟶ F N ⊗ F X` through `φ`, `ζC` and `ζD`, then the comparison `ΦC` carries the left
projection map `N ⊗ G M ⟶ G (F N ⊗ M)` to the mate of `α`. -/
theorem map_monoidalProjectionLeft_comp_mateEquiv_app
    (hα : ∀ X : C, ΦD.map (δ F N X) =
      φ.hom.app (N ⊗ X) ≫ F'.map (ζC.hom.app X) ≫ α.app (ΦC.obj X) ≫
        H'.map (φ.inv.app X) ≫ ζD.inv.app (F.obj X)) (M : D) :
    ΦC.map (adj.monoidalProjectionLeft N M) ≫
        (mateEquiv adj adj' φ.inv).app (F.obj N ⊗ M) =
      ζC.hom.app (G.obj M) ≫ T'.map ((mateEquiv adj adj' φ.inv).app M) ≫
        (mateEquiv adj' adj' α).app (ΦD.obj M) ≫ G'.map (ζD.inv.app M) := by
  have h := mateEquiv_app_transport adj adj adj' adj' (tensorLeftδ N) α φ φ ζC ζD hα M
  rwa [mateEquiv_tensorLeftδ] at h

/-- **Transport of the inverse of the left projection map.** Under the hypothesis of
`map_monoidalProjectionLeft_comp_mateEquiv_app`, if the left projection map at `M` and the mate
of `α` at `ΦD M` are invertible, then `ΦC` of the inverse of the left projection map, followed by
`ζC` and the comparison of the right adjoints, is the comparison of the right adjoints followed by
`ζD` and the inverse of the mate of `α`. -/
theorem map_inv_monoidalProjectionLeft_comp_eq
    (hα : ∀ X : C, ΦD.map (δ F N X) =
      φ.hom.app (N ⊗ X) ≫ F'.map (ζC.hom.app X) ≫ α.app (ΦC.obj X) ≫
        H'.map (φ.inv.app X) ≫ ζD.inv.app (F.obj X)) (M : D)
    [IsIso (adj.monoidalProjectionLeft N M)] [IsIso ((mateEquiv adj' adj' α).app (ΦD.obj M))] :
    ΦC.map (inv (adj.monoidalProjectionLeft N M)) ≫ ζC.hom.app (G.obj M) ≫
        T'.map ((mateEquiv adj adj' φ.inv).app M) =
      (mateEquiv adj adj' φ.inv).app (F.obj N ⊗ M) ≫ G'.map (ζD.hom.app M) ≫
        inv ((mateEquiv adj' adj' α).app (ΦD.obj M)) := by
  have h := map_monoidalProjectionLeft_comp_mateEquiv_app adj adj' φ ζC ζD α hα M
  rw [← cancel_epi (ΦC.map (adj.monoidalProjectionLeft N M)), ← ΦC.map_comp_assoc,
    IsIso.hom_inv_id, ΦC.map_id, id_comp, reassoc_of% h, ← G'.map_comp_assoc,
    Iso.inv_hom_id_app]
  simp

end CategoryTheory.Adjunction

namespace CategoryTheory.Functor

/-- Precomposing a comparison `e ⋙ Φ ≪≫ ζ` with `Φ` of the inverse of `e`. -/
theorem map_comp_inv_app_comp_isoWhiskerRight_trans_hom_app
    {𝒜 𝒜' : Type*} [Category 𝒜] [Category 𝒜'] {A B : 𝒜 ⥤ 𝒜} {Φ : 𝒜 ⥤ 𝒜'} {T' : 𝒜' ⥤ 𝒜'}
    (e : A ≅ B) (ζ : B ⋙ Φ ≅ Φ ⋙ T') {x y : 𝒜} (f : x ⟶ B.obj y) {z : 𝒜'}
    (g : T'.obj (Φ.obj y) ⟶ z) :
    Φ.map (f ≫ e.inv.app y) ≫ (Functor.isoWhiskerRight e Φ ≪≫ ζ).hom.app y ≫ g =
      Φ.map f ≫ ζ.hom.app y ≫ g := by
  simp [← Φ.map_comp_assoc]

end CategoryTheory.Functor

namespace CategoryTheory

/-- Rewriting the inverse of an isomorphism `m = F a ≫ c⁻¹` at the end of a composite. -/
theorem eq_comp_comp_hom_comp_map_inv_of_eq {C D : Type*} [Category* C] [Category* D]
    (F : D ⥤ C) {R Q : D} {U V W : C} {a : R ⟶ Q} [IsIso a] {c : W ≅ F.obj Q}
    {m : F.obj R ⟶ W} [IsIso m] {t : U ⟶ F.obj R} {f : U ⟶ V} {g : V ⟶ W}
    (h : t = f ≫ g ≫ inv m) (hm : m = F.map a ≫ c.inv) :
    t = f ≫ g ≫ c.hom ≫ F.map (inv a) := by
  subst hm
  simp [h]

end CategoryTheory
