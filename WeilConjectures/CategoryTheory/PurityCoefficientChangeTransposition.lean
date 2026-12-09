/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.Combinatorics.Quiver.Path

/-! # Transposition of the purity and smooth-trace coefficient equations
-/

@[expose] public section

set_option autoImplicit false

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  {F : C ⥤ D} {G J : D ⥤ C} {F' : C' ⥤ D'} {G' J' : D' ⥤ C'}
  {S : C ⥤ C'} {T : D ⥤ D'}

/-- The purity coefficient equation is equivalent to its smooth-trace equation.
The exceptional comparison is the mate of the inverse compact-support comparison;
the source arrow may be any specified arrow, including a nonflat scalar map. -/
theorem purityCoefficientChange_iff_trace
    (adj : F ⊣ G) (adj' : F' ⊣ G') (b : F ⋙ T ≅ S ⋙ F')
    (γ : J ≅ G) (γ' : J' ≅ G') (K : D)
    (a : S.obj (J.obj K) ⟶ J'.obj (T.obj K)) :
    S.map (γ.hom.app K) ≫
        (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ b.inv)).app K =
      a ≫ γ'.hom.app (T.obj K) ↔
    T.map (F.map (γ.hom.app K) ≫ adj.counit.app K) =
      b.hom.app (J.obj K) ≫ F'.map a ≫
        (F'.map (γ'.hom.app (T.obj K)) ≫ adj'.counit.app (T.obj K)) := by
  have h : (adj'.homEquiv _ _).symm
      (S.map (γ.hom.app K) ≫
        (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ b.inv)).app K) =
      b.inv.app (J.obj K) ≫ T.map (F.map (γ.hom.app K) ≫ adj.counit.app K) := by
    rw [Adjunction.homEquiv_counit, F'.map_comp, Category.assoc,
      mateEquiv_counit]
    rw [← Category.assoc]
    change ((S ⋙ F').map (γ.hom.app K) ≫ b.inv.app (G.obj K)) ≫ _ = _
    rw [b.inv.naturality, Category.assoc]
    change _ = b.inv.app (J.obj K) ≫ _
    rw [T.map_comp]
    rfl
  rw [← (adj'.homEquiv _ _).symm.injective.eq_iff, h]
  rw [Adjunction.homEquiv_counit, F'.map_comp, Category.assoc]
  rw [← cancel_epi (b.hom.app (J.obj K))]
  simp only [Iso.hom_inv_id_app_assoc]

/-- The purity coefficient equation implies the smooth-trace equation, for a target purity
isomorphism `γ'` given at a single object and an arbitrary source arrow `a`. -/
theorem purityCoefficientChange_trace
    (adj : F ⊣ G) (adj' : F' ⊣ G') (b : F ⋙ T ≅ S ⋙ F') (γ : J ≅ G) (K : D) {P : C'}
    (γ' : P ≅ G'.obj (T.obj K)) (a : S.obj (J.obj K) ⟶ P)
    (h : S.map (γ.hom.app K) ≫
        (mateEquiv adj adj' (TwoSquare.mk _ _ _ _ b.inv)).app K = a ≫ γ'.hom) :
    T.map (F.map (γ.hom.app K) ≫ adj.counit.app K) =
      b.hom.app (J.obj K) ≫ F'.map a ≫ F'.map γ'.hom ≫ adj'.counit.app (T.obj K) := by
  have hc := mateEquiv_counit adj adj' (TwoSquare.mk _ _ _ _ b.inv) K
  have hb := b.hom.naturality (γ.hom.app K)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hc hb
  rw [← F'.map_comp_assoc, ← h, F'.map_comp_assoc, hc, ← reassoc_of% hb,
    Iso.hom_inv_id_app_assoc, T.map_comp]

/-- `purityCoefficientChange_trace` with the exceptional comparison given as any natural
transformation `β` equal to the mate of `b⁻¹`. -/
theorem purityCoefficientChange_trace_of_eq
    (adj : F ⊣ G) (adj' : F' ⊣ G') (b : F ⋙ T ≅ S ⋙ F') (β : G ⋙ S ⟶ T ⋙ G')
    (hβ : mateEquiv adj adj' (TwoSquare.mk _ _ _ _ b.inv) = β) (γ : J ≅ G) (K : D) {P : C'}
    (γ' : P ≅ G'.obj (T.obj K)) (a : S.obj (J.obj K) ⟶ P)
    (h : S.map (γ.hom.app K) ≫ β.app K = a ≫ γ'.hom) :
    T.map (F.map (γ.hom.app K) ≫ adj.counit.app K) =
      b.hom.app (J.obj K) ≫ F'.map a ≫ F'.map γ'.hom ≫ adj'.counit.app (T.obj K) := by
  subst hβ
  exact purityCoefficientChange_trace adj adj' b γ K γ' a h

/-- A source comparison satisfying the purity square is the conjugate of the
exceptional comparison. Multiply the square on the right by the inverse target
purity isomorphism. -/
theorem purityCoefficientChange_source_eq
    (γ : J ≅ G) (γ' : J' ≅ G') (β : G ⋙ S ⟶ T ⋙ G') (K : D)
    (a : S.obj (J.obj K) ⟶ J'.obj (T.obj K))
    (h : S.map (γ.hom.app K) ≫ β.app K = a ≫ γ'.hom.app (T.obj K)) :
    a = S.map (γ.hom.app K) ≫ β.app K ≫ γ'.inv.app (T.obj K) := by
  rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- Naturality of a source comparison follows from its purity squares.
The preceding conjugation formula identifies the component
family with the composite of three natural transformations. Apply naturality of that composite. -/
theorem purityCoefficientChange_source_natural
    (γ : J ≅ G) (γ' : J' ≅ G') (β : G ⋙ S ⟶ T ⋙ G')
    (a : ∀ K : D, S.obj (J.obj K) ⟶ J'.obj (T.obj K))
    (h : ∀ K, S.map (γ.hom.app K) ≫ β.app K = a K ≫ γ'.hom.app (T.obj K))
    {K L : D} (v : K ⟶ L) :
    S.map (J.map v) ≫ a L = a K ≫ J'.map (T.map v) := by
  let α : J ⋙ S ⟶ T ⋙ J' :=
    Functor.whiskerRight γ.hom S ≫ β ≫ Functor.whiskerLeft T γ'.inv
  have ha : ∀ K, a K = α.app K := fun K ↦
    purityCoefficientChange_source_eq γ γ' β K (a K) (h K)
  simpa only [ha, Functor.comp_map] using α.naturality v

/-- The source comparison is invertible whenever the exceptional comparison is.
Use the preceding formula and closure of isomorphisms
under functors and composition. -/
theorem purityCoefficientChange_source_isIso
    (γ : J ≅ G) (γ' : J' ≅ G') (β : G ⋙ S ⟶ T ⋙ G') (K : D)
    (a : S.obj (J.obj K) ⟶ J'.obj (T.obj K)) [IsIso (β.app K)]
    (h : S.map (γ.hom.app K) ≫ β.app K = a ≫ γ'.hom.app (T.obj K)) :
    IsIso a := by
  rw [purityCoefficientChange_source_eq γ γ' β K a h]
  infer_instance

/-- **Purity compatibility is transitive along composite coefficient maps.** Let
`(S₁, T₁)` and `(S₂, T₂)` be changes of coefficients and `(S₃, T₃)` the change along the
composite map, with transitivity isomorphisms `σ : S₁ ⋙ S₂ ≅ S₃` and `τ : T₁ ⋙ T₂ ≅ T₃` under
which the comparisons `β₃` for `f^!` and `a₃` for the sources are the composites of the
comparisons of the two steps. If `γ` is carried to `γ'` and `γ'` to `γ''`, then `γ` is carried
to `γ''` by the composite comparison. By induction, the same holds for every finite composite. -/
theorem purityCoefficientChange_comp
    {C'' : Type*} {D'' : Type*} [Category* C''] [Category* D''] {G'' J'' : D'' ⥤ C''}
    {S₂ : C' ⥤ C''} {T₂ : D' ⥤ D''} {S₃ : C ⥤ C''} {T₃ : D ⥤ D''}
    (σ : S ⋙ S₂ ≅ S₃) (τ : T ⋙ T₂ ≅ T₃)
    (γ : J ≅ G) (γ' : J' ≅ G') (γ'' : J'' ≅ G'')
    (β : G ⋙ S ⟶ T ⋙ G') (β₂ : G' ⋙ S₂ ⟶ T₂ ⋙ G'') (β₃ : G ⋙ S₃ ⟶ T₃ ⋙ G'') (K : D)
    (a : S.obj (J.obj K) ⟶ J'.obj (T.obj K))
    (a₂ : S₂.obj (J'.obj (T.obj K)) ⟶ J''.obj (T₂.obj (T.obj K)))
    (a₃ : S₃.obj (J.obj K) ⟶ J''.obj (T₃.obj K))
    (hβ : σ.inv.app (G.obj K) ≫ S₂.map (β.app K) ≫ β₂.app (T.obj K) ≫
      G''.map (τ.hom.app K) = β₃.app K)
    (ha : σ.inv.app (J.obj K) ≫ S₂.map a ≫ a₂ ≫ J''.map (τ.hom.app K) = a₃)
    (h : S.map (γ.hom.app K) ≫ β.app K = a ≫ γ'.hom.app (T.obj K))
    (h₂ : S₂.map (γ'.hom.app (T.obj K)) ≫ β₂.app (T.obj K) =
      a₂ ≫ γ''.hom.app (T₂.obj (T.obj K))) :
    S₃.map (γ.hom.app K) ≫ β₃.app K = a₃ ≫ γ''.hom.app (T₃.obj K) := by
  have hσ := σ.inv.naturality (γ.hom.app K)
  simp only [Functor.comp_obj, Functor.comp_map] at hσ
  rw [← hβ, ← ha, reassoc_of% hσ, ← S₂.map_comp_assoc, h, S₂.map_comp_assoc, reassoc_of% h₂,
    Category.assoc, Category.assoc, Category.assoc, γ''.hom.naturality]

section Path

/-! ### Finite composites of coefficient maps

Coefficient stages are the vertices of a quiver `ι`, each carrying the categories `C i` (source of
the purity maps) and `D i`, the functors `J i, G i : D i ⥤ C i` and a purity isomorphism
`γ i : J i ≅ G i`. Each coefficient map `e : i ⟶ j` carries a change of coefficients
`(S e, T e)`, an exceptional comparison `β e` and a source comparison `a e`. The comparisons of a
finite composite of coefficient maps, that is of a path in `ι`, are the composites of the
comparisons of its steps. -/

variable {ι : Type*} [Quiver ι] {C D : ι → Type*} [∀ i, Category* (C i)] [∀ i, Category* (D i)]
  {J G : ∀ i, D i ⥤ C i}
  (S : ∀ {i j : ι}, (i ⟶ j) → C i ⥤ C j) (T : ∀ {i j : ι}, (i ⟶ j) → D i ⥤ D j)

/-- The change of coefficients on the `C`-side along a finite composite of coefficient maps. -/
def pathCoefficientChange {i : ι} : ∀ {j : ι}, Quiver.Path i j → C i ⥤ C j
  | _, .nil => 𝟭 _
  | _, .cons p e => pathCoefficientChange p ⋙ S e

/-- The composite of comparisons `H i ⋙ S_p ⟶ T_p ⋙ H j` along a finite composite of
coefficient maps, for `H = G` (exceptional comparison) or `H = J` (source comparison). -/
def pathCoefficientComparison (H : ∀ i, D i ⥤ C i)
    (b : ∀ {i j : ι} (e : i ⟶ j), H i ⋙ S e ⟶ T e ⋙ H j) {i : ι} :
    ∀ {j : ι} (p : Quiver.Path i j),
      H i ⋙ pathCoefficientChange S p ⟶ pathCoefficientChange T p ⋙ H j
  | _, .nil => (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv
  | _, .cons p e => (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (pathCoefficientComparison H b p) (S e) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (pathCoefficientChange T p) (b e) ≫ (Functor.associator _ _ _).inv

/-- **Purity compatibility for finite composites of coefficient maps.** If every coefficient
map `e : i ⟶ j` carries `γ i` to `γ j` (the exceptional comparison `β e` carries `S e (γ i)` to
`γ j`, the sources being identified by `a e`), then so does every finite composite `p` of
coefficient maps, with its composite comparisons. -/
theorem purityCoefficientChange_path (γ : ∀ i, J i ≅ G i)
    (β : ∀ {i j : ι} (e : i ⟶ j), G i ⋙ S e ⟶ T e ⋙ G j)
    (a : ∀ {i j : ι} (e : i ⟶ j), J i ⋙ S e ⟶ T e ⋙ J j)
    (h : ∀ {i j : ι} (e : i ⟶ j) (K : D i),
      (S e).map ((γ i).hom.app K) ≫ (β e).app K = (a e).app K ≫ (γ j).hom.app ((T e).obj K))
    {i j : ι} (p : Quiver.Path i j) (K : D i) :
    (pathCoefficientChange S p).map ((γ i).hom.app K) ≫
        (pathCoefficientComparison S T G β p).app K =
      (pathCoefficientComparison S T J a p).app K ≫
        (γ j).hom.app ((pathCoefficientChange T p).obj K) := by
  induction p with
  | nil =>
    simp [pathCoefficientChange, pathCoefficientComparison]
  | cons p e ih =>
    simp only [pathCoefficientChange, pathCoefficientComparison, NatTrans.comp_app,
      Functor.comp_obj, Functor.comp_map, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id]
    rw [← (S e).map_comp_assoc, ih, (S e).map_comp_assoc, h, Category.assoc]

end Path

end CategoryTheory
