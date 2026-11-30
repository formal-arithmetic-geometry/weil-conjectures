/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.KunnethMap
public import WeilConjectures.CategoryTheory.Monoidal.ProjectionBaseChangeComp
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.Integral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalCompIntegral
public import WeilConjectures.PoincareDuality.ProjectionFormulaBaseChange
public import WeilConjectures.PoincareDuality.ProjectionFormulaOpenImmersionIntegral
public import WeilConjectures.TraceFormula.Specialization.NormalizePrecoherent

/-!
# The integral projection formula is compatible with base change

For a cartesian square `g' ≫ f = f' ≫ g` of separated `k`-schemes of finite type, the exceptional
projection morphisms `PF^!_f` and `PF^!_{f'}` on bounded constructible `𝒪_E`-complexes are
intertwined by compact-support base change and the pullback comparison
(`PadicIntegersRingObj.pfBaseChange_boundedConstructibleExceptionalProjection`), as for
`ℚ̄_ℓ`-coefficients
(`ProEtale.CondensedRing.pfBaseChange_boundedConstructibleExceptionalProjection`).

For a compactification `c = (X ⟶[i] Z ⟶[p] Y)` of `f` the compatibility is assembled
(`PadicIntegersRingObj.pfBaseChange_boundedConstructibleExceptionalProjectionOfCompactification`)
from the proper piece (`PadicIntegersRingObj.pfBaseChange_boundedConstructibleProperProjection`)
and the open-immersion piece
(`PadicIntegersRingObj.pfBaseChange_boundedConstructibleOpenImmersionProjection`), and then
transported to the chosen compactifications along the comparison of the lower shrieks of two
compactifications.

## Implementation notes

The `MonObj 𝒪̲_E` instances reached through different declarations carry different proofs of
`Precoherent Profinite`; comparing them makes the kernel unfold the derived composition
isomorphisms. Where terms of different origin meet, they are first identified with
`normalize_precoherent`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

open scoped CategoryTheory.Obj

namespace CategoryTheory.ProjectionBaseChange

/-- `PFBaseChange` is transported along a natural isomorphism `e : G₁ ≅ G₂` intertwining the
projection morphisms `pfG₁` and `pfG₂`: the base change `BC` for `G₁` followed by `e` is then
compatible with `pfG₂`. -/
lemma pfBaseChange_comp_whiskerLeft {𝒱 𝒲 𝒴 𝒵 : Type*} [Category 𝒱] [Category 𝒲] [Category 𝒴]
    [Category 𝒵] [MonoidalCategory 𝒱] [MonoidalCategory 𝒲] [MonoidalCategory 𝒴]
    [MonoidalCategory 𝒵] {G₁ G₂ : 𝒱 ⥤ 𝒲} {Gs : 𝒲 ⥤ 𝒱} {g : 𝒵 ⥤ 𝒴} {gs : 𝒴 ⥤ 𝒵}
    (q : 𝒴 ⥤ 𝒲) [q.Monoidal] (qZ : 𝒵 ⥤ 𝒱) [qZ.Monoidal]
    (BC : g ⋙ q ⟶ qZ ⋙ G₁) (θ : q ⋙ Gs ≅ gs ⋙ qZ)
    (pfg : curriedTensorInsertFunctor₁ g ⟶
      curriedTensorPost g ⋙ (Functor.whiskeringLeft 𝒴 𝒵 𝒴).obj gs)
    (pfG₁ : curriedTensorInsertFunctor₁ G₁ ⟶
      curriedTensorPost G₁ ⋙ (Functor.whiskeringLeft 𝒲 𝒱 𝒲).obj Gs)
    (pfG₂ : curriedTensorInsertFunctor₁ G₂ ⟶
      curriedTensorPost G₂ ⋙ (Functor.whiskeringLeft 𝒲 𝒱 𝒲).obj Gs)
    (e : G₁ ≅ G₂)
    (he : ∀ A B, e.hom.app A ▷ B ≫ (pfG₂.app A).app B =
      (pfG₁.app A).app B ≫ e.hom.app (A ⊗ Gs.obj B))
    (h : PFBaseChange q qZ BC θ pfg pfG₁) :
    PFBaseChange q qZ (BC ≫ Functor.whiskerLeft qZ e.hom) θ pfg pfG₂ := by
  intro A B
  have h₁ := e.hom.naturality (δ qZ A (gs.obj B) ≫ qZ.obj A ◁ θ.inv.app B)
  dsimp at h₁ ⊢
  rw [← G₂.map_comp, Category.assoc, ← h₁, Functor.map_comp, Category.assoc,
    reassoc_of% (h A B), comp_whiskerRight,
    Category.assoc, he]

end CategoryTheory.ProjectionBaseChange

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

variable {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The tensor comparison of `Lr^*` is compatible with the identification `Lr^* = Lr'^*` of equal
morphisms `r = r'` (`𝒪_E`-coefficient). -/
lemma eqToIso_hom_app_δ_boundedConstructibleUpperStar {r r' : X' ⟶ Y} (hr : r = r')
    (p : boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ r =
      boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ r')
    (A B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (eqToIso p).hom.app (A ⊗ B) ≫
        δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ r') A B =
      δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ r) A B ≫
        ((eqToIso p).hom.app A ⊗ₘ (eqToIso p).hom.app B) := by
  subst hr
  rw [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, NatTrans.id_app, NatTrans.id_app,
    Category.id_comp, id_tensorHom_id, Category.comp_id]

/-- A natural isomorphism `θ' = e₁⁻¹ ≪≫ (L u = L v) ≪≫ e₂ : Lg^* ⋙ Lf'^* ≅ Lf^* ⋙ Lg'^*`, for
isomorphisms `e₁`, `e₂` compatible with the tensor comparisons and `u = v`, is compatible with the
tensor comparisons (`𝒪_E`-coefficient). -/
lemma hom_app_δ_of_eq_trans_eqToIso_trans {u v : X' ⟶ Y} (huv : u = v)
    (e₁ : boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ u ≅
      boundedConstructibleUpperStar _ ℓ g ⋙ boundedConstructibleUpperStar _ ℓ f')
    (e₂ : boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ v ≅
      boundedConstructibleUpperStar _ ℓ f ⋙ boundedConstructibleUpperStar _ ℓ g')
    (h₁ : ∀ A B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      δ (boundedConstructibleUpperStar _ ℓ u) A B ≫ (e₁.hom.app A ⊗ₘ e₁.hom.app B) =
      e₁.hom.app (A ⊗ B) ≫
        (boundedConstructibleUpperStar _ ℓ f').map (δ (boundedConstructibleUpperStar _ ℓ g) A B) ≫
        δ (boundedConstructibleUpperStar _ ℓ f') _ _)
    (h₂ : ∀ A B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧,
      δ (boundedConstructibleUpperStar _ ℓ v) A B ≫ (e₂.hom.app A ⊗ₘ e₂.hom.app B) =
      e₂.hom.app (A ⊗ B) ≫
        (boundedConstructibleUpperStar _ ℓ g').map (δ (boundedConstructibleUpperStar _ ℓ f) A B) ≫
        δ (boundedConstructibleUpperStar _ ℓ g') _ _)
    (p : boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ u =
      boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ v)
    (θ' : boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g ⋙
        boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f' ≅
      boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ⋙
        boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
    (hθ : θ' = e₁.symm ≪≫ eqToIso p ≪≫ e₂)
    (A B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    θ'.hom.app (A ⊗ B) ≫
        (boundedConstructibleUpperStar _ ℓ g').map (δ (boundedConstructibleUpperStar _ ℓ f) A B) ≫
        δ (boundedConstructibleUpperStar _ ℓ g') _ _ =
      (boundedConstructibleUpperStar _ ℓ f').map (δ (boundedConstructibleUpperStar _ ℓ g) A B) ≫
        δ (boundedConstructibleUpperStar _ ℓ f') _ _ ≫
        (θ'.hom.app A ⊗ₘ θ'.hom.app B) := by
  subst hθ huv
  exact Functor.OplaxMonoidal.trans_hom_app_δ e₁ (eqToIso p) e₂ h₁
    (eqToIso_hom_app_δ_boundedConstructibleUpperStar ℓ E rfl p) h₂ A B

/-- **The pullback comparison of a commutative square is monoidal** (`𝒪_E`-coefficient): the
identification `θ : Lf'^* Lg^* ≅ Lg'^* Lf^*` of a commutative square `g' ≫ f = f' ≫ g`
(`boundedConstructiblePullbackSquareComparison`) commutes with the tensor comparisons of the
pullbacks. -/
lemma boundedConstructiblePullbackSquareComparison_hom_app_δ (sq : CommSq g' f' f g)
    (A B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
          sq).hom.app (A ⊗ B) ≫
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g').map
          (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) A B) ≫
        δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g') _ _ =
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f').map
          (δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g) A B) ≫
        δ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f') _ _ ≫
        ((boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
            sq).hom.app A ⊗ₘ
          (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
            sq).hom.app B) := by
  have p : boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ (f' ≫ g) =
      boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ (g' ≫ f) := by
    rw [sq.w]
  exact hom_app_δ_of_eq_trans_eqToIso_trans ℓ E sq.w.symm
    (boundedConstructibleUpperStarComp _ ℓ f' g) (boundedConstructibleUpperStarComp _ ℓ g' f)
    (fun A B ↦ boundedConstructibleUpperStarComp_hom_app_tensor_δ ℓ E f' g A B)
    (fun A B ↦ boundedConstructibleUpperStarComp_hom_app_tensor_δ ℓ E g' f A B) p
    (boundedConstructiblePullbackSquareComparison _ ℓ sq) rfl A B
/-! ### The proper piece -/

/-- The projection morphism `Rp_* K ⊗ᴸ B ⟶ Rp_* (K ⊗ᴸ Lp^* B)` of the adjunction `Lp^* ⊣ Rp_*`
on bounded constructible `𝒪_E`-complexes, for a proper `p`, as a natural transformation of
bifunctors. -/
@[simps]
noncomputable def boundedConstructibleProperProjection (p : X ⟶ Y) [IsProper p.left] :
    curriedTensorInsertFunctor₁ (boundedConstructibleLowerStarOfIsProper ℓ E p) ⟶
      curriedTensorPost (boundedConstructibleLowerStarOfIsProper ℓ E p) ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ p) where
  app K :=
    { app B := (boundedConstructibleUpperStarLowerStarAdjunction ℓ E
        p).projectionMorphism K B
      naturality _ _ h := Adjunction.projectionMorphism_natural_right _ K h }
  naturality _ _ φ := NatTrans.ext <| funext fun B ↦
    Adjunction.projectionMorphism_natural_left _ φ B

/-- **The proper projection formula is compatible with base change**: for a cartesian square with
`f` and `f'` proper, the projection morphisms of `Lf^* ⊣ Rf_*` and `Lf'^* ⊣ Rf'_*` are compatible
with proper base change and the pullback comparison. -/
theorem pfBaseChange_boundedConstructibleProperProjection (sq : IsPullback g' f' f g)
    [IsProper f.left] [IsProper f'.left] :
    ProjectionBaseChange.PFBaseChange
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
      (boundedConstructibleBaseChange ℓ E sq.toCommSq)
      (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
        sq.toCommSq)
      (boundedConstructibleProperProjection ℓ E f)
      (boundedConstructibleProperProjection ℓ E f') := by
  refine ProjectionBaseChange.pfBaseChange_of_counit
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ E f')
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ E f) _ _ _ _ _ _
    (fun A B ↦ Adjunction.map_homEquiv_comp_counit _ _)
    (fun A B ↦ Adjunction.map_homEquiv_comp_counit _ _) (fun K ↦ ?_)
    (fun A B ↦ boundedConstructiblePullbackSquareComparison_hom_app_δ ℓ E sq.toCommSq A B)
  rw [boundedConstructibleBaseChange_eq_exchangeRight, Adjunction.exchangeRight_app]
  simp

/-! ### The open piece -/

omit [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E] in
/-- The pullback comparison of the transposed square is the inverse of the pullback comparison
(`𝒪_E`-coefficient). -/
lemma boundedConstructiblePullbackSquareComparison_flip (sq : CommSq g' f' f g) :
    boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ sq.flip =
      (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
        sq).symm := by
  ext K
  rw [boundedConstructiblePullbackSquareComparison_hom_app, Iso.symm_hom,
    boundedConstructiblePullbackSquareComparison_inv_app]

/-- The inverse `j_! K ⊗ᴸ B ⟶ j_! (K ⊗ᴸ Lj^* B)` of the projection comparison of `j_! ⊣ Lj^*` on
bounded constructible `𝒪_E`-complexes, for an open immersion `j`, as a natural transformation of
bifunctors. -/
@[simps]
noncomputable def boundedConstructibleOpenImmersionProjection (j : X ⟶ Y)
    [IsOpenImmersion j.left] :
    curriedTensorInsertFunctor₁
        (boundedConstructibleOpenImmersionLowerShriek (Profinite.padicIntegersRingObj ℓ E) ℓ j) ⟶
      curriedTensorPost
          (boundedConstructibleOpenImmersionLowerShriek (Profinite.padicIntegersRingObj ℓ E) ℓ j) ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ j) where
  app K :=
    { app B := inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
        j).projectionComparison K B)
      naturality _ _ h := by
        rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
        exact (Adjunction.projectionComparison_natural_right _ K h).symm }
  naturality _ _ φ := NatTrans.ext <| funext fun B ↦ by
    exact Adjunction.inv_projectionComparison_natural_left _ φ B

/-- **The projection formula of an open immersion is compatible with base change**: for a
cartesian square with `j` and `j'` open immersions, the inverse projection comparisons of
`j_! ⊣ Lj^*` and `j'_! ⊣ Lj'^*` are compatible with the base change of extension by zero and the
pullback comparison. -/
theorem pfBaseChange_boundedConstructibleOpenImmersionProjection (sq : IsPullback g' f' f g)
    [IsOpenImmersion f.left] [IsOpenImmersion f'.left] :
    ProjectionBaseChange.PFBaseChange
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
      (boundedConstructibleOpenImmersionLowerShriekBaseChangeIso _ ℓ sq).hom
      (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
        sq.toCommSq)
      (boundedConstructibleOpenImmersionProjection ℓ E f)
      (boundedConstructibleOpenImmersionProjection ℓ E f') := by
  have (A : Dᵇc(X'.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
      (B : Dᵇc(Y'.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
      IsIso (((boundedConstructibleOpenImmersionProjection ℓ E f').app A).app B) := by
    rw [boundedConstructibleOpenImmersionProjection_app_app]
    infer_instance
  refine ProjectionBaseChange.pfBaseChange_of_projectionComparison
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ f)
    (boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ f')
    (Iso.refl _) (Iso.refl _) _ _ _ _ _ _ (fun A B ↦ ?_) (fun A B ↦ ?_) (fun K ↦ ?_)
    (fun A B ↦ boundedConstructiblePullbackSquareComparison_hom_app_δ ℓ E sq.toCommSq A B)
  · simp
  · simp
  · rw [← boundedConstructiblePullbackSquareComparison_flip ℓ E sq.toCommSq,
      ← boundedConstructibleOpenImmersionLowerShriekBaseChange_eq_exchangeLeft _ ℓ sq.toCommSq]
    simp [boundedConstructibleOpenImmersionLowerShriekBaseChangeIso]

/-! ### The exceptional projection morphism of a compactification -/

/-- The exceptional projection morphism `PF^c` of a compactification `c` of `f` on bounded
constructible `𝒪_E`-complexes, as a natural transformation of bifunctors. -/
@[simps]
noncomputable def boundedConstructibleExceptionalProjectionOfCompactification
    (c : Compactification f.left) :
    curriedTensorInsertFunctor₁ (boundedConstructibleLowerShriekOfCompactification ℓ E c) ⟶
      curriedTensorPost (boundedConstructibleLowerShriekOfCompactification ℓ E c) ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f) where
  app K :=
    { app B := ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
        (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj)
      naturality _ _ h :=
        boundedConstructibleExceptionalProjectionMorphismOfCompactification_natural_right ℓ E f
          c K h }
  naturality _ _ φ := NatTrans.ext <| funext fun B ↦
    boundedConstructibleExceptionalProjectionMorphismOfCompactification_natural_left ℓ E f c φ B

section Generic

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Paste

variable {Z Z' : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]


/-- **Vertical pasting of pullback comparisons**: for commutative squares `g' ≫ i = i' ≫ gZ` and
`gZ ≫ p = p' ≫ g` with `i ≫ p = f` and `i' ≫ p' = f'`, the inverse of the pullback comparison
`Lf'^* Lg^* ≅ Lg'^* Lf^*` of the outer square is the composite of those of the two squares,
through `Lf^* ≅ Li^* Lp^*` and `Lf'^* ≅ Li'^* Lp'^*`. -/
lemma boundedConstructiblePullbackSquareComparison_inv_app_paste_vert {i : X ⟶ Z} {p : Z ⟶ Y}
    {i' : X' ⟶ Z'} {p' : Z' ⟶ Y'} {gZ : Z' ⟶ Z} (sq : CommSq g' f' f g)
    (s₁ : CommSq g' i' i gZ) (s₂ : CommSq gZ p' p g) (hf : i ≫ p = f) (hf' : i' ≫ p' = f')
    (B : Dᵇc(Y.left)⟦Λ⟧) :
    (boundedConstructiblePullbackSquareComparison Λ ℓ sq).inv.app
        B =
      (boundedConstructibleUpperStar Λ ℓ g').map
          ((eqToIso (congrArg (boundedConstructibleUpperStar Λ ℓ) hf.symm) ≪≫
            boundedConstructibleUpperStarComp Λ ℓ i p).hom.app B) ≫
        (boundedConstructiblePullbackSquareComparison Λ ℓ
          s₁).inv.app ((boundedConstructibleUpperStar Λ ℓ p).obj B) ≫
        (boundedConstructibleUpperStar Λ ℓ i').map
          ((boundedConstructiblePullbackSquareComparison Λ ℓ
            s₂).inv.app B) ≫
        (eqToIso (congrArg (boundedConstructibleUpperStar Λ ℓ) hf'.symm) ≪≫
            boundedConstructibleUpperStarComp Λ ℓ i' p').inv.app
          ((boundedConstructibleUpperStar Λ ℓ g).obj B) := by
  subst hf hf'
  have A₁ := boundedConstructibleUpperStarComp_assoc_app Λ ℓ g' i p B
  have A₂ := boundedConstructibleUpperStarComp_assoc_app Λ ℓ i' gZ p B
  have A₃ := boundedConstructibleUpperStarComp_assoc_app Λ ℓ i' p' g B
  have hL {a a' : X' ⟶ Z} (e : a = a') :
      (boundedConstructibleUpperStarComp Λ ℓ a p).hom.app B ≫
        eqToHom (congrArg (fun a ↦ (boundedConstructibleUpperStar Λ
          ℓ a).obj ((boundedConstructibleUpperStar Λ ℓ p).obj B))
          e) =
      eqToHom (by rw [e]) ≫
        (boundedConstructibleUpperStarComp Λ ℓ a' p).hom.app B := by
    subst e
    simp
  have hR {r r' : Z' ⟶ Y} (e : r = r') :
      (boundedConstructibleUpperStarComp Λ ℓ i' r).hom.app B ≫
        (boundedConstructibleUpperStar Λ ℓ i').map
          (eqToHom (congrArg (fun r ↦ (boundedConstructibleUpperStar
            Λ ℓ r).obj B) e)) =
      eqToHom (by rw [e]) ≫
        (boundedConstructibleUpperStarComp Λ ℓ i' r').hom.app B := by
    subst e
    simp
  have e₁ : (boundedConstructibleUpperStar Λ ℓ g').map
      ((boundedConstructibleUpperStarComp Λ ℓ i p).hom.app B) =
      (boundedConstructibleUpperStarComp Λ ℓ g' (i ≫ p)).inv.app B ≫
        eqToHom (by rw [Category.assoc]) ≫
        (boundedConstructibleUpperStarComp Λ ℓ (g' ≫ i) p).hom.app B ≫
        (boundedConstructibleUpperStarComp Λ ℓ g' i).hom.app
          ((boundedConstructibleUpperStar Λ ℓ p).obj B) := by
    rw [A₁]
    simp
  have e₃ : (boundedConstructibleUpperStarComp Λ ℓ i'
        (p' ≫ g)).hom.app B ≫
      (boundedConstructibleUpperStar Λ ℓ i').map
        ((boundedConstructibleUpperStarComp Λ ℓ p' g).hom.app B) ≫
      (boundedConstructibleUpperStarComp Λ ℓ i' p').inv.app
        ((boundedConstructibleUpperStar Λ ℓ g).obj B) =
      eqToHom (by rw [Category.assoc]) ≫
        (boundedConstructibleUpperStarComp Λ ℓ (i' ≫ p') g).hom.app
          B := by
    rw [← cancel_mono
      ((boundedConstructibleUpperStarComp Λ ℓ i' p').hom.app
        ((boundedConstructibleUpperStar Λ ℓ g).obj B))]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [A₃]
    simp
  rw [boundedConstructiblePullbackSquareComparison_inv_app,
    boundedConstructiblePullbackSquareComparison_inv_app,
    boundedConstructiblePullbackSquareComparison_inv_app]
  simp only [eqToIso_refl, Iso.refl_trans]
  simp only [Functor.map_comp, Category.assoc]
  refine comp_eq_of_paste_aux e₁ (Iso.hom_inv_id_app _ _) (hL s₁.w) A₂
    ((boundedConstructibleUpperStar Λ ℓ i').mapIso
      ((boundedConstructibleUpperStarComp Λ ℓ gZ p).app B)).hom_inv_id
    (hR s₂.w) e₃ ?_
  simp only [eqToHom_trans_assoc]

end Paste

/-- The pullback comparison of a cartesian square is the pasting of those of the base-changed
open-immersion and proper squares of a compactification. -/
lemma boundedConstructiblePullbackSquareComparison_inv_app_compactification
    (c : Compactification f.left) (sq : IsPullback g' f' f g)
    (B : Dᵇc(Y.left)⟦Λ⟧) :
    (boundedConstructiblePullbackSquareComparison Λ ℓ
        sq.toCommSq).inv.app B =
      (boundedConstructibleUpperStar Λ ℓ g').map
          ((eqToIso (congrArg (boundedConstructibleUpperStar Λ ℓ) c.overI_overG.symm) ≪≫
            boundedConstructibleUpperStarComp Λ ℓ c.overI c.overG).hom.app B) ≫
        (boundedConstructiblePullbackSquareComparison Λ ℓ
          (c.overBaseChange_isPullback_i sq).toCommSq).inv.app
            ((boundedConstructibleUpperStar Λ ℓ c.overG).obj B) ≫
        (boundedConstructibleUpperStar Λ ℓ
          (c.ofIsPullback sq.overLeft).overI).map
          ((boundedConstructiblePullbackSquareComparison Λ ℓ
            (c.overBaseChange_isPullback_g sq).toCommSq).inv.app B) ≫
        (eqToIso (congrArg (boundedConstructibleUpperStar Λ ℓ)
            (c.ofIsPullback sq.overLeft).overI_overG.symm) ≪≫
          boundedConstructibleUpperStarComp Λ ℓ (c.ofIsPullback sq.overLeft).overI
            (c.ofIsPullback sq.overLeft).overG).inv.app
          ((boundedConstructibleUpperStar Λ ℓ g).obj B) :=
  boundedConstructiblePullbackSquareComparison_inv_app_paste_vert ℓ Λ sq.toCommSq
    (c.overBaseChange_isPullback_i sq).toCommSq (c.overBaseChange_isPullback_g sq).toCommSq
    c.overI_overG (c.ofIsPullback sq.overLeft).overI_overG B

end Generic


/-- The pasting `Rf_!^c ⋙ Lg^* ⟶ Lg'^* ⋙ Rf'_!^{c'}` is proper base change for `p` followed by the
base change of extension by zero for `i`, in the form of the hypothesis `hBC` of
`CategoryTheory.ProjectionBaseChange.pfBaseChange_comp`. -/
lemma boundedConstructibleLowerShriekOfCompactificationBaseChangePasting_app
    (c : Compactification f.left) (sq : IsPullback g' f' f g)
    (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (boundedConstructibleLowerShriekOfCompactificationBaseChangePasting ℓ E c sq).app M ≫
        (Iso.refl (boundedConstructibleOpenImmersionLowerShriek _ ℓ
            (c.ofIsPullback sq.overLeft).overI ⋙
          boundedConstructibleLowerStarOfIsProper ℓ E (c.ofIsPullback sq.overLeft).overG)).hom.app
          ((boundedConstructibleUpperStar _ ℓ g').obj M) =
      (boundedConstructibleUpperStar _ ℓ g).map
          ((Iso.refl (boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI ⋙
            boundedConstructibleLowerStarOfIsProper ℓ E c.overG)).hom.app M) ≫
        (boundedConstructibleBaseChange ℓ E (c.overBaseChange_isPullback_g sq).toCommSq).app
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj M) ≫
        (boundedConstructibleLowerStarOfIsProper ℓ E (c.ofIsPullback sq.overLeft).overG).map
          ((boundedConstructibleOpenImmersionLowerShriekBaseChangeIso _ ℓ
            (c.overBaseChange_isPullback_i sq)).hom.app M) := by
  rw [boundedConstructibleLowerShriekOfCompactificationBaseChangePasting_eq]
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
    Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.comp_id]

/-- The exceptional projection morphism of a compactification `c = (X ⟶[i] Z ⟶[p] Y)`, followed by
`Rp_* i_!` of `K ◁ α_B` for an identification `α : Lf^* ≅ Lp^* ⋙ Li^*` lifting that of the ambient
derived categories, is the projection morphism of `Lp^* ⊣ Rp_*` followed by `Rp_*` of the inverse
projection comparison of `i_! ⊣ Li^*`. The cancellation of `α` is done in the ambient derived
categories. -/
lemma homMk_exceptionalProjectionMorphismOfCompactification_comp_map_whiskerLeft
    (c : Compactification f.left) (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    (α : boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ≅
      boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ c.overG ⋙
        boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ c.overI)
    (hα : (boundedConstructible _).ι.map (α.inv.app B) =
      (leftDerivedUpperStarOverCompactificationIso _ c).inv.app B.obj) :
    ObjectProperty.homMk
        (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
        (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
          (K ⊗ (boundedConstructibleUpperStar _ ℓ f).obj B))
        (exceptionalProjectionMorphismOfCompactification _ c K.obj B.obj) ≫
      (boundedConstructibleLowerStar ℓ E c.overG).map
        ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).map (K ◁ α.hom.app B)) =
      (boundedConstructibleUpperStarLowerStarAdjunction ℓ E c.overG).projectionMorphism
          ((boundedConstructibleOpenImmersionLowerShriek _ ℓ c.overI).obj K) B ≫
        (boundedConstructibleLowerStar ℓ E c.overG).map
          (inv ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ ℓ
              c.overI).projectionComparison K
              ((boundedConstructibleUpperStar _ ℓ c.overG).obj B))) := by
  have hφ : (boundedConstructible _).ι.map (α.hom.app B) =
      (leftDerivedUpperStarOverCompactificationIso _ c).hom.app B.obj :=
    (Iso.inv_eq_inv ((boundedConstructible _).ι.mapIso (α.app B))
      ((leftDerivedUpperStarOverCompactificationIso _ c).app B.obj)).1 hα
  refine (ObjectProperty.fullyFaithfulι (boundedConstructible _)).map_injective ?_
  conv_lhs =>
    rw [Functor.map_comp, ι_map_boundedConstructibleLowerStar_map,
      ι_map_boundedConstructibleOpenImmersionLowerShriek_map]
    simp only [boundedConstructible_ι_map_whiskerLeft, hφ]
    rw [ObjectProperty.ι_map, ObjectProperty.homMk_hom,
      exceptionalProjectionMorphismOfCompactification_eq_adjunction]
  conv_rhs =>
    rw [Functor.map_comp, boundedConstructibleProjectionMorphism_hom,
      ι_map_boundedConstructibleLowerStar_map, Functor.map_inv]
    simp only [boundedConstructibleOpenImmersionProjectionComparison_hom]
  simp only [Category.assoc, ← Functor.map_comp, ← Iso.app_inv, ← Iso.app_hom,
    MonoidalCategory.whiskerLeft_inv_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- **The exceptional projection morphism of a compactification is compatible with base change**
(`𝒪_E`-coefficient): for a compactification `c` of `f` and a cartesian square, the exceptional
projection morphisms of `c` and of its base change are intertwined by the pasting of proper base
change and the base change of extension by zero, and the pullback comparison. -/
theorem pfBaseChange_boundedConstructibleExceptionalProjectionOfCompactification
    (c : Compactification f.left) (sq : IsPullback g' f' f g) :
    ProjectionBaseChange.PFBaseChange
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
      (boundedConstructibleLowerShriekOfCompactificationBaseChangePasting ℓ E c sq)
      (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
        sq.toCommSq)
      (boundedConstructibleExceptionalProjectionOfCompactification ℓ E c)
      (boundedConstructibleExceptionalProjectionOfCompactification ℓ E
        (c.ofIsPullback sq.overLeft)) := by
  refine ProjectionBaseChange.pfBaseChange_comp
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ
      (c.overBaseChangeFst sq))
    (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
    (boundedConstructibleBaseChange ℓ E (c.overBaseChange_isPullback_g sq).toCommSq)
    (boundedConstructibleOpenImmersionLowerShriekBaseChangeIso _ ℓ
      (c.overBaseChange_isPullback_i sq)).hom
    (boundedConstructibleLowerShriekOfCompactificationBaseChangePasting ℓ E c sq)
    (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
      (c.overBaseChange_isPullback_g sq).toCommSq)
    (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
      (c.overBaseChange_isPullback_i sq).toCommSq)
    (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
      sq.toCommSq)
    (boundedConstructibleProperProjection ℓ E c.overG)
    (boundedConstructibleOpenImmersionProjection ℓ E c.overI)
    (boundedConstructibleExceptionalProjectionOfCompactification ℓ E c)
    (boundedConstructibleProperProjection ℓ E (c.ofIsPullback sq.overLeft).overG)
    (boundedConstructibleOpenImmersionProjection ℓ E (c.ofIsPullback sq.overLeft).overI)
    (boundedConstructibleExceptionalProjectionOfCompactification ℓ E
      (c.ofIsPullback sq.overLeft))
    (Iso.refl _) (Iso.refl _)
    (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ) c.overI_overG.symm) ≪≫
      boundedConstructibleUpperStarComp _ ℓ c.overI c.overG)
    (eqToIso (congrArg (boundedConstructibleUpperStar _ ℓ)
      (c.ofIsPullback sq.overLeft).overI_overG.symm) ≪≫
      boundedConstructibleUpperStarComp _ ℓ (c.ofIsPullback sq.overLeft).overI
        (c.ofIsPullback sq.overLeft).overG)
    (fun K B ↦ ?_) (fun K B ↦ ?_)
    (fun M ↦ boundedConstructibleLowerShriekOfCompactificationBaseChangePasting_app ℓ E c sq M)
    (fun B ↦ boundedConstructiblePullbackSquareComparison_inv_app_compactification ℓ _ c sq B)
    (pfBaseChange_boundedConstructibleProperProjection ℓ E (c.overBaseChange_isPullback_g sq))
    (pfBaseChange_boundedConstructibleOpenImmersionProjection ℓ E
      (c.overBaseChange_isPullback_i sq))
  all_goals
    simp only [boundedConstructibleExceptionalProjectionOfCompactification_app_app, Iso.refl_hom,
      NatTrans.id_app, id_whiskerRight, Category.id_comp,
      boundedConstructibleProperProjection_app_app,
      boundedConstructibleOpenImmersionProjection_app_app]
  · erw [Category.id_comp]
    have key := homMk_exceptionalProjectionMorphismOfCompactification_comp_map_whiskerLeft ℓ E c K B
    have hα := ι_map_eqToIso_trans_upperStarComp_inv_app_compactification ℓ E c B
    revert K B
    normalize_precoherent
    intro K B key hα
    exact key _ hα
  · erw [Category.id_comp]
    have key := homMk_exceptionalProjectionMorphismOfCompactification_comp_map_whiskerLeft ℓ E
      (c.ofIsPullback sq.overLeft) K B
    have hα := ι_map_eqToIso_trans_upperStarComp_inv_app_compactification ℓ E
      (c.ofIsPullback sq.overLeft) B
    revert K B
    normalize_precoherent
    intro K B key hα
    exact key _ hα

/-- **The projection formula is compatible with compact-support base change**
(`𝒪_E`-coefficient): for a cartesian square, the exceptional projection morphisms of `f` and `f'`
are intertwined by compact-support base change `Ex_!` and the pullback comparison
`Lg'^* Lf^* ≅ Lf'^* Lg^*`. This is the `𝒪_E`-analogue of
`ProEtale.CondensedRing.pfBaseChange_boundedConstructibleExceptionalProjection`. -/
theorem pfBaseChange_boundedConstructibleExceptionalProjection (sq : IsPullback g' f' f g) :
    ProjectionBaseChange.PFBaseChange
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g)
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ g')
      (boundedConstructibleLowerShriekBaseChange_padicIntegers ℓ E sq)
      (boundedConstructiblePullbackSquareComparison (Profinite.padicIntegersRingObj ℓ E) ℓ
        sq.toCommSq)
      (boundedConstructibleExceptionalProjection ℓ E f)
      (boundedConstructibleExceptionalProjection ℓ E f') := by
  rw [boundedConstructibleLowerShriekBaseChange_padicIntegers_eq]
  exact ProjectionBaseChange.pfBaseChange_comp_whiskerLeft _ _ _ _ _
    (boundedConstructibleExceptionalProjectionOfCompactification ℓ E
      ((compactificationOverField f).ofIsPullback sq.overLeft)) _
    (boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers ℓ E _ _)
    (fun K B ↦
      boundedConstructibleLowerShriekOfCompactificationIso_padicIntegers_hom_app_whiskerRight_comp
        ℓ E _ _ K B)
    (pfBaseChange_boundedConstructibleExceptionalProjectionOfCompactification ℓ E
      (compactificationOverField f) sq)

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
