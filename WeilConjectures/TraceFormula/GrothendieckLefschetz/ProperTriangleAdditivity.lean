/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.TraceFilteredAdditivity
public import WeilConjectures.CategoryTheory.DerivedCategory.TriangleStrictification
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.DualizableTransfer
public import WeilConjectures.SixFunctors.Etale.Derived.FrobeniusCorrespondenceOperatorKInjective

/-!
# Additivity of the traces of correspondences along triangles over a proper base

Let `a : X ⟶ s` be proper, `h : X ⟶ X` a proper endomorphism over `s` and `Λ` a finite ring.
For a distinguished triangle `M₁ ⟶ M₂ ⟶ M₃ ⟶ M₁[1]` of `D(X_ét, Λ)` with correspondences
`ψₖ : Lh^* Mₖ ⟶ Mₖ` compatible with the first two morphisms, such that
`Hom(M₁[1], Rh_* M₃) = 0`, the traces of the operators on compactly supported cohomology add up:
```
tr(T(ψ₂) ∣ RΓ_c(X, M₂)) = tr(T(ψ₁) ∣ RΓ_c(X, M₁)) + tr(T(ψ₃) ∣ RΓ_c(X, M₃)).
```
Additivity along an arbitrary endomorphism of a distinguished triangle fails over finite rings
(`DerivedCategory.exists_triangle_endomorphism_trace_ne_add`); the vanishing hypothesis makes the
correspondence on `M₃` the unique one compatible with `M₂ ⟶ M₃`, so that the triangle with its
correspondences is realised by a short exact sequence of K-injective complexes with a chain map
to its pushforward (`DerivedCategory.exists_shortExact_isKInjective_of_distTriang`). Over a
proper base the operators are then the chain maps on global sections
(`AlgebraicGeometry.Etale.exists_correspondenceOperator_comp_eq_of_isKInjective`), and the traces
add up by `DerivedCategory.trace_eq_trace_add_trace_of_shortExact_of_isPerfect`.

## Main statements

- `AlgebraicGeometry.Etale.correspondenceOperator_comp_map`: the operators are natural in
  morphisms compatible with the correspondences.
- `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_comp_weilDatumIterate`: compatible
  correspondences have compatible iterates.
- `AlgebraicGeometry.Etale.trace_correspondenceOperator_eq_add_of_distTriang`: the additivity.
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

open ProEtale (iterateHom iterateHom_succ)

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {X s : Scheme.{u}} {a : X ⟶ s}
  [QuasiCompact a] [HasCompactification a]

variable {Λ} in
/-- **Naturality of the operators**: a morphism `f : K ⟶ K'` compatible with correspondences
`ψ` on `K` and `ψ'` on `K'` intertwines the operators `T(ψ)` and `T(ψ')` on compactly supported
cohomology. -/
lemma correspondenceOperator_comp_map (h : X ⟶ X) [IsProper h] (ha : h ≫ a = a)
    {K K' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) (ψ' : L((h)^*[ModuleCat.{u + 1} Λ]).obj K' ⟶ K')
    (f : K ⟶ K') (hf : L((h)^*[ModuleCat.{u + 1} Λ]).map f ≫ ψ' = ψ ≫ f) :
    correspondenceOperator Λ h ha ψ ≫ (compactlySupportedGlobalSections _ a).map f =
      (compactlySupportedGlobalSections _ a).map f ≫ correspondenceOperator Λ h ha ψ' := by
  have hn := (lowerShriekPullback Λ h ha).naturality f
  simp only [Functor.comp_map] at hn
  simp only [correspondenceOperator, compactlySupportedGlobalSections, Functor.comp_map,
    ← Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, ← Functor.map_comp, hf]

omit [Finite Λ] in
variable {Λ} in
/-- **Iterates of compatible correspondences are compatible**: if `f : K ⟶ K'` intertwines
correspondences `φ : Lg^* K ⟶ K` and `φ' : Lg^* K' ⟶ K'`, it intertwines their iterates
`φ_m : L(g^m)^* K ⟶ K` and `φ'_m`. -/
lemma leftDerivedUpperStar_map_comp_weilDatumIterate {g : X ⟶ X}
    {K K' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {φ : L((g)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K} {φ' : L((g)^*[ModuleCat.{u + 1} Λ]).obj K' ⟶ K'}
    {f : K ⟶ K'} (hf : L((g)^*[ModuleCat.{u + 1} Λ]).map f ≫ φ' = φ ≫ f) (m : ℕ) :
    L((iterateHom g m)^*[ModuleCat.{u + 1} Λ]).map f ≫ weilDatumIterate φ' m =
      weilDatumIterate φ m ≫ f := by
  induction m with
  | zero =>
    rw [weilDatumIterate_zero, weilDatumIterate_zero]
    exact (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.naturality f
  | succ m ih =>
    rw [weilDatumIterate_succ, weilDatumIterate_succ]
    have hn := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) g (iterateHom g m) _
      (iterateHom_succ g m)).hom.naturality f
    dsimp only [Functor.comp_map] at hn
    rw [reassoc_of% hn, ← Functor.map_comp_assoc, ih, Functor.map_comp_assoc, hf]
    simp only [Category.assoc]

attribute [local instance] _root_.DerivedCategory.braidedCategory'

/-- **Additivity of the traces of correspondences along a triangle**, over a proper base: for a
distinguished triangle `M₁ ⟶ M₂ ⟶ M₃ ⟶ M₁[1]` of `D(X_ét, Λ)` with correspondences
`ψₖ : Lh^* Mₖ ⟶ Mₖ` along a proper endomorphism `h` over `s`, compatible with `M₁ ⟶ M₂` and
`M₂ ⟶ M₃`, such that `Hom(M₁[1], Rh_* M₃) = 0` and the outer compactly supported cohomologies are
perfect, `tr(T(ψ₂)) = tr(T(ψ₁)) + tr(T(ψ₃))` for all choices of duals. -/
theorem trace_correspondenceOperator_eq_add_of_distTriang [IsProper a] (h : X ⟶ X) [IsProper h]
    (ha : h ≫ a = a)
    (T : Triangle (_root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))))
    (hT : T ∈ distTriang _)
    (ψ₁ : L((h)^*[ModuleCat.{u + 1} Λ]).obj T.obj₁ ⟶ T.obj₁)
    (ψ₂ : L((h)^*[ModuleCat.{u + 1} Λ]).obj T.obj₂ ⟶ T.obj₂)
    (ψ₃ : L((h)^*[ModuleCat.{u + 1} Λ]).obj T.obj₃ ⟶ T.obj₃)
    (h₁ : L((h)^*[ModuleCat.{u + 1} Λ]).map T.mor₁ ≫ ψ₂ = ψ₁ ≫ T.mor₁)
    (h₂ : L((h)^*[ModuleCat.{u + 1} Λ]).map T.mor₂ ≫ ψ₃ = ψ₂ ≫ T.mor₂)
    (hvan : ∀ y : T.obj₁⟦(1 : ℤ)⟧ ⟶ ((h)_*[ModuleCat.{u + 1} Λ]).rightDerivedFunctor.obj T.obj₃,
      y = 0)
    (hp₁ : ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj T.obj₁).IsPerfect)
    (hp₃ : ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj T.obj₃).IsPerfect)
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj T.obj₁)]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj T.obj₂)]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj T.obj₃)] :
    trace (correspondenceOperator Λ h ha ψ₂) =
      trace (correspondenceOperator Λ h ha ψ₁) + trace (correspondenceOperator Λ h ha ψ₃) := by
  let E := (h)_*[ModuleCat.{u + 1} Λ]
  let adj := derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h
  let Γ := Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u + 1} Λ)
  let RΓc := compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a
  -- the adjoints `Mₖ ⟶ Rh_* Mₖ` of the correspondences
  have hφ {M M' : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj M ⟶ M) (ψ' : L((h)^*[ModuleCat.{u + 1} Λ]).obj M' ⟶ M')
      (f : M ⟶ M') (hf : L((h)^*[ModuleCat.{u + 1} Λ]).map f ≫ ψ' = ψ ≫ f) :
      f ≫ adj.unit.app M' ≫ E.rightDerivedFunctor.map ψ' =
        (adj.unit.app M ≫ E.rightDerivedFunctor.map ψ) ≫ E.rightDerivedFunctor.map f := by
    have hn := adj.unit.naturality f
    dsimp only [Functor.id_map, Functor.comp_map] at hn
    rw [reassoc_of% hn, ← Functor.map_comp, hf, Functor.map_comp, Category.assoc]
  have hE : ∀ (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) ℤ),
      I.IsKInjective →
        CochainComplex.IsKInjective ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction E
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h) I
  obtain ⟨S, _, _, _, σ, e₁, e₂, e₃, hsplit, he₁, he₂, he₃⟩ :=
    DerivedCategory.exists_shortExact_isKInjective_of_distTriang E hE T hT
      (adj.unit.app _ ≫ E.rightDerivedFunctor.map ψ₁)
      (adj.unit.app _ ≫ E.rightDerivedFunctor.map ψ₂)
      (adj.unit.app _ ≫ E.rightDerivedFunctor.map ψ₃)
      (hφ ψ₁ ψ₂ T.mor₁ h₁) (hφ ψ₂ ψ₃ T.mor₂ h₂) hvan
  -- transport of a correspondence along an isomorphism `e : M ≅ Q(I)`
  have key {M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) ℤ) [I.IsKInjective]
      (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj M ⟶ M) (e : M ≅ _root_.DerivedCategory.Q.obj I)
      (σ : I ⟶ (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      (he : (adj.unit.app _ ≫ E.rightDerivedFunctor.map ψ) ≫ E.rightDerivedFunctor.map e.hom =
        e.hom ≫ _root_.DerivedCategory.Q.map σ ≫ (E.rightDerivedFunctorObjQIso I).inv) :
      ∃ w : RΓc.obj M ≅ _root_.DerivedCategory.Q.obj ((Γ.mapHomologicalComplex _).obj I),
        correspondenceOperator Λ h ha ψ ≫ w.hom = w.hom ≫ _root_.DerivedCategory.Q.map
          ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map σ ≫
            (NatTrans.mapHomologicalComplex
              (lowerStarCompGlobalSectionsIso (ModuleCat.{u + 1} Λ) h).hom
              (ComplexShape.up ℤ)).app I) := by
    let ψ' := L((h)^*[ModuleCat.{u + 1} Λ]).map e.inv ≫ ψ ≫ e.hom
    have hψ' : L((h)^*[ModuleCat.{u + 1} Λ]).map e.hom ≫ ψ' = ψ ≫ e.hom := by
      simp only [ψ', ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hu : adj.unit.app (_root_.DerivedCategory.Q.obj I) ≫ E.rightDerivedFunctor.map ψ' =
        _root_.DerivedCategory.Q.map σ ≫ (E.rightDerivedFunctorObjQIso I).inv := by
      have h' := hφ ψ ψ' e.hom hψ'
      rw [he] at h'
      rw [← cancel_epi e.hom, h']
    obtain ⟨w, hw⟩ := exists_correspondenceOperator_comp_eq_of_isKInjective Λ h ha I σ ψ' hu
    refine ⟨RΓc.mapIso e ≪≫ w, ?_⟩
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
      correspondenceOperator_comp_map h ha ψ ψ' e.hom hψ', Category.assoc, hw, Category.assoc]
  obtain ⟨w₁, hw₁⟩ := key S.X₁ ψ₁ e₁ σ.τ₁ he₁
  obtain ⟨w₂, hw₂⟩ := key S.X₂ ψ₂ e₂ σ.τ₂ he₂
  obtain ⟨w₃, hw₃⟩ := key S.X₃ ψ₃ e₃ σ.τ₃ he₃
  -- the short exact sequence of global sections, with its endomorphism
  let G := Γ.mapHomologicalComplex (ComplexShape.up ℤ)
  let γ := NatTrans.mapHomologicalComplex
    (lowerStarCompGlobalSectionsIso (ModuleCat.{u + 1} Λ) h).hom (ComplexShape.up ℤ)
  let S' := S.map G
  have hS' : S'.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
    obtain ⟨sp⟩ := hsplit n
    exact (sp.map Γ).shortExact
  let v : S' ⟶ S' :=
    { τ₁ := G.map σ.τ₁ ≫ γ.app S.X₁
      τ₂ := G.map σ.τ₂ ≫ γ.app S.X₂
      τ₃ := G.map σ.τ₃ ≫ γ.app S.X₃
      comm₁₂ := by
        have h₁ := γ.naturality S.f
        have h₂ := congrArg G.map σ.comm₁₂
        dsimp only [S', ShortComplex.map_f, Functor.comp_map] at h₁ h₂ ⊢
        rw [G.map_comp, G.map_comp] at h₂
        rw [Category.assoc, ← h₁, ← reassoc_of% h₂]
        rfl
      comm₂₃ := by
        have h₁ := γ.naturality S.g
        have h₂ := congrArg G.map σ.comm₂₃
        dsimp only [S', ShortComplex.map_g, Functor.comp_map] at h₁ h₂ ⊢
        rw [G.map_comp, G.map_comp] at h₂
        rw [Category.assoc, ← h₁, ← reassoc_of% h₂]
        rfl }
  exact _root_.DerivedCategory.trace_eq_trace_add_trace_of_shortExact_of_isPerfect S' hS' v
    (hp₁.of_iso w₁) (hp₃.of_iso w₃) _ _ _ _ _ _ w₁ w₂ w₃ hw₁ hw₂ hw₃

end AlgebraicGeometry.Etale
