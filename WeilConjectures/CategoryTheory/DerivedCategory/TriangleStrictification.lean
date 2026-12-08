/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Coproducts
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective

/-!
# Strict models of triangles with compatible maps to a derived functor

Let `C` be an abelian category with K-injective resolutions and `E : C ⥤ C` an additive functor
sending K-injective complexes to K-injective complexes. Let `M₁ ⟶ M₂ ⟶ M₃ ⟶ M₁[1]` be a
distinguished triangle of `D(C)` with maps `φₖ : Mₖ ⟶ RE(Mₖ)` compatible with the first two
morphisms of the triangle, and assume `Hom(M₁[1], RE(M₃)) = 0`. Then the triangle with the
maps `φₖ` is realised by a degreewise split short exact sequence of K-injective complexes
`0 ⟶ I₁ ⟶ I₂ ⟶ I₃ ⟶ 0` with a morphism of short exact sequences `σ : I ⟶ E(I)`.

## Main statements

- `DerivedCategory.exists_shortExact_isKInjective_of_distTriang`

## Implementation details

Represent `M₁ ⟶ M₂` by a chain map of K-injective complexes and replace it by a degreewise split
monomorphism through the mapping cylinder; its cokernel is K-injective and isomorphic to `M₃`.
Represent `φ₁` and `φ₂` by chain maps `σ₁`, `σ₂` (the targets `E(Iₖ)` are K-injective); the
square of the first morphism commutes up to a homotopy, which extends along the degreewise split
monomorphism `I₁ ⟶ I₂`, so that `σ₂` may be corrected to make it commute. The map `σ₃` induced
on the cokernels realises `φ₃`: both are compatible with `M₂ ⟶ M₃`, and such a map is unique
since `Hom(M₁[1], RE(M₃)) = 0`.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace CochainComplex

open HomComplex

variable {C : Type*} [Category C]

section Preadditive

variable [Preadditive C]

/-- **Homotopy extension along a degreewise split monomorphism**: let `i : P ⟶ Q` be a morphism
of cochain complexes with a degreewise retraction `r` (a `0`-cochain with `i ≫ r = 𝟙`). If
`i ≫ v` is homotopic to `u`, then `v` is homotopic to a morphism `v'` such that `i ≫ v' = u`. -/
lemma exists_homotopy_comp_eq_of_retraction {P Q R : CochainComplex C ℤ} (i : P ⟶ Q)
    (r : Cochain Q P 0) (hr : (Cochain.ofHom i).comp r (zero_add 0) = Cochain.ofHom (𝟙 P))
    {u : P ⟶ R} {v : Q ⟶ R} (H : Homotopy (i ≫ v) u) :
    ∃ (v' : Q ⟶ R) (_ : Homotopy v v'), i ≫ v' = u := by
  obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ H
  let w : Cochain Q R (-1) := r.comp z (zero_add _)
  let v' : Q ⟶ R := Cocycle.homOf
    (Cocycle.mk (Cochain.ofHom v - δ (-1) 0 w) 1 (zero_add 1) (by simp [δ_δ]))
  have hv' : Cochain.ofHom v' = Cochain.ofHom v - δ (-1) 0 w :=
    Cocycle.cochain_ofHom_homOf_eq_coe _
  refine ⟨v', (Cochain.equivHomotopy v v').symm ⟨w, by rw [hv']; abel⟩, ?_⟩
  apply Cochain.ofHom_injective
  rw [Cochain.ofHom_comp, hv', Cochain.comp_sub, ← δ_ofHom_comp,
    ← Cochain.comp_assoc_of_first_is_zero_cochain, hr, Cochain.id_comp, ← Cochain.ofHom_comp, hz]
  abel

end Preadditive

variable [Abelian C]

/-- The mapping cone of a morphism between K-injective cochain complexes is K-injective. -/
instance isKInjective_mappingCone {F G : CochainComplex C ℤ} (φ : F ⟶ G) [F.IsKInjective]
    [G.IsKInjective] : (mappingCone φ).IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.ext_of_isTriangulatedClosed₂ _
    (rot_of_distTriang _ (HomotopyCategory.mappingCone_triangleh_distinguished φ))
    (IsKInjective.rightOrthogonal G)
    ((HomotopyCategory.subcategoryAcyclic C).rightOrthogonal.le_shift 1 _
      (IsKInjective.rightOrthogonal F))

end CochainComplex

namespace DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- A morphism `Q K ⟶ Q L` in the derived category with `L` K-injective is the image of a
morphism of cochain complexes. -/
lemma exists_Q_map_eq_of_isKInjective {K L : CochainComplex C ℤ} [L.IsKInjective]
    (g : Q.obj K ⟶ Q.obj L) : ∃ f : K ⟶ L, Q.map f = g := by
  obtain ⟨g', rfl⟩ := (homEquivOfIsKInjective K L).surjective g
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective g'
  exact ⟨f, (homEquivOfIsKInjective_quotient_map f).symm⟩

/-- Two morphisms of cochain complexes with K-injective target which become equal in the
derived category are homotopic. -/
lemma nonempty_homotopy_of_Q_map_eq {K L : CochainComplex C ℤ} [L.IsKInjective] {f g : K ⟶ L}
    (h : Q.map f = Q.map g) : Nonempty (Homotopy f g) := by
  rw [← homEquivOfIsKInjective_quotient_map, ← homEquivOfIsKInjective_quotient_map] at h
  exact ⟨HomotopyCategory.homotopyOfEq _ _ ((homEquivOfIsKInjective K L).injective h)⟩

variable [Abelian.HasKInjectiveResolutions C]

/-- Naturality of the isomorphism `R(F)(Q I) ≅ Q (F I)` with respect to morphisms of
K-injective complexes. -/
@[reassoc]
lemma rightDerivedFunctorObjQIso_inv_naturality {D : Type*} [Category D] [Abelian D]
    [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] {I J : CochainComplex C ℤ} [I.IsKInjective]
    [J.IsKInjective] (f : I ⟶ J) :
    Q.map ((F.mapHomologicalComplex _).map f) ≫ (F.rightDerivedFunctorObjQIso J).inv =
      (F.rightDerivedFunctorObjQIso I).inv ≫ F.rightDerivedFunctor.map (Q.map f) := by
  have h₁ := (quotientCompQhIso D).inv.naturality ((F.mapHomologicalComplex _).map f)
  have h₂ := F.rightDerivedFunctorUnit.naturality ((HomotopyCategory.quotient _ _).map f)
  have h₃ := (quotientCompQhIso C).hom.naturality f
  dsimp at h₁ h₂ h₃
  simp only [Functor.rightDerivedFunctorObjQIso, Iso.trans_inv, Iso.symm_inv, asIso_hom,
    Functor.mapIso_inv, Iso.app_inv, Iso.app_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← F.rightDerivedFunctor.map_comp,
    ← F.rightDerivedFunctor.map_comp, h₃]

/-- Naturality of the isomorphism `R(F)(Q I) ≅ Q (F I)` with respect to morphisms of
K-injective complexes (version with the forward isomorphisms). -/
@[reassoc]
lemma rightDerivedFunctorObjQIso_hom_naturality {D : Type*} [Category D] [Abelian D]
    [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] {I J : CochainComplex C ℤ} [I.IsKInjective]
    [J.IsKInjective] (f : I ⟶ J) :
    F.rightDerivedFunctor.map (Q.map f) ≫ (F.rightDerivedFunctorObjQIso J).hom =
      (F.rightDerivedFunctorObjQIso I).hom ≫ Q.map ((F.mapHomologicalComplex _).map f) := by
  rw [← cancel_mono (F.rightDerivedFunctorObjQIso J).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Category.assoc, rightDerivedFunctorObjQIso_inv_naturality,
    Iso.hom_inv_id_assoc]

/-- Every distinguished triangle of `D(C)` is isomorphic to the image of the rotation of the
standard triangle `F ⟶ G ⟶ mappingCone φ ⟶ F⟦1⟧` of a morphism `φ : F ⟶ G` of K-injective
complexes. -/
lemma exists_iso_mappingCone_triangle_rotate (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang _) :
    ∃ (F G : CochainComplex C ℤ) (_ : F.IsKInjective) (_ : G.IsKInjective) (φ : F ⟶ G)
      (e₁ : T.obj₁ ≅ Q.obj G) (e₂ : T.obj₂ ≅ Q.obj (CochainComplex.mappingCone φ))
      (e₃ : T.obj₃ ≅ Q.obj (F⟦(1 : ℤ)⟧)),
      T.mor₁ ≫ e₂.hom = e₁.hom ≫ Q.map (CochainComplex.mappingCone.inr φ) ∧
      T.mor₂ ≫ e₃.hom = e₂.hom ≫ Q.map (CochainComplex.mappingCone.triangle φ).mor₃ := by
  obtain ⟨G, _, ⟨e₁⟩⟩ := exists_iso_Q_obj_of_isKInjective T.obj₁
  obtain ⟨F, _, ⟨eF⟩⟩ := exists_iso_Q_obj_of_isKInjective (T.obj₃⟦(-1 : ℤ)⟧)
  obtain ⟨φ, hφ⟩ := exists_Q_map_eq_of_isKInjective (eF.inv ≫ T.invRotate.mor₁ ≫ e₁.hom)
  have hφ' : eF.hom ≫ Q.map φ = T.invRotate.mor₁ ≫ e₁.hom := by
    rw [hφ]
    exact eF.hom_inv_id_assoc _
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso T.invRotate
    (Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ)) (inv_rot_of_distTriang _ hT)
    (mappingCone_triangle_distinguished φ) (Arrow.isoMk eF e₁ hφ')
  let e' : T ≅ (Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ)).rotate :=
    (invRotCompRot.app T).symm ≪≫ (rotate _).mapIso e
  obtain ⟨y, hy⟩ : ∃ y : Q.obj (F⟦(1 : ℤ)⟧) ≅ (Q.obj F)⟦(1 : ℤ)⟧,
    y.hom = (Q.commShiftIso (1 : ℤ)).hom.app F := ⟨(Q.commShiftIso (1 : ℤ)).app F, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Q.obj (CochainComplex.mappingCone φ) ⟶ Q.obj (F⟦(1 : ℤ)⟧),
    δ = Q.map (CochainComplex.mappingCone.triangle φ).mor₃ := ⟨_, rfl⟩
  obtain ⟨a₁, a₂, a₃, c₁, c₂⟩ : ∃ (a₁ : T.obj₁ ≅ Q.obj G)
      (a₂ : T.obj₂ ≅ Q.obj (CochainComplex.mappingCone φ)) (a₃ : T.obj₃ ≅ (Q.obj F)⟦(1 : ℤ)⟧),
      T.mor₁ ≫ a₂.hom = a₁.hom ≫ Q.map (CochainComplex.mappingCone.inr φ) ∧
      T.mor₂ ≫ a₃.hom = a₂.hom ≫ δ ≫ y.hom :=
    ⟨Triangle.π₁.mapIso e', Triangle.π₂.mapIso e', Triangle.π₃.mapIso e', e'.hom.comm₁,
      hy ▸ hδ ▸ e'.hom.comm₂⟩
  have c₂' : T.mor₂ ≫ (a₃ ≪≫ y.symm).hom = a₂.hom ≫ δ := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, c₂]
    simp
  subst hδ
  exact ⟨F, G, inferInstance, inferInstance, φ, a₁, a₂, a₃ ≪≫ y.symm, c₁, c₂'⟩

end DerivedCategory

namespace DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  [Abelian.HasKInjectiveResolutions C] (E : C ⥤ C) [E.Additive]

/-- **Strict models of a triangle with compatible maps to a derived functor**: a distinguished
triangle `M₁ ⟶ M₂ ⟶ M₃ ⟶ M₁[1]` of `D(C)` with maps `φₖ : Mₖ ⟶ RE(Mₖ)` compatible with
`M₁ ⟶ M₂` and `M₂ ⟶ M₃`, such that `Hom(M₁[1], RE(M₃)) = 0`, is isomorphic to the image of a
degreewise split short exact sequence `I` of K-injective complexes, with the `φₖ` given by a
morphism of short complexes `σ : I ⟶ E(I)`. -/
theorem exists_shortExact_isKInjective_of_distTriang
    (hE : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _)
    (φ₁ : T.obj₁ ⟶ E.rightDerivedFunctor.obj T.obj₁)
    (φ₂ : T.obj₂ ⟶ E.rightDerivedFunctor.obj T.obj₂)
    (φ₃ : T.obj₃ ⟶ E.rightDerivedFunctor.obj T.obj₃)
    (h₁ : T.mor₁ ≫ φ₂ = φ₁ ≫ E.rightDerivedFunctor.map T.mor₁)
    (h₂ : T.mor₂ ≫ φ₃ = φ₂ ≫ E.rightDerivedFunctor.map T.mor₂)
    (hvan : ∀ y : T.obj₁⟦(1 : ℤ)⟧ ⟶ E.rightDerivedFunctor.obj T.obj₃, y = 0) :
    ∃ (S : ShortComplex (CochainComplex C ℤ)) (_ : S.X₁.IsKInjective) (_ : S.X₂.IsKInjective)
      (_ : S.X₃.IsKInjective) (σ : S ⟶ S.map (E.mapHomologicalComplex (ComplexShape.up ℤ)))
      (e₁ : T.obj₁ ≅ Q.obj S.X₁) (e₂ : T.obj₂ ≅ Q.obj S.X₂) (e₃ : T.obj₃ ≅ Q.obj S.X₃),
      (∀ n, Nonempty (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting) ∧
      φ₁ ≫ E.rightDerivedFunctor.map e₁.hom =
        e₁.hom ≫ Q.map σ.τ₁ ≫ (E.rightDerivedFunctorObjQIso S.X₁).inv ∧
      φ₂ ≫ E.rightDerivedFunctor.map e₂.hom =
        e₂.hom ≫ Q.map σ.τ₂ ≫ (E.rightDerivedFunctorObjQIso S.X₂).inv ∧
      φ₃ ≫ E.rightDerivedFunctor.map e₃.hom =
        e₃.hom ≫ Q.map σ.τ₃ ≫ (E.rightDerivedFunctorObjQIso S.X₃).inv := by
  obtain ⟨F, G, _, _, φ, e₁, e₂, e₃, c₁, c₂⟩ := exists_iso_mappingCone_triangle_rotate T hT
  have hE' (I : CochainComplex C ℤ) [I.IsKInjective] :
      CochainComplex.IsKInjective ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    hE I inferInstance
  obtain ⟨δ, hδ⟩ : ∃ δ : CochainComplex.mappingCone φ ⟶ F⟦(1 : ℤ)⟧,
    δ = (CochainComplex.mappingCone.triangle φ).mor₃ := ⟨_, rfl⟩
  have hzero : CochainComplex.mappingCone.inr φ ≫ δ = 0 := by
    subst hδ
    exact CochainComplex.mappingCone.inr_triangleδ φ
  have hS (n : ℤ) : Nonempty ((ShortComplex.mk _ _ hzero).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting := by
    subst hδ
    exact ⟨CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ n⟩
  replace c₂ : T.mor₂ ≫ e₃.hom = e₂.hom ≫ Q.map δ := by
    subst hδ
    exact c₂
  let S : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk _ _ hzero
  have hSE : S.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ (hS n).some.shortExact
  obtain ⟨σ₁, hσ₁⟩ := exists_Q_map_eq_of_isKInjective
    (e₁.inv ≫ φ₁ ≫ E.rightDerivedFunctor.map e₁.hom ≫ (E.rightDerivedFunctorObjQIso G).hom)
  obtain ⟨σ₂, hσ₂⟩ := exists_Q_map_eq_of_isKInjective
    (e₂.inv ≫ φ₂ ≫ E.rightDerivedFunctor.map e₂.hom ≫
      (E.rightDerivedFunctorObjQIso (CochainComplex.mappingCone φ)).hom)
  have hinr : Q.map (CochainComplex.mappingCone.inr φ) = e₁.inv ≫ T.mor₁ ≫ e₂.hom := by
    rw [c₁, Iso.inv_hom_id_assoc]
  obtain ⟨H⟩ := nonempty_homotopy_of_Q_map_eq (f := CochainComplex.mappingCone.inr φ ≫ σ₂)
    (g := σ₁ ≫ (E.mapHomologicalComplex _).map (CochainComplex.mappingCone.inr φ)) (by
      rw [Q.map_comp, Q.map_comp, hσ₂, hσ₁, Category.assoc, Category.assoc, Category.assoc,
        ← rightDerivedFunctorObjQIso_hom_naturality, hinr]
      simp [reassoc_of% h₁])
  obtain ⟨σ₂', H', hσ₂'⟩ := CochainComplex.exists_homotopy_comp_eq_of_retraction _ _
    (CochainComplex.mappingCone.inr_snd φ) H
  let σ₃ : F⟦(1 : ℤ)⟧ ⟶ (E.mapHomologicalComplex _).obj (F⟦(1 : ℤ)⟧) :=
    hSE.gIsCokernel.desc (CokernelCofork.ofπ (σ₂' ≫ (E.mapHomologicalComplex _).map S.g) (by
      rw [← Category.assoc, hσ₂', Category.assoc, ← Functor.map_comp, S.zero, Functor.map_zero,
        comp_zero]))
  have hσ₃ : δ ≫ σ₃ =
      σ₂' ≫ (E.mapHomologicalComplex _).map δ :=
    hSE.gIsCokernel.fac _ WalkingParallelPair.one
  have hQσ₂' : Q.map σ₂' = e₂.inv ≫ φ₂ ≫ E.rightDerivedFunctor.map e₂.hom ≫
      (E.rightDerivedFunctorObjQIso (CochainComplex.mappingCone φ)).hom := by
    rw [← Q_map_eq_of_homotopy _ H', hσ₂]
  let ψ : T.obj₃ ⟶ E.rightDerivedFunctor.obj T.obj₃ := e₃.hom ≫ Q.map σ₃ ≫
    (E.rightDerivedFunctorObjQIso (F⟦(1 : ℤ)⟧)).inv ≫ E.rightDerivedFunctor.map e₃.inv
  have hmor₂ : T.mor₂ = e₂.hom ≫ Q.map δ ≫ e₃.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact c₂
  have key : T.mor₂ ≫ (φ₃ - ψ) = 0 := by
    rw [Preadditive.comp_sub, sub_eq_zero, h₂, hmor₂]
    simp only [ψ, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Q.map_comp_assoc, hσ₃, Q.map_comp_assoc, rightDerivedFunctorObjQIso_inv_naturality_assoc,
      hQσ₂']
    simp
  obtain ⟨y, hy⟩ := Triangle.yoneda_exact₃ T hT (φ₃ - ψ) key
  rw [hvan y, comp_zero, sub_eq_zero] at hy
  refine ⟨S, inferInstanceAs G.IsKInjective,
    inferInstanceAs (CochainComplex.mappingCone φ).IsKInjective,
    inferInstanceAs (F⟦(1 : ℤ)⟧).IsKInjective,
    { τ₁ := σ₁, τ₂ := σ₂', τ₃ := σ₃, comm₁₂ := hσ₂'.symm, comm₂₃ := hσ₃.symm },
    e₁, e₂, e₃, hS, ?_, ?_, ?_⟩
  · rw [hσ₁]
    simp [S]
  · rw [hQσ₂']
    simp [S]
  · rw [hy]
    simp [ψ, S]

end DerivedCategory
