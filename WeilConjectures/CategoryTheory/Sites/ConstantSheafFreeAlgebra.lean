/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.CommutativeSiteDerivedConstantModuleFunctor
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Sections of the constant sheaf of a finite free algebra

Let `A'` be an `A`-algebra which is free of finite rank over `A` with basis `b`. On any site, the
sections of the constant sheaf of rings `A'` over an object `U` form a free module over the
sections of the constant sheaf `A` over `U`, with basis the constant sections `b i`.

## Main statements

* `CategoryTheory.constantSheaf_bijective_sum_basis`: the map `r ↦ ∑ i, r i • b i` from
  `ι → Γ(U, A)` to `Γ(U, A')` is bijective.

## Implementation details

The map `r ↦ ∑ i, r i • b i` is a morphism from the sheaf of types `U ↦ (ι → Γ(U, A))` to the
underlying sheaf of types of `A'`. Precomposed with the constant sections of `ι → A`, which are
locally surjective, it is the sheafification unit of `A'` after the coordinate isomorphism of `b`,
which is locally bijective. Hence it is locally bijective, and a locally bijective morphism of
sheaves is an isomorphism.
-/

@[expose] public noncomputable section

universe w u v

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A A' : Type (max u v)) [CommRing A] [CommRing A'] [Algebra A A']

/-- The constant sections `A ⟶ Γ(U, A)` of the constant sheaf of rings. -/
abbrev constantSection (U : Cᵒᵖ) : A →+* (realizationRing J A).obj.obj U :=
  ((toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of A))).app U).hom

/-- The morphism of constant sheaves of rings induced by `A ⟶ A'`. -/
abbrev constantAlgebraMap : realizationRing J A ⟶ realizationRing J A' :=
  (constantSheaf J CommRingCat.{max u v}).map (CommRingCat.ofHom (algebraMap A A'))

/-- The constant section of the image of `a` is the image of the constant section of `a`. -/
theorem constantAlgebraMap_constantSection (U : Cᵒᵖ) (a : A) :
    (constantAlgebraMap J A A').hom.app U (constantSection J A U a) =
      constantSection J A' U (algebraMap A A' a) := by
  have h := toSheafify_naturality J
    ((Functor.const Cᵒᵖ).map (CommRingCat.ofHom (algebraMap A A')))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h U) a).symm

/-- Constant sections are natural. -/
theorem map_constantSection {U V : Cᵒᵖ} (g : U ⟶ V) (a : A) :
    (realizationRing J A).obj.map g (constantSection J A U a) = constantSection J A V a :=
  (ConcreteCategory.congr_hom
    ((toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of A))).naturality g) a).symm

variable {ι : Type (max u v)}

/-- The presheaf of types `U ↦ (ι → Γ(U, A))`. -/
@[simps]
def constantSectionsPi : Cᵒᵖ ⥤ Type (max u v) where
  obj U := ι → (realizationRing J A).obj.obj U
  map g := ↾fun r i ↦ (realizationRing J A).obj.map g (r i)
  map_id U := by
    ext r i
    exact ConcreteCategory.congr_hom ((realizationRing J A).obj.map_id U) (r i)
  map_comp f g := by
    ext r i
    exact ConcreteCategory.congr_hom ((realizationRing J A).obj.map_comp f g) (r i)

/-- The presheaf `U ↦ (ι → Γ(U, A))` is a sheaf. -/
theorem constantSectionsPi_isSheaf : Presheaf.IsSheaf J (constantSectionsPi J A (ι := ι)) := by
  let e : (realizationRing J A).obj ⋙ forget CommRingCat ⋙ coyoneda.obj (op ι) ≅
      constantSectionsPi J A (ι := ι) :=
    NatIso.ofComponents (fun U ↦ TypeCat.homEquiv.toIso) (fun _ ↦ rfl)
  exact (Presheaf.isSheaf_of_iso_iff e).1 (Presheaf.isSheaf_comp_of_isSheaf J _ _
    (realizationRing J A).property)

/-- The morphism `r ↦ ∑ i, r i • b i` to the underlying presheaf of types of `A'`. -/
def sumBasis [Fintype ι] (b : ι → A') :
    constantSectionsPi J A (ι := ι) ⟶ (realizationRing J A').obj ⋙ forget CommRingCat where
  app U := ↾fun r ↦
    ∑ i, (constantAlgebraMap J A A').hom.app U (r i) * constantSection J A' U (b i)
  naturality U V g := by
    ext r
    change ∑ i, (constantAlgebraMap J A A').hom.app V ((realizationRing J A).obj.map g (r i)) *
        constantSection J A' V (b i) = (realizationRing J A').obj.map g
        (∑ i, (constantAlgebraMap J A A').hom.app U (r i) * constantSection J A' U (b i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_constantSection]
    congr 1
    exact ConcreteCategory.congr_hom ((constantAlgebraMap J A A').hom.naturality g) (r i)

/-- The constant sections of `ι → A`, coordinatewise. -/
def constantSectionsPiUnit :
    (Functor.const Cᵒᵖ).obj (ι → A) ⟶ constantSectionsPi J A (ι := ι) where
  app U := ↾fun a i ↦ constantSection J A U (a i)
  naturality U V g := by
    ext a
    funext i
    exact (map_constantSection J A g (a i)).symm

/-- The coordinates of a basis, as a morphism of constant presheaves of types. -/
def basisCoordinates [Fintype ι] (b : Module.Basis ι A A') :
    (Functor.const Cᵒᵖ).obj (ι → A) ⟶
      (Functor.const Cᵒᵖ).obj (CommRingCat.of A') ⋙ forget CommRingCat where
  app _ := ↾fun a ↦ (∑ i, algebraMap A A' (a i) * b i : A')
  naturality _ _ _ := rfl

theorem constantSectionsPiUnit_comp_sumBasis [Fintype ι] (b : Module.Basis ι A A') :
    constantSectionsPiUnit J A ≫ sumBasis J A A' b =
      basisCoordinates (C := C) A A' b ≫ Functor.whiskerRight
        (toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of A'))) (forget CommRingCat) := by
  ext U a
  change ∑ i, (constantAlgebraMap J A A').hom.app U (constantSection J A U (a i)) *
      constantSection J A' U (b i) =
    constantSection J A' U (∑ i, algebraMap A A' (a i) * b i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, constantAlgebraMap_constantSection]

instance isLocallySurjective_constantSectionsPiUnit [Finite ι] :
    Presheaf.IsLocallySurjective J (constantSectionsPiUnit J A (ι := ι)) where
  imageSieve_mem {U} r := by
    have := Fintype.ofFinite ι
    let S : J.Cover U := Finset.univ.inf fun i : ι ↦
      ⟨Presheaf.imageSieve (toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of A))) (r i),
        Presheaf.imageSieve_mem J _ (r i)⟩
    refine J.superset_covering ?_ S.2
    intro V g hg
    have h (i : ι) : ∃ a : A, constantSection J A (op V) a =
        (realizationRing J A).obj.map g.op (r i) :=
      (Finset.inf_le (Finset.mem_univ i) : S ≤ _) g hg
    choose a ha using h
    refine ⟨a, ?_⟩
    funext i
    exact ha i

theorem basisCoordinates_bijective [Fintype ι] (b : Module.Basis ι A A') (U : Cᵒᵖ) :
    Function.Bijective ((basisCoordinates (C := C) A A' b).app U) := by
  have h : (fun a : ι → A ↦ ∑ i, algebraMap A A' (a i) * b i) = b.equivFun.symm := by
    funext a
    simp only [Module.Basis.equivFun_symm_apply, Algebra.smul_def]
  change Function.Bijective (fun a : ι → A ↦ ∑ i, algebraMap A A' (a i) * b i)
  rw [h]
  exact b.equivFun.symm.bijective

/-- The sections of the constant sheaf of a finite free algebra form a free module over the
sections of the constant sheaf of the base, with the constant basis. -/
theorem constantSheaf_bijective_sum_basis [Fintype ι] (b : Module.Basis ι A A') (U : Cᵒᵖ) :
    Function.Bijective fun r : ι → (realizationRing J A).obj.obj U ↦
      ∑ i, (constantAlgebraMap J A A').hom.app U (r i) * constantSection J A' U (b i) := by
  let F₂ : Sheaf J (Type (max u v)) :=
    ⟨constantSectionsPi J A (ι := ι), constantSectionsPi_isSheaf J A⟩
  let F₃ : Sheaf J (Type (max u v)) := (sheafCompose J (forget CommRingCat)).obj
    (realizationRing J A')
  let L : F₂ ⟶ F₃ := ⟨sumBasis J A A' b⟩
  have hc : Presheaf.IsLocallyInjective J (basisCoordinates (C := C) A A' b) :=
    Presheaf.isLocallyInjective_of_injective J _
      (fun U ↦ (basisCoordinates_bijective (C := C) A A' b U).1)
  have hs : Presheaf.IsLocallySurjective J (basisCoordinates (C := C) A A' b) :=
    Presheaf.isLocallySurjective_of_surjective J _
      (fun U ↦ (basisCoordinates_bijective (C := C) A A' b U).2)
  have : Presheaf.IsLocallyInjective J L.hom :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J _
      (constantSectionsPiUnit_comp_sumBasis J A A' b)
  have : Presheaf.IsLocallySurjective J L.hom :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (constantSectionsPiUnit_comp_sumBasis J A A' b)
  have : IsIso L := (Sheaf.isLocallyBijective_iff_isIso L).1 ⟨inferInstance, inferInstance⟩
  have : IsIso ((sheafToPresheaf J _).map L) := inferInstance
  have : IsIso (L.hom.app U) := NatIso.isIso_app_of_isIso ((sheafToPresheaf J _).map L) U
  have hb := (isIso_iff_bijective (L.hom.app U)).1 this
  refine ⟨fun r s h ↦ ?_, fun β ↦ ?_⟩
  · exact hb.1 h
  · exact hb.2 β

end CategoryTheory
