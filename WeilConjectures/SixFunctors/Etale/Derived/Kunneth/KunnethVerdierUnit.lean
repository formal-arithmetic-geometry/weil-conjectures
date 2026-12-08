/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalHom
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdier
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Unitor
import WeilConjectures.Tactic.ExactByKernel

/-!
# The unit identifications in the Künneth–Verdier isomorphism

The Künneth–Verdier isomorphism `AlgebraicGeometry.Etale.kunnethVerdierIso` is built from the
external Hom map and two unit identifications, `RHom(Λ_X, M) ≅ M` and `Λ_X ⊠ N ≅ Lp_Y^* N`. This
file identifies them with the abstract ones of a monoidal closed category, as they appear in
`CategoryTheory.curry_eq_externalHomMap_comp`:

- `AlgebraicGeometry.Etale.derivedHomUnitIso_inv_app_eq_unitNatIso`: `M ≅ RHom(Λ_X, M)` is
  `CategoryTheory.MonoidalClosed.unitNatIso`;
- `AlgebraicGeometry.Etale.externalProductUnitLeftIso_inv_eq_unitExternalMap`:
  `Lp_Y^* N ≅ Λ_X ⊠ N` is `CategoryTheory.unitExternalMap`.

## Implementation notes

Several statements are heterogeneous equalities (`HEq`) between a construction on derived
categories of étale sheaves and the corresponding construction of the monoidal closed structure
(for instance `AlgebraicGeometry.Etale.verdierDualEvaluation_heq`). The two sides have types
which agree only up to unfolding (`RHom(K, ω)` against `ihom K` applied to `ω`); stating them
with `HEq` lets them be used without asking the kernel to compare these types again.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal

open scoped CategoryTheory.Functor

namespace CategoryTheory.MonoidalClosed

/-- In a monoidal closed category, the isomorphism `ihom 𝟙 ≅ 𝟭` obtained from the uniqueness of
right adjoints of `𝟙 ⊗ - ≅ 𝟭` (the left unitors) is inverse to
`CategoryTheory.MonoidalClosed.unitNatIso`. The tensor product `T`, the internal hom `H`, the
adjunction `adj` and the isomorphism `e` are variables, to be instantiated without unfolding. -/
lemma rightAdjointUniq_inv_app_heq_unitNatIso {C : Type*} [Category C]
    [MonoidalCategory C] [MonoidalClosed C] (T : C ⥤ C ⥤ C) (H : Cᵒᵖ ⥤ C ⥤ C)
    (hT : T = curriedTensor C) (hH : H = MonoidalClosed.internalHom)
    (adj : T.obj (𝟙_ C) ⊣ H.obj (Opposite.op (𝟙_ C)))
    (hadj : HEq adj (ihom.adjunction (𝟙_ C))) (e : T.obj (𝟙_ C) ≅ 𝟭 C)
    (he : HEq e (NatIso.ofComponents (fun M ↦ λ_ M) (fun f ↦ leftUnitor_naturality f) :
        (curriedTensor C).obj (𝟙_ C) ≅ 𝟭 C)) (M : C) :
    HEq ((adj.rightAdjointUniq (Adjunction.id.ofNatIsoLeft e.symm)).inv.app M)
      (MonoidalClosed.unitNatIso.hom.app M) := by
  subst hT hH
  obtain rfl : adj = ihom.adjunction (𝟙_ C) := eq_of_heq hadj
  obtain rfl := eq_of_heq he
  refine heq_of_eq ?_
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
    MonoidalClosed.whiskerLeft_unitNatIso_hom_app_ihom_ev_app, Adjunction.rightAdjointUniq_inv_app]
  refine (Adjunction.rightAdjointUniq_hom_app_counit _ (ihom.adjunction (𝟙_ C)) M).trans ?_
  simp [Adjunction.ofNatIsoLeft]

end CategoryTheory.MonoidalClosed

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] leftDerivedUpperStarMonoidal

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- `RHom(Λ_X, -) ≅ 𝟭` is defined by the uniqueness of right adjoints of `Λ_X ⊗ᴸ - ≅ 𝟭`. -/
lemma derivedHomUnitIso_eq_rightAdjointUniq (X : Scheme.{u}) :
    derivedHomUnitIso Λ X =
      (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) (𝟙_ _)).rightAdjointUniq
        (Adjunction.id.ofNatIsoLeft
          (derivedTensorLeftUnitorNatIso (ModuleCat.{u + 1} Λ) X).symm) := by
  exact_by_kernel Eq.refl (derivedHomUnitIso Λ X)

/-- `Λ_X ⊗ᴸ - ≅ 𝟭` has the left unitors as components. -/
lemma derivedTensorLeftUnitorNatIso_heq_ofComponents (X : Scheme.{u}) :
    HEq (derivedTensorLeftUnitorNatIso (ModuleCat.{u + 1} Λ) X)
      (NatIso.ofComponents (fun M ↦ λ_ M) (fun f ↦ leftUnitor_naturality f) :
        (curriedTensor (_root_.DerivedCategory (Sheaf X.smallEtaleTopology
          (ModuleCat.{u + 1} Λ)))).obj (𝟙_ _) ≅ 𝟭 _) := by
  exact_by_kernel HEq.refl (derivedTensorLeftUnitorNatIso (ModuleCat.{u + 1} Λ) X)

/-- The tensor–hom adjunction of `D(X_ét)` is that of its closed structure. -/
lemma derivedTensorHomAdjunction_heq {X : Scheme.{u}}
    (A : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) A) (ihom.adjunction A) := by
  exact_by_kernel HEq.refl (derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) A)

/-- The inverse of `RHom(Λ_X, -) ≅ 𝟭` is `CategoryTheory.MonoidalClosed.unitNatIso`. -/
lemma derivedHomUnitIso_inv_app_eq_unitNatIso (X : Scheme.{u})
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedHomUnitIso Λ X).inv.app M = MonoidalClosed.unitNatIso.hom.app M := by
  rw [derivedHomUnitIso_eq_rightAdjointUniq]
  exact eq_of_heq (MonoidalClosed.rightAdjointUniq_inv_app_heq_unitNatIso
    (derivedTensor (ModuleCat.{u + 1} Λ) X) (RHom(X)[ModuleCat.{u + 1} Λ]) rfl rfl _
    (derivedTensorHomAdjunction_heq (𝟙_ _)) _
    (derivedTensorLeftUnitorNatIso_heq_ofComponents X) M)

/-- The evaluation `K ⊗ 𝔻K ⟶ ω` is the evaluation of the internal hom. -/
lemma verdierDualEvaluation_heq [Finite Λ] {X S : Scheme.{u}} (a : X ⟶ S)
    [HasCompactification a]
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    HEq (verdierDualEvaluation Λ a K) ((ihom.ev K).app (dualizingComplex Λ a)) := by
  exact_by_kernel HEq.refl (verdierDualEvaluation Λ a K)

/-- `𝔻K` is `RHom(K, ω)`. -/
lemma verdierDual_obj_eq [Finite Λ] {X S : Scheme.{u}} (a : X ⟶ S)
    [HasCompactification a]
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (verdierDual Λ a).obj (op K) = (ihom K).obj (dualizingComplex Λ a) := by
  exact_by_kernel Eq.refl ((verdierDual Λ a).obj (op K))

/-- `M ⊠ N ≅ RHom(Λ_X, M) ⊠ N` is `Lp₁^*` of `CategoryTheory.MonoidalClosed.unitNatIso`,
tensored with `Lp₂^* N`. -/
lemma externalProductMapIso_derivedHomUnitIso_hom {B X Y : Scheme.{u}} (f : X ⟶ B)
    (g : Y ⟶ B)
    (M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (externalProductMapIso (ModuleCat.{u + 1} Λ) f g ((derivedHomUnitIso Λ X).app M).symm
      (Iso.refl N)).hom =
      (L((pullback.fst f g)^*[ModuleCat.{u + 1} Λ])).map (MonoidalClosed.unitNatIso.hom.app M) ▷
        (L((pullback.snd f g)^*[ModuleCat.{u + 1} Λ])).obj N := by
  have e : ((derivedHomUnitIso Λ X).app M).symm = MonoidalClosed.unitNatIso.app M := by
    ext
    rw [Iso.symm_hom, Iso.app_inv, Iso.app_hom, derivedHomUnitIso_inv_app_eq_unitNatIso]
  rw [e, externalProductMapIso, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    Iso.refl_hom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- `Λ_Z ≅ Lg^* Λ_Y` is the unit `ε` of the monoidal functor `Lg^*`. -/
lemma leftDerivedUpperStarUnitIso_inv_eq_ε {Z Y : Scheme.{u}} (g : Z ⟶ Y) :
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).inv =
      ε (L((g)^*[ModuleCat.{u + 1} Λ])) := by
  refine Iso.inv_ext ?_
  rw [leftDerivedUpperStarUnitIso_hom_eq_η]
  exact Functor.Monoidal.η_ε _

/-- `Lp₂^* N ≅ Λ_X ⊠ N` is `CategoryTheory.unitExternalMap`. -/
lemma externalProductUnitLeftIso_inv_eq_unitExternalMap {B X Y : Scheme.{u}} (f : X ⟶ B)
    (g : Y ⟶ B)
    (N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (externalProductUnitLeftIso Λ f g N).inv = CategoryTheory.unitExternalMap
      (L((pullback.fst f g)^*[ModuleCat.{u + 1} Λ]))
      (L((pullback.snd f g)^*[ModuleCat.{u + 1} Λ])) N := by
  rw [externalProductUnitLeftIso, Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv,
    leftDerivedUpperStarUnitIso_inv_eq_ε, CategoryTheory.unitExternalMap]
  rfl

/-- `RHom` applied to `Lp₂^* N ≅ Λ_X ⊠ N` is `RHom` applied to
`CategoryTheory.unitExternalMap`. -/
lemma derivedHom_map_externalProductUnitLeftIso_hom {B X Y : Scheme.{u}} (f : X ⟶ B)
    (g : Y ⟶ B)
    (N : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (Z : _root_.DerivedCategory (Sheaf (pullback f g).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (((RHom(pullback f g)[ModuleCat.{u + 1} Λ]).mapIso
      (externalProductUnitLeftIso Λ f g N).symm.op).app Z).hom =
      ((RHom(pullback f g)[ModuleCat.{u + 1} Λ]).map (CategoryTheory.unitExternalMap
        (L((pullback.fst f g)^*[ModuleCat.{u + 1} Λ]))
        (L((pullback.snd f g)^*[ModuleCat.{u + 1} Λ])) N).op).app Z := by
  rw [Iso.app_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
    externalProductUnitLeftIso_inv_eq_unitExternalMap]


end AlgebraicGeometry.Etale
