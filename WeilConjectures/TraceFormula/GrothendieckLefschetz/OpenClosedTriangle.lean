/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalizationTriangle
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenClosedPieces
public import WeilConjectures.SixFunctors.Etale.Derived.ClopenTransfer

/-!
# The open–closed triangle of the pieces

Let `j : U ⟶ X` be a quasi-compact open immersion and `x : T ⟶ X` a closed immersion with
complementary images. For `K ∈ D(X_ét, Λ)` the open piece `K^U = j_! Lj^* K` and the closed piece
`K^Z = Rx_* Lx^* K` (`AlgebraicGeometry.Etale.openPiece`, `AlgebraicGeometry.Etale.closedPiece`)
sit in the open–closed triangle
```
K^U --ε--> K --η--> K^Z --> K^U⟦1⟧
```
of the counit `ε` of `j_! ⊣ Lj^*` (`AlgebraicGeometry.Etale.openPieceCounit`) and the unit `η` of
`Lx^* ⊣ Rx_*` (`AlgebraicGeometry.Etale.closedPieceUnit`). For an endomorphism `h` and
`ψ : Lh^* K ⟶ K`, the open and closed piece coefficients `ψ_U`, `ψ_Z` are compatible with `ε` and
`η`.

## Main statements

- `AlgebraicGeometry.Etale.exists_distTriang_openPieceCounit_closedPieceUnit`: the open–closed
  triangle.
- `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_openPieceCounit_comp`,
  `AlgebraicGeometry.Etale.leftDerivedUpperStar_map_closedPieceUnit_comp`: the compatibility of
  the piece coefficients with `ε` and `η`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

variable {Λ : Type (u + 1)} [CommRing Λ]

section Triangle

variable {X U T : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (x : T ⟶ X)

/-- The counit `ε : K^U = j_! Lj^* K ⟶ K` of the adjunction `j_! ⊣ Lj^*`. -/
noncomputable def openPieceCounit
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    openPiece Λ j K ⟶ K :=
  (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app K

/-- The unit `η : K ⟶ K^Z = Rx_* Lx^* K` of the adjunction `Lx^* ⊣ Rx_*`. -/
noncomputable def closedPieceUnit
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    K ⟶ closedPiece Λ x K :=
  (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) x).unit.app K

/-- **The open–closed triangle** `j_! Lj^* K ⟶ K ⟶ Rx_* Lx^* K ⟶` for a quasi-compact open
immersion `j` and a closed immersion `x` with complementary images. -/
theorem exists_distTriang_openPieceCounit_closedPieceUnit [Finite Λ] [QuasiCompact j]
    [IsClosedImmersion x] (hjx : Set.range x.base = (Set.range j.base)ᶜ)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ∃ δ, Triangle.mk (openPieceCounit j K) (closedPieceUnit x K) δ ∈ distTriang _ := by
  obtain ⟨w, hw⟩ := exists_distTriang_openClosed (ModuleCat.{u + 1} Λ) j x hjx K
  let e₁ := D((j)_!open[ModuleCat.{u + 1} Λ]).mapIso
    ((leftDerivedUpperStarIsoMapDerivedCategory _ j).app K)
  let e₃ := R((x)_*[ModuleCat.{u + 1} Λ]).mapIso
    ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) x).app K).symm
  refine ⟨e₃.inv ≫ w ≫ e₁.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ hw _
    (Triangle.isoMk (Triangle.mk _ _ w) (Triangle.mk (openPieceCounit j K)
      (closedPieceUnit x K) (e₃.inv ≫ w ≫ e₁.inv⟦(1 : ℤ)⟧')) e₁.symm (Iso.refl _) e₃
      ?_ ?_ ?_).symm⟩
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_mor₁, openPieceCounit,
      openImmersionLowerShriekLeftDerivedUpperStarAdjunction, Adjunction.ofNatIsoRight_counit,
      NatTrans.comp_app, Functor.whiskerRight_app, Iso.symm_inv, e₁, Iso.app_hom,
      Functor.mapIso_hom]
  · rw [Iso.refl_hom, Category.id_comp]
    simp only [Triangle.mk_mor₂, mapDerivedUpperStarLowerStarAdjunction_unit_app, e₃,
      Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc, closedPieceUnit]
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  · simp only [Triangle.mk_obj₃, Triangle.mk_obj₁, Triangle.mk_mor₃, Iso.symm_hom,
      Iso.hom_inv_id_assoc]

/-- For `y = x'` with `x' = x' ≫ h`, the composite
`Lx'^* Lh^* ≅ Ly^* ≅ L(𝟙)^* Lx'^* ≅ Lx'^* ≅ Lx'^* Lh^*` of composition and identity isomorphisms
of the derived pullbacks is the identity. -/
@[reassoc]
private lemma leftDerivedUpperStarComp_inv_app_comp_id_left_hom_app {T' : Scheme.{u}} (x' : T' ⟶ X)
    (h : X ⟶ X) (y : T' ⟶ X) (hy : y = x') (w : y = x' ≫ h) (w' : y = 𝟙 T' ≫ x')
    (hx : x' = x' ≫ h)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) x' h y w).inv.app K ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (𝟙 T') x' y w').hom.app K ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) T').hom.app
        ((L((x')^*[ModuleCat.{u + 1} Λ])).obj K) ≫
      (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) x' h x' hx).hom.app K = 𝟙 _ := by
  subst hy
  rw [leftDerivedUpperStarComp_id_left_hom_app_assoc, Iso.inv_hom_id_app]

variable {j x} {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- **The open piece coefficient is compatible with the counit**: for a cartesian square
`h_U ≫ j = j ≫ h` and `ψ : Lh^* K ⟶ K`, `ψ ∘ Lh^* ε = ε ∘ ψ_U`. -/
theorem leftDerivedUpperStar_map_openPieceCounit_comp {h : X ⟶ X} {hU : U ⟶ U}
    (sq : IsPullback hU j j h) (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map (openPieceCounit j K) ≫ ψ =
      openPieceCoeff sq ψ ≫ openPieceCounit j K := by
  have hc := leftDerivedUpperStar_map_counit_derivedOpenImmersionLowerShriek Λ sq K
  have hn := (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ)
    j).counit_naturality ψ
  simp only [openPieceCounit, openPieceCoeff, Functor.map_comp, Category.assoc]
  erw [hc]
  simp only [Category.assoc]
  erw [← hn]
  simp only [derivedSquareUpperStarIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.map_comp, Category.assoc]

/-- **The closed piece coefficient is compatible with the unit**: for `x ≫ h = x` and
`ψ : Lh^* K ⟶ K`, `ψ_Z ∘ Lh^* η = η ∘ ψ`. -/
theorem leftDerivedUpperStar_map_closedPieceUnit_comp {h : X ⟶ X} (hx : x ≫ h = x)
    (ψ : (L((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map (closedPieceUnit x K) ≫ closedPieceCoeff hx ψ =
      ψ ≫ closedPieceUnit x K := by
  let adj := derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) x
  simp only [closedPieceCoeff, graphPushforwardCoeff, closedPieceUnit]
  rw [← Category.assoc, ← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right,
    ← adj.unit_naturality, ← adj.homEquiv_unit]
  refine congrArg (adj.homEquiv _ _) ?_
  rw [pointCoeff]
  simp only [Category.assoc]
  erw [(leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) x h (𝟙 T ≫ x) _).inv.naturality_assoc,
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (𝟙 T) x (𝟙 T ≫ x) rfl).hom.naturality_assoc]
  rw [Functor.comp_map, ← Functor.map_comp_assoc, adj.left_triangle_components,
    CategoryTheory.Functor.map_id]
  exact (congrArg (_ ≫ _ ≫ ·) (Category.id_comp _)).trans
    (leftDerivedUpperStarComp_inv_app_comp_id_left_hom_app_assoc x h (𝟙 T ≫ x)
      (Category.id_comp x) _ rfl hx.symm K _)

end Triangle

end AlgebraicGeometry.Etale
