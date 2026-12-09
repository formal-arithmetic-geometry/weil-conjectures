/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence
public import WeilConjectures.TraceFormula.RationalWeilTraceFormula

/-!
# Point counting with `ℓ`-adic coefficients

Let `Φ` be the model Frobenius of a separated model `X₀` of finite type over a finite field, and
`Λ` one of the coefficient rings `𝒪_E`, `E` (a finite extension of `ℚ_ℓ`; for instance `E = ℚ_ℓ`)
or `ℚ̄_ℓ`. Give the constant sheaf `Λ_X`, the unit of `Dᵇc(X)⟦Λ⟧`, the Weil structure
`LΦ^* Λ_X ≅ Λ_X` of the monoidal functor `LΦ^*`. Then for every `m ≥ 1`
```
tr_Λ(Frob_{X,Λ_X}^m | RΓ_c(X, Λ_X)) = #X₀(𝔽_{q^m}) · 1_Λ
```
(`ProEtale.CondensedRing.PadicIntegersRingObj.trace_pow_compactFrobenius_unit_eq_natCard`,
`ProEtale.CondensedRing.ContinuousMapRingObj.trace_pow_compactFrobenius_unit_eq_natCard`,
`ProEtale.CondensedRing.trace_pow_compactFrobenius_unit_eq_natCard`). The points of `X₀` over
`𝔽_{q^m}` are the rational points of `X` fixed by `Φ_m` (`IsModelFrobenius.fixedPointEquiv`).

The formula is the trace formula for `(Λ_X, ε⁻¹)`, since the stalk maps of the iterated Weil
structures `ε_{Φ_m}⁻¹` of the unit are identities, by the compatibility of the unit comparisons
with the composition of pullbacks.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

variable {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

/-! ### Iterates and stalks of a family of unit comparisons -/

section Unit

variable {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]

/-- A family of maps `ε_a : La^* I ⟶ I` indexed by morphisms, read along equal morphisms. -/
lemma eqToHom_comp_eq_of_eq {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom] {I : Dᵇc(X.left)⟦Λ⟧} {J : Dᵇc(Y.left)⟦Λ⟧}
    (ε : ∀ a : Y ⟶ X, (boundedConstructibleUpperStar Λ ℓ a).obj I ⟶ J) {a b : Y ⟶ X}
    (h : a = b) :
    eqToHom (by rw [h]) ≫ ε b = ε a := by
  subst h
  simp

/-- **Iterates of a compatible family of maps**: if maps `ε_a : La^* I ⟶ I` are compatible with
the composition isomorphisms of the pullbacks, then the iterates of `ε_Φ` are the maps `ε_{Φ_m}`,
for `m ≥ 1`. -/
theorem frobeniusCoefficientIterate_eq_of_comp {Φ : X ⟶ X} {I : Dᵇc(X.left)⟦Λ⟧}
    (ε : ∀ a : X ⟶ X, (boundedConstructibleUpperStar Λ ℓ a).obj I ⟶ I)
    (hε : ∀ a b : X ⟶ X, (boundedConstructibleUpperStarComp Λ ℓ a b).hom.app I ≫
      (boundedConstructibleUpperStar Λ ℓ a).map (ε b) ≫ ε a = ε (a ≫ b))
    {m : ℕ} (hm : 1 ≤ m) :
    frobeniusCoefficientIterate (ℓ := ℓ) (ε Φ) m = ε (frobeniusIterate Φ m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [frobeniusCoefficientIterate_one]
    exact eqToHom_comp_eq_of_eq ℓ ε (frobeniusIterate_one Φ)
  | succ m hm ih =>
    simp only [frobeniusCoefficientIterate, ih, hε]
    exact eqToHom_comp_eq_of_eq ℓ ε (frobeniusIterate_succ Φ m)

/-- **The stalk maps of a compatible family of maps are identities**: if `x ≫ h = x` and maps
`ε_y : Ly^* I ⟶ J` (isomorphisms) and `ε_h : Lh^* I ⟶ I` are compatible with the composition
isomorphism of `x ≫ h`, then the stalk map of `ε_h` at `x` is the identity. -/
theorem eqToHom_comp_upperStarComp_hom_app_comp_map_eq_id {x : point k ⟶ X} {h : X ⟶ X}
    (hx : x ≫ h = x) {I : Dᵇc(X.left)⟦Λ⟧} {J : Dᵇc((point k).left)⟦Λ⟧}
    (εx : ∀ y : point k ⟶ X, (boundedConstructibleUpperStar Λ ℓ y).obj I ⟶ J)
    [IsIso (εx x)] (εh : (boundedConstructibleUpperStar Λ ℓ h).obj I ⟶ I)
    (hc : (boundedConstructibleUpperStarComp Λ ℓ x h).hom.app I ≫
      (boundedConstructibleUpperStar Λ ℓ x).map εh ≫ εx x = εx (x ≫ h)) :
    eqToHom (by rw [hx]) ≫ (boundedConstructibleUpperStarComp Λ ℓ x h).hom.app I ≫
      (boundedConstructibleUpperStar Λ ℓ x).map εh = 𝟙 _ := by
  rw [← cancel_mono (εx x), Category.assoc, Category.assoc, hc, Category.id_comp]
  exact eqToHom_comp_eq_of_eq ℓ εx hx.symm

end Unit

/-! ### The unit comparisons of the pullbacks -/

/-- The counit of the restriction of a strong monoidal functor to full monoidal subcategories is
the counit of the functor. -/
private lemma monoidalLift_η_hom {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {P : ObjectProperty C} [P.IsMonoidal] {Q : ObjectProperty D}
    [Q.IsMonoidal] (F : C ⥤ D) [F.Monoidal] (hF : ∀ X : P.FullSubcategory, Q (F.obj X.obj)) :
    (Functor.OplaxMonoidal.η (Q.lift (P.ι ⋙ F) hF)).hom = Functor.OplaxMonoidal.η F :=
  rfl

section UnitComparison

variable {Y Z : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

variable (E : PadicAlgCl.FiniteIntermediateField ℓ)

private lemma PadicIntegersRingObj.boundedConstructibleUpperStar_εIso_inv_hom (f : X ⟶ Y) :
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ
        f)).inv.hom =
      (leftDerivedUpperStarUnitIso (Profinite.padicIntegersRingObj ℓ E.1) f.left).hom :=
  rfl

private lemma PadicIntegersRingObj.leftDerivedUpperStarUnitIso_hom_comp_left (f : X ⟶ Y) (g : Y ⟶ Z) :
    (leftDerivedUpperStarUnitIso (Profinite.padicIntegersRingObj ℓ E.1) (f ≫ g).left).hom =
      (leftDerivedUpperStarUnitIso (Profinite.padicIntegersRingObj ℓ E.1) (f.left ≫ g.left)).hom :=
  rfl

private lemma PadicIntegersRingObj.leftDerivedUpperStarComp_hom_app_unit_obj (f : X ⟶ Y) (g : Y ⟶ Z) :
    (leftDerivedUpperStarComp (Profinite.padicIntegersRingObj ℓ E.1) f.left g.left).hom.app (𝟙_
        Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧).obj =
      (leftDerivedUpperStarComp (Profinite.padicIntegersRingObj ℓ E.1) f.left g.left).hom.app (𝟙_ _) :=
  rfl

/-- The composition isomorphism `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` of the derived pullbacks on bounded
constructible `𝒪_E`-complexes is compatible with the unit comparisons. -/
lemma PadicIntegersRingObj.boundedConstructibleUpperStarComp_hom_app_unit (f : X ⟶ Y) (g : Y ⟶ Z) :
    (boundedConstructibleUpperStarComp (Profinite.padicIntegersRingObj ℓ E.1) ℓ f g).hom.app (𝟙_ _) ≫
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ f).map
          (Functor.Monoidal.εIso
            (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ g)).inv ≫
        (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ f)).inv =
      (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ (f ≫ g))).inv := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStarComp_hom_app_hom,
    boundedConstructibleUpperStar_map_hom, PadicIntegersRingObj.boundedConstructibleUpperStar_εIso_inv_hom]
  exact (congrArg (· ≫ _) (PadicIntegersRingObj.leftDerivedUpperStarComp_hom_app_unit_obj ℓ E f g)).trans
    ((leftDerivedUpperStarComp_hom_app_unit (Profinite.padicIntegersRingObj ℓ E.1) f.left g.left).trans
      (PadicIntegersRingObj.leftDerivedUpperStarUnitIso_hom_comp_left ℓ E f g).symm)

private lemma ContinuousMapRingObj.boundedConstructibleUpperStar_η_hom (f : X ⟶ Y) :
    (Functor.OplaxMonoidal.η (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ
        f)).hom = Functor.OplaxMonoidal.η L((f.left)^*⟦Profinite.continuousMapRingObj E.1⟧) := by
  unfold boundedConstructibleUpperStar
  exact monoidalLift_η_hom _ _

private lemma ContinuousMapRingObj.boundedConstructibleUpperStar_εIso_inv_hom (f : X ⟶ Y) :
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ
        f)).inv.hom =
      (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj E.1) f.left).hom :=
  ContinuousMapRingObj.boundedConstructibleUpperStar_η_hom ℓ E f

private lemma ContinuousMapRingObj.leftDerivedUpperStarUnitIso_hom_comp_left (f : X ⟶ Y) (g : Y ⟶ Z) :
    (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj E.1) (f ≫ g).left).hom =
      (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj E.1) (f.left ≫ g.left)).hom :=
  rfl

private lemma ContinuousMapRingObj.leftDerivedUpperStarComp_hom_app_unit_obj (f : X ⟶ Y) (g : Y ⟶ Z) :
    (leftDerivedUpperStarComp (Profinite.continuousMapRingObj E.1) f.left g.left).hom.app (𝟙_
        Dᵇc(Z.left)⟦Profinite.continuousMapRingObj E.1⟧).obj =
      (leftDerivedUpperStarComp (Profinite.continuousMapRingObj E.1) f.left g.left).hom.app (𝟙_ _) :=
  rfl

/-- The composition isomorphism `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*` of the derived pullbacks on bounded
constructible `E`-complexes is compatible with the unit comparisons. -/
lemma ContinuousMapRingObj.boundedConstructibleUpperStarComp_hom_app_unit (f : X ⟶ Y) (g : Y ⟶ Z) :
    (boundedConstructibleUpperStarComp (Profinite.continuousMapRingObj E.1) ℓ f g).hom.app (𝟙_ _) ≫
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ f).map
          (Functor.Monoidal.εIso
            (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ g)).inv ≫
        (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ f)).inv =
      (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ (f ≫ g))).inv := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStarComp_hom_app_hom,
    boundedConstructibleUpperStar_map_hom, ContinuousMapRingObj.boundedConstructibleUpperStar_εIso_inv_hom]
  exact (congrArg (· ≫ _) (ContinuousMapRingObj.leftDerivedUpperStarComp_hom_app_unit_obj ℓ E f g)).trans
    ((leftDerivedUpperStarComp_hom_app_unit (Profinite.continuousMapRingObj E.1) f.left g.left).trans
      (ContinuousMapRingObj.leftDerivedUpperStarUnitIso_hom_comp_left ℓ E f g).symm)

end UnitComparison

/-! ### Point counting -/

section PointCount

attribute [local instance] boundedConstructibleBraiding
  ContinuousMapRingObj.boundedConstructibleBraiding
  PadicIntegersRingObj.boundedConstructibleBraiding

/-- An endomorphism equal to the identity of an object isomorphic to the unit has trace `1`. -/
private lemma trace_eq_id_of_eq_id {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {Y : C} [HasRightDual Y] (w : Y ≅ 𝟙_ C) {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    trace f = 𝟙 _ := by
  subst hf
  rw [trace_eq_of_iso w (𝟙 Y) (𝟙 _) (by simp), trace_id_tensorUnit]

variable {k₀ : Type u} [Field k₀] [Finite k₀] [Algebra k₀ k] {X₀ : Scheme.{u}}
  {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X}

variable (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The stalk maps of the iterated Weil structures of the constant sheaf `𝒪_{E,X}` are
identities. -/
theorem PadicIntegersRingObj.graphStalkMap_unit_eq_id {m : ℕ} (hm : 1 ≤ m) (x : RationalPoint X)
    (hx : x ≫ frobeniusIterate Φ m = x) :
    PadicIntegersRingObj.graphStalkMap (𝟙_ _) (frobeniusIterate Φ m)
      (frobeniusCoefficientIterate (ℓ := ℓ) (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ)).inv m)
      x hx = 𝟙 _ := by
  rw [PadicIntegersRingObj.graphStalkMap, frobeniusCoefficientIterate_eq_of_comp ℓ
    (fun a ↦ (Functor.Monoidal.εIso
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ a)).inv)
    (fun a b ↦ by
      convert PadicIntegersRingObj.boundedConstructibleUpperStarComp_hom_app_unit ℓ E a b using 2)
    hm]
  exact eqToHom_comp_upperStarComp_hom_app_comp_map_eq_id ℓ hx
    (fun y ↦ (Functor.Monoidal.εIso
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ y)).inv) _
    (by convert PadicIntegersRingObj.boundedConstructibleUpperStarComp_hom_app_unit ℓ E x _ using 2)

/-- **Point counting with coefficients in `𝒪_E`**: for the constant sheaf `𝒪_{E,X}` with its
Weil structure `LΦ^* 𝒪_{E,X} ≅ 𝒪_{E,X}` and every `m ≥ 1`,
```
tr_{𝒪_E}(Frob_{X,𝒪_E}^m | RΓ_c(X, 𝒪_E)) = #X₀(𝔽_{q^m}) · 1.
``` -/
theorem PadicIntegersRingObj.trace_pow_compactFrobenius_unit_eq_natCard [IsAlgClosed k]
    (hΦ : IsModelFrobenius Φ f₀ p) [IsProper Φ.left] {m : ℕ} (hm : 1 ≤ m)
    [Finite (FixedPoint Φ m)]
    [HasRightDual ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).obj
      (𝟙_ _))]
    [∀ x : RationalPoint X, HasRightDual
      ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ x).obj (𝟙_ _))] :
    trace (End.of ((PadicIntegersRingObj.compactPullback ℓ E.1 Φ).app (𝟙_ _) ≫
        (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).map
          (Functor.Monoidal.εIso
            (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ)).inv) ^
          m).asHom =
      Nat.card (FixedPoint Φ m) • 𝟙 _ := by
  let := Fintype.ofFinite (FixedPoint Φ m)
  calc _ = _ := PadicIntegersRingObj.trace_pow_compactFrobenius_eq_sum ℓ E hΦ (𝟙_ _)
        (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ)).symm hm
    _ = ∑ _x : FixedPoint Φ m, 𝟙 (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)) :=
      Finset.sum_congr rfl fun x _ ↦ by
        convert trace_eq_id_of_eq_id (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ x.1)).symm
          (PadicIntegersRingObj.graphStalkMap_unit_eq_id ℓ E hm x.1 x.2) using 3
        simp only [Iso.symm_hom]
    _ = Nat.card (FixedPoint Φ m) • 𝟙 _ := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The stalk maps of the iterated Weil structures of the constant sheaf `E_X` are identities. -/
theorem ContinuousMapRingObj.graphStalkMap_unit_eq_id {m : ℕ} (hm : 1 ≤ m) (x : RationalPoint X)
    (hx : x ≫ frobeniusIterate Φ m = x) :
    ContinuousMapRingObj.graphStalkMap ℓ E (𝟙_ _) (frobeniusIterate Φ m)
      (frobeniusCoefficientIterate (ℓ := ℓ) (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ Φ)).inv m)
      x hx = 𝟙 _ := by
  have hi := frobeniusCoefficientIterate_eq_of_comp ℓ (Φ := Φ)
    (fun a ↦ (Functor.Monoidal.εIso
      (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ a)).inv)
    (fun a b ↦ by
      convert ContinuousMapRingObj.boundedConstructibleUpperStarComp_hom_app_unit ℓ E a b using 2)
    hm
  have h₀ := eqToHom_comp_upperStarComp_hom_app_comp_map_eq_id ℓ hx
    (fun y ↦ (Functor.Monoidal.εIso
      (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ y)).inv)
    ((Functor.Monoidal.εIso (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ
      (frobeniusIterate Φ m))).inv)
    (by convert ContinuousMapRingObj.boundedConstructibleUpperStarComp_hom_app_unit ℓ E x _ using 2)
  rw [ContinuousMapRingObj.graphStalkMap]
  convert h₀ using 4

/-- **Point counting with coefficients in a finite extension `E` of `ℚ_ℓ`** (for instance
`E = ℚ_ℓ`): for the constant sheaf `E_X` with its Weil structure `LΦ^* E_X ≅ E_X` and every
`m ≥ 1`,
```
tr_E(Frob_{X,E}^m | RΓ_c(X, E)) = #X₀(𝔽_{q^m}) · 1.
``` -/
theorem ContinuousMapRingObj.trace_pow_compactFrobenius_unit_eq_natCard [IsAlgClosed k]
    (hΦ : IsModelFrobenius Φ f₀ p) [IsProper Φ.left] {m : ℕ} (hm : 1 ≤ m)
    [Finite (FixedPoint Φ m)]
    [HasRightDual ((ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).obj
      (𝟙_ _))]
    [∀ x : RationalPoint X, HasRightDual
      ((boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ x).obj (𝟙_ _))] :
    trace (End.of ((ContinuousMapRingObj.compactPullback ℓ E Φ).app (𝟙_ _) ≫
        (ContinuousMapRingObj.boundedConstructibleLowerShriek ℓ E (toPoint X)).map
          (Functor.Monoidal.εIso
            (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ Φ)).inv) ^
          m).asHom =
      Nat.card (FixedPoint Φ m) • 𝟙 _ := by
  let := Fintype.ofFinite (FixedPoint Φ m)
  calc _ = _ := ContinuousMapRingObj.trace_pow_compactFrobenius_eq_sum ℓ E hΦ (𝟙_ _)
        (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ Φ)).symm hm
    _ = ∑ _x : FixedPoint Φ m, 𝟙 (𝟙_ (Dᵇc((point k).left)⟦Profinite.continuousMapRingObj E.1⟧)) :=
      Finset.sum_congr rfl fun x _ ↦ by
        convert trace_eq_id_of_eq_id (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.1) ℓ x.1)).symm
          (ContinuousMapRingObj.graphStalkMap_unit_eq_id ℓ E hm x.1 x.2) using 3
        simp only [Iso.symm_hom]
    _ = Nat.card (FixedPoint Φ m) • 𝟙 _ := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The stalk maps of the iterated Weil structures of the constant sheaf `ℚ̄_{ℓ,X}` are
identities. -/
theorem graphStalkMap_unit_eq_id {m : ℕ} (hm : 1 ≤ m) (x : RationalPoint X)
    (hx : x ≫ frobeniusIterate Φ m = x) :
    Correspondence.graphStalkMap (𝟙_ _) (frobeniusIterate Φ m)
      (frobeniusCoefficientIterate (ℓ := ℓ) (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ Φ)).inv m)
      x hx = 𝟙 _ := by
  rw [Correspondence.graphStalkMap, frobeniusCoefficientIterate_eq_of_comp ℓ
    (fun a ↦ (Functor.Monoidal.εIso
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ a)).inv)
    (fun a b ↦ by convert boundedConstructibleUpperStarComp_hom_app_unit ℓ a b using 2) hm]
  exact eqToHom_comp_upperStarComp_hom_app_comp_map_eq_id ℓ hx
    (fun y ↦ (Functor.Monoidal.εIso
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ y)).inv) _
    (by convert boundedConstructibleUpperStarComp_hom_app_unit ℓ x _ using 2)

/-- **Point counting with coefficients in `ℚ̄_ℓ`**: for the constant sheaf `ℚ̄_{ℓ,X}` with its
Weil structure `LΦ^* ℚ̄_{ℓ,X} ≅ ℚ̄_{ℓ,X}` and every `m ≥ 1`,
```
tr_{ℚ̄_ℓ}(Frob_{X,ℚ̄_ℓ}^m | RΓ_c(X, ℚ̄_ℓ)) = #X₀(𝔽_{q^m}) · 1.
``` -/
theorem trace_pow_compactFrobenius_unit_eq_natCard [IsAlgClosed k]
    (hΦ : IsModelFrobenius Φ f₀ p) [IsProper Φ.left] {m : ℕ} (hm : 1 ≤ m)
    [Finite (FixedPoint Φ m)]
    [HasRightDual ((boundedConstructibleLowerShriek ℓ (toPoint X)).obj (𝟙_ _))]
    [∀ x : RationalPoint X, HasRightDual
      ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x).obj (𝟙_ _))] :
    trace (End.of ((compactPullback ℓ Φ).app (𝟙_ _) ≫
        (boundedConstructibleLowerShriek ℓ (toPoint X)).map
          (Functor.Monoidal.εIso
            (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ Φ)).inv) ^
          m).asHom =
      Nat.card (FixedPoint Φ m) • 𝟙 _ := by
  let := Fintype.ofFinite (FixedPoint Φ m)
  calc _ = trace (frobeniusCompactOperator ℓ (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ Φ)).inv m) := by
        rw [frobeniusCompactOperator_eq_pow, frobeniusCompactOperator_one]
    _ = _ := trace_frobeniusCompactOperator_eq_sum ℓ hΦ (𝟙_ _) _ hm
    _ = ∑ _x : FixedPoint Φ m, 𝟙 (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) :=
      Finset.sum_congr rfl fun x _ ↦ trace_eq_id_of_eq_id (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x.1)).symm
        (graphStalkMap_unit_eq_id ℓ hm x.1 x.2)
    _ = Nat.card (FixedPoint Φ m) • 𝟙 _ := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]


end PointCount

end AlgebraicGeometry.ProEtale.CondensedRing
