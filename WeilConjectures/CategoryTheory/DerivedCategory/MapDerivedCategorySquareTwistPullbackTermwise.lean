/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareCube
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoCommShift
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleUnitPullback

/-!
# Derived squares and the termwise twist-pullback compatibility

Abstract statements about the isomorphisms `Functor.mapDerivedCategorySquareIso` induced on
derived categories by isomorphisms of composites of exact functors: the pasting
`Functor.derivedPastedSquareIso` is the derived square of the underived pasting
(`Functor.derivedPastedSquareIso_hom_app`), and a commutative cube of underived squares, together
with the commutation with the shifts, gives the termwise twist-pullback compatibility
(`Functor.map_twistPullbackTermwise_eq`).

## Main statements

* `CategoryTheory.Functor.derivedPastedSquareIso_hom_app`
* `CategoryTheory.Functor.map_twistPullbackTermwise_eq`
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

open scoped CategoryTheory.Functor

namespace CategoryTheory.TwoSquare

/-- The components of a horizontal composite of 2-squares, without the associators. -/
lemma hComp_app_eq_comp {C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category C₁] [Category C₂] [Category C₃]
    [Category C₄] [Category C₅] [Category C₆] {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃} {R : C₂ ⥤ C₄}
    {B : C₃ ⥤ C₄} {T' : C₂ ⥤ C₅} {R' : C₅ ⥤ C₆} {B' : C₄ ⥤ C₆}
    (w : TwoSquare T L R B) (w' : TwoSquare T' R R' B') (X : C₁) :
    (w.hComp w').app X = w'.app (T.obj X) ≫ B'.map (w.app X) := by
  simp

end CategoryTheory.TwoSquare

namespace CategoryTheory.Functor

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section PastedSquare

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

/-- The associativity of the composition isomorphisms `mapDerivedCategoryCompIso`, at an
object. -/
lemma mapDerivedCategoryCompIso_inv_app_comp_map_hom_app (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (K : DerivedCategory A) :
    (mapDerivedCategoryCompIso G H).inv.app (D(F).obj K) ≫
        D(H).map ((mapDerivedCategoryCompIso F G).hom.app K) =
      (mapDerivedCategoryCompIso F (G ⋙ H)).hom.app K ≫
        (mapDerivedCategoryCompIso (F ⋙ G) H).inv.app K := by
  have h := congr_app (mapDerivedCategoryCompIso_assoc F G H) K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app] at h
  rw [← cancel_epi ((mapDerivedCategoryCompIso F (G ⋙ H)).inv.app K), Iso.inv_hom_id_app_assoc,
    reassoc_of% h, ← Functor.map_comp, Iso.inv_hom_id_app]
  simp

/-- The associativity of the composition isomorphisms `mapDerivedCategoryCompIso`, at an object,
in inverse form. -/
lemma map_mapDerivedCategoryCompIso_inv_app_comp_hom_app (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (K : DerivedCategory A) :
    D(H).map ((mapDerivedCategoryCompIso F G).inv.app K) ≫
        (mapDerivedCategoryCompIso G H).hom.app (D(F).obj K) =
      (mapDerivedCategoryCompIso (F ⋙ G) H).hom.app K ≫
        (mapDerivedCategoryCompIso F (G ⋙ H)).inv.app K := by
  have h := mapDerivedCategoryCompIso_inv_app_comp_map_hom_app F G H K
  have h' : (mapDerivedCategoryCompIso (F ⋙ G) H).inv.app K =
      (mapDerivedCategoryCompIso F (G ⋙ H)).inv.app K ≫
        (mapDerivedCategoryCompIso G H).inv.app (D(F).obj K) ≫
        D(H).map ((mapDerivedCategoryCompIso F G).hom.app K) := by
    rw [h, Iso.inv_hom_id_app_assoc]
  rw [← cancel_epi ((mapDerivedCategoryCompIso (F ⋙ G) H).inv.app K), Iso.inv_hom_id_app_assoc,
    h']
  simp

omit [HasDerivedCategory B] [HasDerivedCategory C] in
/-- The derived functor of an associator is the identity. -/
lemma mapDerivedCategoryNatIso_associator_hom (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    (mapDerivedCategoryNatIso (associator F G H)).hom = 𝟙 _ :=
  mapDerivedCategoryNatIso_refl

omit [HasDerivedCategory B] [HasDerivedCategory C] in
/-- The derived functor of an inverse associator is the identity. -/
lemma mapDerivedCategoryNatIso_associator_symm_hom (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    (mapDerivedCategoryNatIso (associator F G H).symm).hom = 𝟙 _ :=
  mapDerivedCategoryNatIso_refl

end PastedSquare

section DerivedPastedSquare

variable {A₁ A₂ B₁ B₂ E₁ E₂ : Type*} [Category A₁] [Category A₂] [Category B₁] [Category B₂]
  [Category E₁] [Category E₂] [Abelian A₁] [Abelian A₂] [Abelian B₁] [Abelian B₂]
  [Abelian E₁] [Abelian E₂] [HasDerivedCategory A₁] [HasDerivedCategory A₂]
  [HasDerivedCategory B₁] [HasDerivedCategory B₂] [HasDerivedCategory E₁]
  [HasDerivedCategory E₂]
  {pe : A₁ ⥤ A₂} {ν₁ : A₁ ⥤ B₁} {ν₂ : A₂ ⥤ B₂} {pb : B₁ ⥤ B₂} {ρ₁ : B₁ ⥤ E₁} {ρ₂ : B₂ ⥤ E₂}
  {s p : E₁ ⥤ E₂}
  [pe.Additive] [PreservesFiniteLimits pe] [PreservesFiniteColimits pe]
  [ν₁.Additive] [PreservesFiniteLimits ν₁] [PreservesFiniteColimits ν₁]
  [ν₂.Additive] [PreservesFiniteLimits ν₂] [PreservesFiniteColimits ν₂]
  [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  [ρ₁.Additive] [PreservesFiniteLimits ρ₁] [PreservesFiniteColimits ρ₁]
  [ρ₂.Additive] [PreservesFiniteLimits ρ₂] [PreservesFiniteColimits ρ₂]
  [s.Additive] [PreservesFiniteLimits s] [PreservesFiniteColimits s]
  [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]

/-- The pasting `derivedPastedSquareIso` of derived squares is the derived square of the pasting
`pastedSquareIso` of the underived squares, read through `ιe : Le ≅ D(pe)`. -/
lemma derivedPastedSquareIso_hom_app (Le : DerivedCategory A₁ ⥤ DerivedCategory A₂)
    (ιe : Le ≅ pe.mapDerivedCategory) (Lb : DerivedCategory B₁ ⥤ DerivedCategory B₂)
    (ιb : Lb ≅ pb.mapDerivedCategory) (c : ν₁ ⋙ pb ≅ pe ⋙ ν₂) (e : pb ⋙ ρ₂ ≅ ρ₁ ⋙ s)
    (o : p ≅ s) (K : DerivedCategory A₁) :
    (derivedPastedSquareIso Le ιe Lb ιb c e o).hom.app K =
      (ν₂ ⋙ ρ₂).mapDerivedCategory.map (ιe.hom.app K) ≫
        (mapDerivedCategorySquareIso (pastedSquareIso c e o)).hom.app K := by
  have hR := congr_app (mapDerivedCategoryNatIso_isoWhiskerRight c.symm ρ₂) K
  have hL := congr_app (mapDerivedCategoryNatIso_isoWhiskerLeft ν₁ e) K
  have hO := congr_app (mapDerivedCategoryNatIso_isoWhiskerLeft (ν₁ ⋙ ρ₁) o.symm) K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    mapDerivedCategoryNatIso_symm] at hR hL hO
  simp only [derivedPastedSquareIso, pastedSquareIso, mapDerivedCategorySquareIso, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, NatTrans.comp_app, isoWhiskerLeft_hom,
    isoWhiskerRight_hom, isoWhiskerLeft_inv, isoWhiskerRight_inv, whiskerLeft_app,
    whiskerRight_app, associator_hom_app, associator_inv_app, Category.id_comp, Category.assoc,
    mapDerivedCategoryNatIso_trans, Functor.map_comp]
  have hR' : (mapDerivedCategoryNatIso (isoWhiskerRight c.symm ρ₂)).hom.app K =
      (mapDerivedCategoryCompIso (pe ⋙ ν₂) ρ₂).inv.app K ≫
        D(ρ₂).map ((mapDerivedCategoryNatIso c).inv.app K) ≫
        (mapDerivedCategoryCompIso (ν₁ ⋙ pb) ρ₂).hom.app K := by
    rw [← reassoc_of% hR, Iso.inv_hom_id_app, Category.comp_id]
  have hL' : (mapDerivedCategoryNatIso (isoWhiskerLeft ν₁ e)).hom.app K =
      (mapDerivedCategoryCompIso ν₁ (pb ⋙ ρ₂)).inv.app K ≫
        (mapDerivedCategoryNatIso e).hom.app (D(ν₁).obj K) ≫
        (mapDerivedCategoryCompIso ν₁ (ρ₁ ⋙ s)).hom.app K := by
    rw [← reassoc_of% hL, Iso.inv_hom_id_app, Category.comp_id]
  have hO' : (mapDerivedCategoryNatIso (isoWhiskerLeft (ν₁ ⋙ ρ₁) o.symm)).hom.app K =
      (mapDerivedCategoryCompIso (ν₁ ⋙ ρ₁) s).inv.app K ≫
        (mapDerivedCategoryNatIso o).inv.app (D(ν₁ ⋙ ρ₁).obj K) ≫
        (mapDerivedCategoryCompIso (ν₁ ⋙ ρ₁) p).hom.app K := by
    rw [← reassoc_of% hO, Iso.inv_hom_id_app, Category.comp_id]
  have hn : (mapDerivedCategoryCompIso ν₂ ρ₂).inv.app (Le.obj K) ≫
      D(ρ₂).map (D(ν₂).map (ιe.hom.app K)) =
      D(ν₂ ⋙ ρ₂).map (ιe.hom.app K) ≫
        (mapDerivedCategoryCompIso ν₂ ρ₂).inv.app (D(pe).obj K) :=
    ((mapDerivedCategoryCompIso ν₂ ρ₂).inv.naturality (ιe.hom.app K)).symm
  rw [hR', hL', hO', mapDerivedCategoryNatIso_associator_hom,
    mapDerivedCategoryNatIso_associator_symm_hom, mapDerivedCategoryNatIso_associator_symm_hom,
    ← Functor.map_comp_assoc D(ρ₂) (ιb.inv.app _), Iso.inv_hom_id_app, Functor.map_id,
    Category.id_comp, reassoc_of% hn,
    reassoc_of% (mapDerivedCategoryCompIso_inv_app_comp_map_hom_app pe ν₂ ρ₂ K),
    reassoc_of% (map_mapDerivedCategoryCompIso_inv_app_comp_hom_app ν₁ pb ρ₂ K),
    reassoc_of% (mapDerivedCategoryCompIso_inv_app_comp_map_hom_app ν₁ ρ₁ s K)]
  simp

end DerivedPastedSquare

section ShiftComparison

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) {t : A ⥤ A} {tw : B ⥤ B}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [t.Additive] [PreservesFiniteLimits t] [PreservesFiniteColimits t]
  [tw.Additive] [PreservesFiniteLimits tw] [PreservesFiniteColimits tw]
  {DT : DerivedCategory A ⥤ DerivedCategory A} (T : DT ≅ D(t)) (i : t ⋙ F ≅ F ⋙ tw) (m : ℤ)

/-- The comparison `D(F)((DT X)[m]) ≅ (D(tw) (D(F) X))[m]` given by the commutation of `D(F)`
with the shift and by the derived square of `i : t ⋙ F ≅ F ⋙ tw` read through `T : DT ≅ D(t)`,
at an object. -/
lemma shiftSquareComparison_hom_app (X : DerivedCategory A) :
    (associator DT (shiftFunctor _ m) D(F) ≪≫ isoWhiskerLeft DT (D(F).commShiftIso m) ≪≫
        (associator _ _ _).symm ≪≫
        isoWhiskerRight (isoWhiskerRight T D(F) ≪≫ mapDerivedCategoryCompIso t F ≪≫
          mapDerivedCategoryNatIso i ≪≫ (mapDerivedCategoryCompIso F tw).symm)
          (shiftFunctor _ m) ≪≫ associator _ _ _).hom.app X =
      (D(F).commShiftIso m).hom.app (DT.obj X) ≫
        (D(F).map (T.hom.app X) ≫ (mapDerivedCategorySquareIso i).hom.app X)⟦m⟧' := by
  simp

/-- The inverse of the comparison of `shiftSquareComparison_hom_app`, at an object. -/
lemma shiftSquareComparison_inv_app (X : DerivedCategory A) :
    (associator DT (shiftFunctor _ m) D(F) ≪≫ isoWhiskerLeft DT (D(F).commShiftIso m) ≪≫
        (associator _ _ _).symm ≪≫
        isoWhiskerRight (isoWhiskerRight T D(F) ≪≫ mapDerivedCategoryCompIso t F ≪≫
          mapDerivedCategoryNatIso i ≪≫ (mapDerivedCategoryCompIso F tw).symm)
          (shiftFunctor _ m) ≪≫ associator _ _ _).inv.app X =
      ((mapDerivedCategorySquareIso i).inv.app X ≫ D(F).map (T.inv.app X))⟦m⟧' ≫
        (D(F).commShiftIso m).inv.app (DT.obj X) := by
  simp

end ShiftComparison

section TwistPullbackTermwise

variable {A C P R : Type*} [Category A] [Category C] [Category P] [Category R]
  [Abelian A] [Abelian C] [Abelian P] [Abelian R]
  [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory P] [HasDerivedCategory R]
  {tP : A ⥤ A} {a : A ⥤ C} {tW : C ⥤ C} {ΦP : A ⥤ P} {ΦW : C ⥤ R}
  {twP : P ⥤ P} {al : P ⥤ R} {twW : R ⥤ R}
  [tP.Additive] [PreservesFiniteLimits tP] [PreservesFiniteColimits tP]
  [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  [tW.Additive] [PreservesFiniteLimits tW] [PreservesFiniteColimits tW]
  [ΦP.Additive] [PreservesFiniteLimits ΦP] [PreservesFiniteColimits ΦP]
  [ΦW.Additive] [PreservesFiniteLimits ΦW] [PreservesFiniteColimits ΦW]
  [twP.Additive] [PreservesFiniteLimits twP] [PreservesFiniteColimits twP]
  [al.Additive] [PreservesFiniteLimits al] [PreservesFiniteColimits al]
  [twW.Additive] [PreservesFiniteLimits twW] [PreservesFiniteColimits twW]

/-- The derived form of a commutative cube of comparison squares with top face
`δ₀ : tP ⋙ a ≅ a ⋙ tW`, bottom face `τ₀ : twP ⋙ al ≅ al ⋙ twW`, side faces `iP`, `iW` and the
commutation `β₀ : a ⋙ ΦW ≅ ΦP ⋙ al` on the two remaining faces. -/
theorem map_mapDerivedCategorySquareIso_hom_app_comp_twistPullbackTermwise
    (δ₀ : tP ⋙ a ≅ a ⋙ tW) (β₀ : a ⋙ ΦW ≅ ΦP ⋙ al) (iP : tP ⋙ ΦP ≅ ΦP ⋙ twP)
    (iW : tW ⋙ ΦW ≅ ΦW ⋙ twW) (τ₀ : twP ⋙ al ≅ al ⋙ twW)
    (hU : ∀ M : A, ΦW.map (δ₀.hom.app M) ≫ iW.hom.app (a.obj M) =
      β₀.hom.app (tP.obj M) ≫ al.map (iP.hom.app M) ≫ τ₀.hom.app (ΦP.obj M) ≫
        twW.map (β₀.inv.app M))
    (X : DerivedCategory A) :
    D(ΦW).map ((mapDerivedCategorySquareIso δ₀).hom.app X) ≫
        (mapDerivedCategorySquareIso iW).hom.app (D(a).obj X) =
      (mapDerivedCategorySquareIso β₀).hom.app (D(tP).obj X) ≫
        D(al).map ((mapDerivedCategorySquareIso iP).hom.app X) ≫
        (mapDerivedCategorySquareIso τ₀).hom.app (D(ΦP).obj X) ≫
        D(twW).map ((mapDerivedCategorySquareIso β₀).inv.app X) := by
  have h := mapDerivedCategorySquareIso_cube β₀ iP iW β₀ δ₀ τ₀ (by
    ext M
    simp [reassoc_of% (hU M)]) X
  rw [reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id_app]
  simp


/-- **Abstract form of the termwise twist-pullback compatibility.** Let `La ≅ D(a)` be a derived
functor identified with `D(a)`, `DTP ≅ D(tP)`, `DTW ≅ D(tW)` and `β : La ⋙ D(ΦW) ≅ D(ΦP) ⋙ D(al)`
be `D(β₀)` read through `ι`. Then, under the cube condition `hU`, the image under `D(ΦW)` of the
comparison `La((DTP X)[2]) ⟶ (DTW (La X))[2]` built from `δ₀` agrees with the composite of `β`,
the comparisons built from `iP`, `iW` and the comparison built from `τ₀`. -/
theorem map_twistPullbackTermwise_eq (δ₀ : tP ⋙ a ≅ a ⋙ tW) (β₀ : a ⋙ ΦW ≅ ΦP ⋙ al)
    (iP : tP ⋙ ΦP ≅ ΦP ⋙ twP) (iW : tW ⋙ ΦW ≅ ΦW ⋙ twW) (τ₀ : twP ⋙ al ≅ al ⋙ twW)
    (hU : ∀ M : A, ΦW.map (δ₀.hom.app M) ≫ iW.hom.app (a.obj M) =
      β₀.hom.app (tP.obj M) ≫ al.map (iP.hom.app M) ≫ τ₀.hom.app (ΦP.obj M) ≫
        twW.map (β₀.inv.app M))
    {La : DerivedCategory A ⥤ DerivedCategory C} (ι : La ≅ D(a))
    {DTP : DerivedCategory A ⥤ DerivedCategory A} (TP : DTP ≅ D(tP))
    {DTW : DerivedCategory C ⥤ DerivedCategory C} (TW : DTW ≅ D(tW))
    (β : La ⋙ D(ΦW) ≅ D(ΦP) ⋙ D(al))
    (hβ : ∀ K, β.hom.app K = D(ΦW).map (ι.hom.app K) ≫ (mapDerivedCategorySquareIso β₀).hom.app K)
    (X : DerivedCategory A) :
    D(ΦW).map (ι.hom.app ((DTP.obj X)⟦(2 : ℤ)⟧) ≫
        (D(a).commShiftIso (2 : ℤ)).hom.app (DTP.obj X) ≫
        (D(a).map (TP.hom.app X) ≫ (mapDerivedCategorySquareIso δ₀).hom.app X ≫
          TW.inv.app (D(a).obj X) ≫ DTW.map (ι.inv.app X))⟦(2 : ℤ)⟧') =
      β.hom.app ((DTP.obj X)⟦(2 : ℤ)⟧) ≫
        D(al).map ((D(ΦP).commShiftIso (2 : ℤ)).hom.app (DTP.obj X) ≫
          (D(ΦP).map (TP.hom.app X) ≫ (mapDerivedCategorySquareIso iP).hom.app X)⟦(2 : ℤ)⟧') ≫
        ((D(al).commShiftIso (2 : ℤ)).hom.app (D(twP).obj (D(ΦP).obj X)) ≫
          ((mapDerivedCategorySquareIso τ₀).hom.app (D(ΦP).obj X))⟦(2 : ℤ)⟧') ≫
        (D(twW).map (β.inv.app X))⟦(2 : ℤ)⟧' ≫
        ((mapDerivedCategorySquareIso iW).inv.app (La.obj X) ≫
          D(ΦW).map (TW.inv.app (La.obj X)))⟦(2 : ℤ)⟧' ≫
        (D(ΦW).commShiftIso (2 : ℤ)).inv.app (DTW.obj (La.obj X)) := by
  have hβi : β.inv.app X =
      (mapDerivedCategorySquareIso β₀).inv.app X ≫ D(ΦW).map (ι.inv.app X) := by
    rw [← cancel_epi (β.hom.app X), Iso.hom_inv_id_app, hβ, Category.assoc,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
    rfl
  have := commShift_mapDerivedCategorySquareIso_hom a ΦW ΦP al β₀
  have hc := NatTrans.shift_app_comm (mapDerivedCategorySquareIso β₀).hom (2 : ℤ) (DTP.obj X)
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at hc
  have hG := map_mapDerivedCategorySquareIso_hom_app_comp_twistPullbackTermwise δ₀ β₀ iP iW τ₀
    hU X
  have hG' : D(ΦW).map ((mapDerivedCategorySquareIso δ₀).hom.app X) =
      (mapDerivedCategorySquareIso β₀).hom.app (D(tP).obj X) ≫
        D(al).map ((mapDerivedCategorySquareIso iP).hom.app X) ≫
        (mapDerivedCategorySquareIso τ₀).hom.app (D(ΦP).obj X) ≫
        D(twW).map ((mapDerivedCategorySquareIso β₀).inv.app X) ≫
        (mapDerivedCategorySquareIso iW).inv.app (D(a).obj X) := by
    rw [← reassoc_of% hG, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have n1 : (mapDerivedCategorySquareIso β₀).hom.app (DTP.obj X) ≫
      D(al).map (D(ΦP).map (TP.hom.app X)) =
      D(ΦW).map (D(a).map (TP.hom.app X)) ≫
        (mapDerivedCategorySquareIso β₀).hom.app (D(tP).obj X) :=
    ((mapDerivedCategorySquareIso β₀).hom.naturality (TP.hom.app X)).symm
  have n2 : D(twW).map (D(ΦW).map (ι.inv.app X)) ≫
      (mapDerivedCategorySquareIso iW).inv.app (La.obj X) =
      (mapDerivedCategorySquareIso iW).inv.app (D(a).obj X) ≫
        D(ΦW).map (D(tW).map (ι.inv.app X)) :=
    (mapDerivedCategorySquareIso iW).inv.naturality (ι.inv.app X)
  have n3 : D(tW).map (ι.inv.app X) ≫ TW.inv.app (La.obj X) =
      TW.inv.app (D(a).obj X) ≫ DTW.map (ι.inv.app X) :=
    TW.inv.naturality (ι.inv.app X)
  have hT : D(ΦW).map (D(a).map (TP.hom.app X) ≫ (mapDerivedCategorySquareIso δ₀).hom.app X ≫
      TW.inv.app (D(a).obj X) ≫ DTW.map (ι.inv.app X)) =
      (mapDerivedCategorySquareIso β₀).hom.app (DTP.obj X) ≫
        D(al).map (D(ΦP).map (TP.hom.app X) ≫ (mapDerivedCategorySquareIso iP).hom.app X) ≫
        (mapDerivedCategorySquareIso τ₀).hom.app (D(ΦP).obj X) ≫
        D(twW).map ((mapDerivedCategorySquareIso β₀).inv.app X ≫ D(ΦW).map (ι.inv.app X)) ≫
        (mapDerivedCategorySquareIso iW).inv.app (La.obj X) ≫
        D(ΦW).map (TW.inv.app (La.obj X)) := by
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% n1, reassoc_of% n2, ← Functor.map_comp D(ΦW) (D(tW).map _), n3, hG']
    simp only [Functor.map_comp, Category.assoc]
  rw [hβ, hβi]
  simp only [Functor.map_comp D(ΦW), Category.assoc]
  refine congrArg (D(ΦW).map (ι.hom.app _) ≫ ·) ?_
  have n4 : D(al).map ((D(ΦP).map (TP.hom.app X) ≫
      (mapDerivedCategorySquareIso iP).hom.app X)⟦(2 : ℤ)⟧') ≫
      (D(al).commShiftIso (2 : ℤ)).hom.app (D(twP).obj (D(ΦP).obj X)) =
      (D(al).commShiftIso (2 : ℤ)).hom.app (D(ΦP).obj (DTP.obj X)) ≫
        (D(al).map (D(ΦP).map (TP.hom.app X) ≫
          (mapDerivedCategorySquareIso iP).hom.app X))⟦(2 : ℤ)⟧' :=
    (D(al).commShiftIso (2 : ℤ)).hom.naturality _
  rw [← cancel_mono ((D(ΦW).commShiftIso (2 : ℤ)).hom.app (DTW.obj (La.obj X)))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Functor.commShiftIso_hom_naturality,
    Functor.map_comp D(al)]
  rw [reassoc_of% n4, ← reassoc_of% hc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  simp only [hT, Functor.map_comp, Category.assoc]
  erw [Category.comp_id]

end TwistPullbackTermwise

end CategoryTheory.Functor
