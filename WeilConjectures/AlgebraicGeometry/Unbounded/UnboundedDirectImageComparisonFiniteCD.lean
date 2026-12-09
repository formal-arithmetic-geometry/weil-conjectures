/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Unbounded.UnboundedDirectImageComparisonMap
public import WeilConjectures.AlgebraicGeometry.UnboundedDirectImageBoundedBelow
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerStarCoproducts

/-!
# Unbounded comparison of direct images along morphisms of finite cohomological dimension

Let `A` be a finite ring and `g : X ⟶ Y` a quasi-compact quasi-separated morphism whose étale
direct image has finite cohomological dimension. Then the pro-étale direct image `Rg_*` has finite
amplitude on complexes with cohomology sheaves of étale origin, and the comparison map
`ν_Y^* Rg_* K ⟶ Rg_* ν_X^* K` is an isomorphism for every unbounded complex `K` of étale sheaves.

## Implementation details

These are the arguments of
`AlgebraicGeometry.ProEtale.exists_isLE_rightDerivedLowerStar_of_etaleOriginHomology` and
`AlgebraicGeometry.ProEtale.isIso_unboundedDirectImageComparisonMap`, which only use the finite
cohomological dimension of `g`; no finiteness hypothesis over a base field is needed.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme _root_.DerivedCategory.TStructure

variable (A : Type (u + 1)) [CommRing A]

/-- On complexes with cohomology sheaves of étale origin, the pro-étale direct image along a
quasi-compact quasi-separated morphism of finite étale cohomological dimension has finite
amplitude. -/
theorem exists_isLE_rightDerivedLowerStar_of_hasFiniteCohomologicalDimensionMorphism
    {Z Y : Scheme.{u}} (p : Z ⟶ Y) [QuasiCompact p] [QuasiSeparated p]
    (hp : Etale.HasFiniteCohomologicalDimensionMorphism A p) :
    ∃ e : ℤ, ∀ (K : _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology Z)
        (ModuleCat.{u + 1} A))) (b : ℤ), DerivedCategory.etaleOriginHomology A Z K → K.IsLE b →
      ((ProEtale.lowerStar (ModuleCat.{u + 1} A) p).rightDerivedFunctor.obj K).IsLE (b + e) := by
  obtain ⟨d, hd⟩ := hp
  have hcd : ∀ (F : Sheaf _ (ModuleCat.{u + 1} A)) (q : ℕ), d.toNat < q →
      IsZero (((Etale.lowerStar (ModuleCat.{u + 1} A) p).rightDerived q).obj F) := fun F q hq ↦
    Functor.isZero_rightDerived_of_isZero_homology _ F q (hd F q (by lia))
  have hbdd (T : _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} A)))
      (b : ℤ) (hT : DerivedCategory.etaleOriginHomology A Z T) (hTb : t.bounded T)
      (hTle : T.IsLE b) :
      ((ProEtale.lowerStar (ModuleCat.{u + 1} A) p).rightDerivedFunctor.obj T).IsLE
        (b + d.toNat) := by
    obtain ⟨G, hG, ⟨e⟩⟩ := DerivedCategory.plusEtaleOrigin_of_etaleOriginHomology A Z hT hTb
    have : G.IsLE b := isLE_of_isLE_mapDerivedCategory_comparisonUpperStar
      (t.isLE_of_iso e.symm b)
    have := Functor.isLE_rightDerivedFunctor_obj _ d.toNat hcd G b
    have : ((DerivedCategory.Plus.ι ⋙
        (Etale.lowerStar (ModuleCat.{u + 1} A) p).rightDerivedFunctor ⋙
          D(ν^*(Y)[ModuleCat.{u + 1} A])).obj ⟨G, hG⟩).IsLE (b + d.toNat) :=
      (ν^*(Y)[ModuleCat.{u + 1} A]).isLE_mapDerivedCategory_obj
        ((Etale.lowerStar (ModuleCat.{u + 1} A) p).rightDerivedFunctor.obj G) (b + d.toNat)
    exact t.isLE_of_iso (((rightDerivedLowerStarComparisonIso _ p).app ⟨G, hG⟩).symm ≪≫
      (ProEtale.lowerStar (ModuleCat.{u + 1} A) p).rightDerivedFunctor.mapIso e) _
  have := CountableAB4Star.ofShape (C := Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} A)) ℕ
  have := CountableAB4Star.ofShape (C := Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} A)) ℕ
  have := (mapDerivedUpperStarLowerStarAdjunction A p).rightAdjoint_preservesLimits
  refine ⟨d.toNat + 1, fun K b hK hKb ↦ ?_⟩
  have := _root_.DerivedCategory.isLE_obj_of_forall_isLE_obj_truncGE
    (ProEtale.lowerStar (ModuleCat.{u + 1} A) p).rightDerivedFunctor K (b + d.toNat) fun n ↦
      hbdd _ b (_root_.DerivedCategory.homologyProperty_truncGE hK _)
        ⟨⟨-(n : ℤ), inferInstance⟩, ⟨b, inferInstance⟩⟩ inferInstance
  rwa [← add_assoc]

/-- **Unbounded comparison of direct images along a morphism of finite cohomological dimension**:
let `A` be a finite ring and `g : X ⟶ Y` a quasi-compact quasi-separated morphism whose étale
direct image has finite cohomological dimension. For every `K ∈ D(X_ét, A)`, the comparison map
`ν_Y^* Rg_* K ⟶ Rg_* ν_X^* K` (`AlgebraicGeometry.ProEtale.unboundedDirectImageComparisonMap`)
is an isomorphism. -/
theorem isIso_unboundedDirectImageComparisonMap_of_hasFiniteCohomologicalDimensionMorphism
    [Finite A] {X Y : Scheme.{u}} (g : X ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
    (hg : Etale.HasFiniteCohomologicalDimensionMorphism A g)
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A))) :
    IsIso (unboundedDirectImageComparisonMap A g K) := by
  let C := Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)
  let D := Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} A)
  let FY := (comparisonUpperStar (ModuleCat.{u + 1} A) Y).mapDerivedCategory
  let FX := (comparisonUpperStar (ModuleCat.{u + 1} A) X).mapDerivedCategory
  let R := (Etale.lowerStar (ModuleCat.{u + 1} A) g).rightDerivedFunctor
  let S := (ProEtale.lowerStar (ModuleCat.{u + 1} A) g).rightDerivedFunctor
  obtain ⟨e, he⟩ := exists_isLE_rightDerivedLowerStar_of_hasFiniteCohomologicalDimensionMorphism
    A g hg
  obtain ⟨d, hd⟩ := hg
  have hcd : ∀ (F : C) (q : ℕ), d.toNat < q →
      IsZero (((Etale.lowerStar (ModuleCat.{u + 1} A) g).rightDerived q).obj F) :=
    fun F q hq ↦ Functor.isZero_rightDerived_of_isZero_homology _ F q (hd F q (by lia))
  rw [_root_.DerivedCategory.isIso_iff]
  intro m
  let N : ℤ := m - d.toNat - e.toNat - 2
  let t := _root_.DerivedCategory.TStructure.t (C := C)
  let J := (t.truncLT N).obj K
  let T := (t.truncGE N).obj K
  let f : K ⟶ T := (t.truncGEπ N).app K
  have : J.IsLE (N - 1) := t.isLE_truncLT_obj K N (N - 1) (by omega)
  have : T.IsGE N := inferInstanceAs (t.IsGE ((t.truncGE N).obj K) N)
  have hRJ : (FY.obj (R.obj J)).IsLE (N - 1 + d.toNat) := by
    have := Functor.isLE_rightDerivedFunctor_obj _ d.toNat hcd J (N - 1)
    exact (comparisonUpperStar (ModuleCat.{u + 1} A) Y).isLE_mapDerivedCategory_obj _ _
  have hSJ : (S.obj (FX.obj J)).IsLE (N - 1 + e) :=
    he _ (N - 1) (DerivedCategory.etaleOriginHomology_mapDerivedCategory_obj J)
      ((comparisonUpperStar (ModuleCat.{u + 1} A) X).isLE_mapDerivedCategory_obj J (N - 1))
  have hleft : IsIso ((_root_.DerivedCategory.homologyFunctor D m).map (FY.map (R.map f))) := by
    have htri := FY.map_distinguished _ (R.map_distinguished _ (t.triangleLTGE_distinguished N K))
    exact _root_.DerivedCategory.isIso_homologyMap_mor₂ _ htri m (m + 1) rfl
      (_root_.DerivedCategory.isZero_of_isLE _ (N - 1 + d.toNat) m (by omega) (hX := hRJ))
      (_root_.DerivedCategory.isZero_of_isLE _ (N - 1 + d.toNat) (m + 1) (by omega) (hX := hRJ))
  have hright : IsIso ((_root_.DerivedCategory.homologyFunctor D m).map (S.map (FX.map f))) := by
    have htri := S.map_distinguished _ (FX.map_distinguished _ (t.triangleLTGE_distinguished N K))
    exact _root_.DerivedCategory.isIso_homologyMap_mor₂ _ htri m (m + 1) rfl
      (_root_.DerivedCategory.isZero_of_isLE _ (N - 1 + e) m (by omega) (hX := hSJ))
      (_root_.DerivedCategory.isZero_of_isLE _ (N - 1 + e) (m + 1) (by omega) (hX := hSJ))
  have hT : IsIso (unboundedDirectImageComparisonMap A g T) :=
    unboundedDirectImageComparison_boundedBelow A g T N
  have hw := congrArg (_root_.DerivedCategory.homologyFunctor D m).map
    (unboundedDirectImageComparisonMap_naturality A g f)
  simp only [Functor.map_comp] at hw
  have hh : IsIso ((_root_.DerivedCategory.homologyFunctor D m).map
      (unboundedDirectImageComparisonMap A g K) ≫
        (_root_.DerivedCategory.homologyFunctor D m).map (S.map (FX.map f))) := by
    rw [← hw]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((_root_.DerivedCategory.homologyFunctor D m).map (S.map (FX.map f)))

end AlgebraicGeometry.ProEtale
