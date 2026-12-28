/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.WeilSheaf.Native.Open.NativeOpenTensorNormalizedRestrictionDescent
public import WeilConjectures.WeilSheaf.Native.NativePullSheafTensor
public import WeilConjectures.WeilSheaf.Native.Open.NativeOpenTensorCanonicalData
public import WeilConjectures.WeilSheaf.UpperStarLowerStarAdjunction

/-!
# The pullback–tensor comparison on total complexes

For a morphism `g : Z ⟶ Y` of `k₀`-schemes we construct the comparison
`g^*(M ⊗ N) ≅ g^* M ⊗ g^* N` of pro-étale Weil sheaves and its totalization on cochain complexes:

- `nativePullSheafTensor g`: the sheaf-level comparison, whose underlying map of `ℓ`-adic
  sheaves is `ProEtale.adicUpperStarTensorLeftIso`;
- `nativePullTotalTensor g`: its totalization on cochain complexes, with summand formula
  `nativePullTotalTensor_summands`.

The derived comparison is `AlgebraicGeometry.ProEtaleWeilSheaf.nativePullTensor`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u a b

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

namespace NativeRestrictionDescentProof

/-- The summand formula for a total restriction comparison `t` along `R`: on the summand
`R(P^p ⊗ T^q)` of `R Tot(P ⊗ T)` in degree `n = p + q`, the comparison `t` is the sheaf
comparison `r` followed by the summand insertion `iA`. -/
def RestrictionTotalSummands {A B : Type a} [Category.{b} A] [Category.{b} B]
    [Preadditive A] [Preadditive B] (R : B ⥤ A) [R.Additive] (SA : A × A ⥤ A) (SB : B × B ⥤ B)
    (TA : CochainComplex A ℤ ⥤ CochainComplex A ℤ ⥤ CochainComplex A ℤ)
    (TB : CochainComplex B ℤ ⥤ CochainComplex B ℤ ⥤ CochainComplex B ℤ)
    (iA : ∀ P T (p q n : ℤ), p + q = n → (SA.obj (P.X p, T.X q) ⟶ ((TA.obj P).obj T).X n))
    (iB : ∀ P T (p q n : ℤ), p + q = n → (SB.obj (P.X p, T.X q) ⟶ ((TB.obj P).obj T).X n))
    (r : SB ⋙ R ≅ R.prod R ⋙ SA)
    (t : Functor.uncurry.obj TB ⋙ R.mapHomologicalComplex (.up ℤ) ≅
      (R.mapHomologicalComplex (.up ℤ)).prod (R.mapHomologicalComplex (.up ℤ)) ⋙
        Functor.uncurry.obj TA) : Prop :=
  ∀ P T (p q n : ℤ) (h : p + q = n),
    R.map (iB P T p q n h) ≫ (t.app (P, T)).hom.f n =
      (r.app (P.X p, T.X q)).hom ≫
        iA ((R.mapHomologicalComplex (.up ℤ)).obj P) ((R.mapHomologicalComplex (.up ℤ)).obj T)
          p q n h

/-- A sheaf restriction/tensor comparison totalizes with the prescribed summands, for sheaf
tensors, total tensors and insertions equal to the canonical ones (Stacks 012Z).
Proof: this repackages `restriction_total_with_insertions`. -/
theorem exists_restrictionTotalSummands
    {A B : Type a} [Category.{b} A] [Category.{b} B]
    [Abelian A] [Abelian B] [HasCountableCoproducts A] [HasCountableCoproducts B]
    (R : B ⥤ A) [R.Additive] [PreservesColimitsOfSize.{0, 0} R]
    (F : A ⥤ A ⥤ A) (G : B ⥤ B ⥤ B)
    [F.PreservesZeroMorphisms] [∀ M, (F.obj M).PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] [∀ M, (G.obj M).PreservesZeroMorphisms]
    (SA : A × A ⥤ A) (SB : B × B ⥤ B)
    (TA : CochainComplex A ℤ ⥤ CochainComplex A ℤ ⥤ CochainComplex A ℤ)
    (TB : CochainComplex B ℤ ⥤ CochainComplex B ℤ ⥤ CochainComplex B ℤ)
    (iA : ∀ P T (p q n : ℤ), p + q = n → (SA.obj (P.X p, T.X q) ⟶ ((TA.obj P).obj T).X n))
    (iB : ∀ P T (p q n : ℤ), p + q = n → (SB.obj (P.X p, T.X q) ⟶ ((TB.obj P).obj T).X n))
    (hSA : SA = Functor.uncurry.obj F) (hSB : SB = Functor.uncurry.obj G)
    (hTA : TA = F.map₂CochainComplex) (hTB : TB = G.map₂CochainComplex)
    (hiA : HEq iA (fun (P T : CochainComplex A ℤ) p q n h ↦
      HomologicalComplex.ιMapBifunctor P T F (.up ℤ) p q n h))
    (hiB : HEq iB (fun (P T : CochainComplex B ℤ) p q n h ↦
      HomologicalComplex.ιMapBifunctor P T G (.up ℤ) p q n h))
    (r : SB ⋙ R ≅ R.prod R ⋙ SA) :
    ∃ t, RestrictionTotalSummands R SA SB TA TB iA iB r t := by
  subst hSA hSB
  exact restriction_total_with_insertions R F G TA TB iA iB hTA hTB hiA hiB r

end NativeRestrictionDescentProof

namespace AlgebraicGeometry.ProEtaleWeilSheaf

variable (k₀ : Type u) [Field k₀] [Finite k₀] (l : ℕ) [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)]
  {Z Y : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k₀))]
  [Y.Over (Spec (CommRingCat.of k₀))] (g : Z ⟶ Y) [g.IsOver (Spec (CommRingCat.of k₀))]


attribute [local irreducible] upperStar nativeTensorTotal nativeOpenTensorInsertion

/-- The balanced sheaf comparison `g^*(M ⊗ N) ≅ g^* M ⊗ g^* N` of pro-étale Weil sheaves,
chosen from `native_pull_sheaf_tensor`; its underlying map is
`ProEtale.adicUpperStarTensorLeftIso` (see `nativePullSheafTensor_hom_app_hom_f`).
Source: Stacks 07A4. -/
def nativePullSheafTensor :
    nativeOpenSheafTensor k₀ l Y ⋙ upperStar k₀ l g ≅
      (upperStar k₀ l g).prod (upperStar k₀ l g) ⋙ nativeOpenSheafTensor k₀ l Z :=
  (native_pull_sheaf_tensor k₀ l g).choose

/-- The underlying map of `ℓ`-adic sheaves of `nativePullSheafTensor` is the canonical
pullback–tensor comparison `ProEtale.adicUpperStarTensorLeftIso`. -/
theorem nativePullSheafTensor_hom_app_hom_f (M N : ProEtaleWeilSheaf k₀ l Y) :
    HEq (((nativePullSheafTensor k₀ l g).hom.app (M, N)).hom.f)
      ((ProEtale.adicUpperStarTensorLeftIso l
        (Scheme.Hom.geometricFiberMap g (comp_over g (Spec (CommRingCat.of k₀))))
          N.carrier).hom.app M.carrier) :=
  (native_pull_sheaf_tensor k₀ l g).choose_spec M N

/-- The totalization of `nativePullSheafTensor` exists, with the prescribed summands
(Stacks 012Z). -/
theorem exists_nativePullTotalTensor :
    ∃ t : Functor.uncurry.obj (nativeTensorTotal k₀ l Y) ⋙
          (upperStar k₀ l g).mapHomologicalComplex (.up ℤ) ≅
        ((upperStar k₀ l g).mapHomologicalComplex (.up ℤ)).prod
            ((upperStar k₀ l g).mapHomologicalComplex (.up ℤ)) ⋙
          Functor.uncurry.obj (nativeTensorTotal k₀ l Z),
      NativeRestrictionDescentProof.RestrictionTotalSummands (upperStar k₀ l g)
        (nativeOpenSheafTensor k₀ l Z) (nativeOpenSheafTensor k₀ l Y)
        (nativeTensorTotal k₀ l Z) (nativeTensorTotal k₀ l Y)
        (nativeOpenTensorInsertion k₀ l Z) (nativeOpenTensorInsertion k₀ l Y)
        (nativePullSheafTensor k₀ l g) t :=
  have : (upperStar k₀ l g).IsLeftAdjoint := (upperStarLowerStarAdjunction k₀ l g).isLeftAdjoint
  NativeRestrictionDescentProof.exists_restrictionTotalSummands (upperStar k₀ l g)
    (nativeTensorBifunctor k₀ l Z).flip (nativeTensorBifunctor k₀ l Y).flip
    (nativeOpenSheafTensor k₀ l Z) (nativeOpenSheafTensor k₀ l Y)
    (nativeTensorTotal k₀ l Z) (nativeTensorTotal k₀ l Y)
    (nativeOpenTensorInsertion k₀ l Z) (nativeOpenTensorInsertion k₀ l Y) rfl rfl
    (native_open_tensor_canonical_data k₀ l Z).2.2.1
    (native_open_tensor_canonical_data k₀ l Y).2.2.1
    (native_open_tensor_canonical_data k₀ l Z).2.2.2
    (native_open_tensor_canonical_data k₀ l Y).2.2.2 (nativePullSheafTensor k₀ l g)

/-- The total complex comparison `g^* Tot(P ⊗ T) ≅ Tot(g^* P ⊗ g^* T)` obtained by
totalizing `nativePullSheafTensor` (Stacks 012Z); see `nativePullTotalTensor_summands`. -/
def nativePullTotalTensor :
    Functor.uncurry.obj (nativeTensorTotal k₀ l Y) ⋙
        (upperStar k₀ l g).mapHomologicalComplex (.up ℤ) ≅
      ((upperStar k₀ l g).mapHomologicalComplex (.up ℤ)).prod
          ((upperStar k₀ l g).mapHomologicalComplex (.up ℤ)) ⋙
        Functor.uncurry.obj (nativeTensorTotal k₀ l Z) :=
  (exists_nativePullTotalTensor k₀ l g).choose

/-- Each summand of `nativePullTotalTensor` is the sheaf comparison `nativePullSheafTensor`
followed by the native summand insertion `nativeOpenTensorInsertion`. -/
theorem nativePullTotalTensor_summands :
    NativeRestrictionDescentProof.RestrictionTotalSummands (upperStar k₀ l g)
      (nativeOpenSheafTensor k₀ l Z) (nativeOpenSheafTensor k₀ l Y)
      (nativeTensorTotal k₀ l Z) (nativeTensorTotal k₀ l Y)
      (nativeOpenTensorInsertion k₀ l Z) (nativeOpenTensorInsertion k₀ l Y)
      (nativePullSheafTensor k₀ l g) (nativePullTotalTensor k₀ l g) :=
  (exists_nativePullTotalTensor k₀ l g).choose_spec

end AlgebraicGeometry.ProEtaleWeilSheaf
