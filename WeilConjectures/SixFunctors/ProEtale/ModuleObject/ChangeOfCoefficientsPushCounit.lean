/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangeIntegral
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangePadicAlgClData
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullCube

/-!
# Extension of scalars of the counit of `f^* ⊣ Rf_*`

Let `F ⊣ G` and `F' ⊣ G'` be adjunctions related by functors `T₁`, `T₂`, with comparisons
`c_F : F ⋙ T₂ ≅ T₁ ⋙ F'` and `c_G : G ⋙ T₁ ⟶ T₂ ⋙ G'`, the latter being the mate of `c_F⁻¹`. Then
`ε'_{T₂ N} ∘ F'(c_G(N)) ∘ c_F(G N) = T₂(ε_N)` (`CategoryTheory.mateEquiv_counit`,
`CategoryTheory.NatTrans.SquareCompatible.counit`). For `F = Lf^*`, `G = Rf_*` and `T₁`, `T₂` the
extensions of scalars along a coefficient change `Λ ⟶ Λ'`:

* `ProEtale.CondensedRing.map_derivedUpperStarLowerStarAdjunction_counit_app`: on unbounded
  derived categories, for any coefficient change, with the comparison
  `ProEtale.CondensedRing.derivedUpperStarExtendScalarsPushHom` (not assumed invertible);
* `ProEtale.CondensedRing.BoundedConstructibleCoefficientChange.map_counit_app`: on bounded
  constructible complexes, for a proper morphism and any coefficient change of the bounded
  constructible six functors (in particular `𝒪_E ⟶ E` and `E ⟶ ℚ̄_ℓ`);
* `ProEtale.CondensedRing.boundedConstructibleExtendScalars_map_counit_app`: on bounded
  constructible complexes, for `𝒪_E ⟶ E` and any morphism of separated schemes of finite type.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

section Unbounded

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Extension of scalars of the counit of `Lf^* ⊣ Rf_*`**: for any coefficient change
`a : Λ ⟶ Λ'`, with `c_F` the comparison for `Lf^*` and `c_G` the one for `Rf_*`, the mate of
`c_F⁻¹`, one has `T(ε_N) = ε'_{T N} ∘ Lf^*(c_G(N)) ∘ c_F(Rf_* N)`. -/
theorem map_derivedUpperStarLowerStarAdjunction_counit_app
    (N : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    L(Mod.extendScalars (coefficientMap a X)).map
        ((derivedUpperStarLowerStarAdjunction Λ f).counit.app N) =
      (derivedUpperStarExtendScalarsIso a f).hom.app (R((f)_*⟦Λ⟧).obj N) ≫
        L((f)^*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsPushHom a f).app N) ≫
        (derivedUpperStarLowerStarAdjunction Λ' f).counit.app
          (L(Mod.extendScalars (coefficientMap a X)).obj N) := by
  rw [derivedUpperStarExtendScalarsPushHom, mateEquiv_counit]
  simp

end Unbounded

section BoundedConstructible

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} {ℓ : ℕ} [Fact ℓ.Prime]
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] {P : BoundedConstructiblePushforwardData Λ ℓ k}
  {P' : BoundedConstructiblePushforwardData Λ' ℓ k}
  {T : ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom], Dᵇc(X.left)⟦Λ⟧ ⥤ Dᵇc(X.left)⟦Λ'⟧}
  {pull : ∀ {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y),
    boundedConstructibleUpperStar Λ ℓ f ⋙ T X ≅ T Y ⋙ boundedConstructibleUpperStar Λ' ℓ f}
  {Z Y : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- **Extension of scalars of the counit of `Lp^* ⊣ Rp_*`** on bounded constructible complexes,
for a coefficient change of the bounded constructible six functors and a proper `p`:
`T(ε_N) = ε'_{T N} ∘ Lp^*((Push)_N) ∘ (Pull)_{Rp_* N}`. -/
theorem BoundedConstructibleCoefficientChange.map_counit_app
    (C : BoundedConstructibleCoefficientChange Λ Λ' ℓ P P' T pull) (p : Z ⟶ Y) [IsProper p.left]
    (N : Dᵇc(Z.left)⟦Λ⟧) :
    (T Z).map ((P.adj p).counit.app N) =
      (pull p).hom.app ((P.lowerStar p).obj N) ≫
        (boundedConstructibleUpperStar Λ' ℓ p).map ((C.push p).hom.app N) ≫
        (P'.adj p).counit.app ((T Z).obj N) := by
  simpa using NatTrans.SquareCompatible.counit (C.isMateSquare_pull_push p) N

end BoundedConstructible

section Integral

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ) {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] {Z Y : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- **Extension of scalars of the counit of `Lg^* ⊣ Rg_*`** on bounded constructible complexes,
for `𝒪_E ⟶ E` and any morphism `g` of separated `k`-schemes of finite type:
`T(ε_N) = ε'_{T N} ∘ Lg^*(c_G(N)) ∘ c_F(Rg_* N)`, where `c_F` is the comparison for `Lg^*` and
`c_G` the one for `Rg_*`, the mate of `c_F⁻¹`. -/
theorem boundedConstructibleExtendScalars_map_counit_app (g : Z ⟶ Y)
    (N : Dᵇc(Z.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars Z.left ℓ E).map
        ((PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E.val
            g).counit.app
          N) =
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app
          ((PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val g).obj N) ≫
        (boundedConstructibleUpperStar (Profinite.continuousMapRingObj E.val) ℓ g).map
          ((boundedConstructibleLowerStarExtendScalarsIso ℓ E g).hom.app N) ≫
        (ContinuousMapRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E g).counit.app
          ((boundedConstructibleExtendScalars Z.left ℓ E).obj N) := by
  have h :
      (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E.val g).IsMateSquare
      (ContinuousMapRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E g)
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E g)
      (boundedConstructibleLowerStarExtendScalarsIso ℓ E g) := by
    rw [Adjunction.isMateSquare_iff]
    rfl
  simpa using NatTrans.SquareCompatible.counit h N

end Integral

end AlgebraicGeometry.ProEtale.CondensedRing
