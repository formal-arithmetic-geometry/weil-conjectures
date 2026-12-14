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
# Extension of scalars of the unit of `f^* ⊣ Rf_*`

Let `F ⊣ G` and `F' ⊣ G'` be adjunctions related by functors `T₁`, `T₂`, with comparisons
`c_F : F ⋙ T₂ ≅ T₁ ⋙ F'` and `c_G : G ⋙ T₁ ⟶ T₂ ⋙ G'`, the latter being the mate of `c_F⁻¹`. Then
`G'(c_F(M)) ∘ c_G(F M) ∘ T₁(η_M) = η'_{T₁ M}` (`CategoryTheory.unit_mateEquiv`,
`CategoryTheory.NatTrans.SquareCompatible.unit`). For `F = Lf^*`, `G = Rf_*` and `T₁`, `T₂` the
extensions of scalars along a coefficient change `Λ ⟶ Λ'`:

* `ProEtale.CondensedRing.map_derivedUpperStarLowerStarAdjunction_unit_app`: on unbounded
  derived categories, for any coefficient change, with the comparison
  `ProEtale.CondensedRing.derivedUpperStarExtendScalarsPushHom` (not assumed invertible);
* `ProEtale.CondensedRing.BoundedConstructibleCoefficientChange.map_unit_app`: on bounded
  constructible complexes, for a proper morphism and any coefficient change of the bounded
  constructible six functors (in particular `𝒪_E ⟶ E` and `E ⟶ ℚ̄_ℓ`);
* `ProEtale.CondensedRing.boundedConstructibleExtendScalars_map_unit_app`: on bounded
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

/-- **Extension of scalars of the unit of `Lf^* ⊣ Rf_*`**: for any coefficient change
`a : Λ ⟶ Λ'`, with `c_F` the comparison for `Lf^*` and `c_G` the one for `Rf_*`, the mate of
`c_F⁻¹`, one has `Rf_*(c_F(M)) ∘ c_G(Lf^* M) ∘ T(η_M) = η'_{T M}`. -/
theorem map_derivedUpperStarLowerStarAdjunction_unit_app
    (M : DerivedCategory (Mod (Sheaf (ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    L(Mod.extendScalars (coefficientMap a Y)).map
        ((derivedUpperStarLowerStarAdjunction Λ f).unit.app M) ≫
      (derivedUpperStarExtendScalarsPushHom a f).app (L((f)^*⟦Λ⟧).obj M) ≫
        R((f)_*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsIso a f).hom.app M) =
      (derivedUpperStarLowerStarAdjunction Λ' f).unit.app
        (L(Mod.extendScalars (coefficientMap a Y)).obj M) := by
  rw [derivedUpperStarExtendScalarsPushHom, ← Category.assoc, unit_mateEquiv]
  simp [← Functor.map_comp]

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

/-- **Extension of scalars of the unit of `Lp^* ⊣ Rp_*`** on bounded constructible complexes,
for a coefficient change of the bounded constructible six functors and a proper `p`:
`Rp_*((Pull)_M) ∘ (Push)_{Lp^* M} ∘ T(η_M) = η'_{T M}`. -/
theorem BoundedConstructibleCoefficientChange.map_unit_app
    (C : BoundedConstructibleCoefficientChange Λ Λ' ℓ P P' T pull) (p : Z ⟶ Y) [IsProper p.left]
    (M : Dᵇc(Y.left)⟦Λ⟧) :
    (T Y).map ((P.adj p).unit.app M) ≫
        (C.push p).hom.app ((boundedConstructibleUpperStar Λ ℓ p).obj M) ≫
        (P'.lowerStar p).map ((pull p).hom.app M) =
      (P'.adj p).unit.app ((T Y).obj M) := by
  simpa using NatTrans.SquareCompatible.unit (C.isMateSquare_pull_push p) M

end BoundedConstructible

section Integral

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ) {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] {Z Y : Over (Spec (.of k))}
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- **Extension of scalars of the unit of `Lg^* ⊣ Rg_*`** on bounded constructible complexes,
for `𝒪_E ⟶ E` and any morphism `g` of separated `k`-schemes of finite type:
`Rg_*(c_F(M)) ∘ c_G(Lg^* M) ∘ T(η_M) = η'_{T M}`, where `c_F` is the comparison for `Lg^*` and
`c_G` the one for `Rg_*`, the mate of `c_F⁻¹`. -/
theorem boundedConstructibleExtendScalars_map_unit_app (g : Z ⟶ Y)
    (M : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalars Y.left ℓ E).map
        ((PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E.val g).unit.app
          M) ≫
      (boundedConstructibleLowerStarExtendScalarsIso ℓ E g).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ g).obj M) ≫
        (ContinuousMapRingObj.boundedConstructibleLowerStar ℓ E g).map
          ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app M) =
      (ContinuousMapRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E g).unit.app
        ((boundedConstructibleExtendScalars Y.left ℓ E).obj M) := by
  have h :
      (PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E.val g).IsMateSquare
      (ContinuousMapRingObj.boundedConstructibleUpperStarLowerStarAdjunction ℓ E g)
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E g)
      (boundedConstructibleLowerStarExtendScalarsIso ℓ E g) := by
    rw [Adjunction.isMateSquare_iff]
    rfl
  simpa using NatTrans.SquareCompatible.unit h M

end Integral

end AlgebraicGeometry.ProEtale.CondensedRing
