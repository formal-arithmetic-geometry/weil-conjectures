/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.EtaleHigherDirectImageGaDefs
public import WeilConjectures.AlgebraicGeometry.Proper.Smooth.EtaleHigherDirectImageGaAction
public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import Mathlib.Algebra.Category.Grp.Ulift
import WeilConjectures.AlgebraicGeometry.Sites.GaZariskiComparison

/-!
# Raw étale cohomology of `𝔾ₐ` and Zariski cohomology of `𝒪`

On the affine étale site of `S`, the raw presheaf `U ↦ Hᵠ(U ×_S X, 𝔾ₐ)` is isomorphic to the
presheaf `U ↦ Hᵠ(U ×_S X, 𝒪)` of Zariski cohomology, linearly over `Γ(U, 𝒪)` (Stacks, Tag 03DW).
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

namespace Etale

open Scheme

set_option backward.isDefEq.respectTransparency.types false in
/-- **Raw étale cohomology of `𝔾ₐ` is Zariski cohomology of `𝒪`.** For a morphism
`f : X ⟶ S`, the raw presheaf `U ↦ Hᵠ(U ×_S X, 𝔾ₐ)` on the affine étale site of `S` is
isomorphic to the universe lift of the presheaf `U ↦ Hᵠ(U ×_S X, 𝒪)` of Zariski cohomology of
the structure sheaf, by a morphism `ψ` sending the action `higherDirectImageGaSMul` of
`a ∈ Γ(U, 𝒪)` to multiplication by its pullback to `U ×_S X`. -/
theorem exists_higherDirectImageRawPresheaf_gaSheaf_unitCohomology_comparison
    {X S : Scheme.{u}} (f : X ⟶ S) (q : ℕ) :
    ∃ ψ : (AffineEtale.Spec S).op ⋙ (higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf ⟶
        (affineEtalePullback f).op ⋙ Modules.unitCohomologyFunctor q ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u},
      (∀ V : S.AffineEtale, Function.Bijective (ψ.app (op V))) ∧
      ∀ (V : S.AffineEtale) (a : Γ(((AffineEtale.Spec S).obj V).left, ⊤))
        (x : ((higherDirectImageRawPresheafFunctor f q).obj X.gaSheaf).obj
          (op ((AffineEtale.Spec S).obj V))),
        (ψ.app (op V) (higherDirectImageGaSMul f ((AffineEtale.Spec S).obj V) q a x)).down =
          (Limits.pullback.fst ((AffineEtale.Spec S).obj V).hom f).appTop a •
            (show Modules.H (X := Limits.pullback ((AffineEtale.Spec S).obj V).hom f)
              (SheafOfModules.unit _) q from (ψ.app (op V) x).down) := by
  sorry


end Etale

end AlgebraicGeometry
