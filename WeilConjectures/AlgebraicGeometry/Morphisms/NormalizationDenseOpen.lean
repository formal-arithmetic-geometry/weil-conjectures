/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization

import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import WeilConjectures.AlgebraicGeometry.Morphisms.NormalDenseOpenIntegralSection

/-!
# Relative normalization in a dense open of a normal scheme

## References

* Stacks Project, Tags 0357 (normal components), 035I (relative normalization), and 0AB1 (integral
  birational maps to normal schemes)
-/

@[expose] public section

universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme

/-- A locally Noetherian normal scheme is its own relative normalization in a dense open. -/
theorem isIso_fromNormalization_denseOpen
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hnormal : ∀ z : X, IsDomain (X.presheaf.stalk z) ∧
      IsIntegrallyClosed (X.presheaf.stalk z))
    (V : X.Opens) (hV : Dense (V : Set X)) :
    IsIso V.ι.fromNormalization := by
  have (z : X) : IsDomain (X.presheaf.stalk z) := (hnormal z).1
  have (z : X) : _root_.IsReduced (X.presheaf.stalk z) := inferInstance
  have : IsReduced X := isReduced_of_isReduced_stalk X
  have : IsDominant V.ι := by
    rw [isDominant_iff, DenseRange, Opens.range_ι]
    exact hV
  have := IsSchemeTheoreticallyDominant.of_isDominant V.ι
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme)
      (fun U : X.affineOpens ↦ U.val) (iSup_affineOpens_eq_top X)]
  intro U
  change IsIso (V.ι.fromNormalization ∣_ U.val)
  refine (isIso_morphismRestrict_iff_isIso_app V.ι.fromNormalization U.property).mpr ?_
  let := (V.ι.app U.val).hom.toAlgebra
  rw [Hom.fromNormalization_app V.ι U.property]
  have hbij : Function.Bijective
      (algebraMap Γ(X, U.val) (integralClosure Γ(X, U.val) Γ(V, V.ι ⁻¹ᵁ U.val))) := by
    refine ⟨fun a b hab ↦ V.ι.app_injective U.val (congrArg Subtype.val hab), ?_⟩
    intro s
    obtain ⟨t, ht⟩ := exists_integral_section_denseOpen hnormal V hV U.val U.property s.val
        s.property
    exact ⟨t, Subtype.ext ht⟩
  have : IsIso (CommRingCat.ofHom (algebraMap Γ(X, U.val)
      (integralClosure Γ(X, U.val) Γ(V, V.ι ⁻¹ᵁ U.val)))) :=
    (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
  infer_instance

end AlgebraicGeometry.Scheme
