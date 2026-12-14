/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.Discriminant

/-!
# An explicit family of local discriminant ideals

## References

* Stacks Project, Tag 0BVH, construction before Lemma 49.3.1
-/

@[expose] public section

universe u
open CategoryTheory
namespace AlgebraicGeometry.Scheme

/-- Sections belonging to every discriminant ideal on every free affine subchart.

This is an intersection of inverse-image ideals, with no chosen local bases. The
construction makes sense before its restriction and local-value properties are proved. -/
noncomputable def traceDiscriminantSectionIdeal {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.affineOpens) : Ideal Γ(Y, U.val) :=
  ⨅ (V : Y.affineOpens) (h : V.val ≤ U.val),
    letI := (f.app V.val).hom.toAlgebra
    ⨅ (n : ℕ) (b : Module.Basis (Fin n) Γ(Y, V.val) Γ(X, f ⁻¹ᵁ V.val)),
      (Ideal.span {Algebra.discr Γ(Y, V.val) b}).comap
        (Y.presheaf.map (homOfLE h).op).hom

end AlgebraicGeometry.Scheme
