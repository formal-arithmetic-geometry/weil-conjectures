/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTwistingExistence

/-! # Normalized Chern and line-twist data at one scheme -/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
namespace AlgebraicGeometry.ProEtale.DiagonalTrace
open SpTowerClasses

/-- Normalized simultaneous Kummer reduction admits the actual tensor/Hom line twist.
-/
theorem exists_diagonalTraceChernTwist (l : ℕ) [Fact l.Prime]
    (T : Scheme.{u}) [IsNoetherian T] (hT : IsUnit (l : Γ(T, ⊤))) :
    ∃ c : Chern l (ULift.{u} (Padic l)) T,
      c.Normalized l (ULift.{u} (Padic l)) ∧
      FiniteChernNormalization l (ULift.{u} (Padic l)) c ∧
      Nonempty (Twisting l (ULift.{u} (Padic l)) c) :=
  exists_chern_twisting l (ULift.{u} (Padic l)) T hT

end AlgebraicGeometry.ProEtale.DiagonalTrace
