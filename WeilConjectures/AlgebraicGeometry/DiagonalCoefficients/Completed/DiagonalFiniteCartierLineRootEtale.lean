/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteP1Arrows
public import WeilConjectures.EtaleCohomology.TateTwist.Sheaf

/-! # Étale transports of finite Tate lines preserve the roots of unity

For a transport `t` of finite Tate lines (`Etale.OrdinaryFiniteTwistTransport`) and a morphism
`g : Z' ⟶ Z`, the root transport of `t` is the canonical comparison of roots of unity
(`OrdinaryFiniteTwistTransport.roots_eq`), and the line transport of `t` carries the root map
`z ↦ 1 ⊗ z` to the root map (`OrdinaryFiniteTwistTransport.rootMap_line`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Etale

variable {A : Type (u + 1)} [CommRing A] {N : ℕ} {hA : (N : A) = 0}

/-- The root transport of a transport of finite Tate lines is the canonical comparison of roots
of unity. -/
theorem OrdinaryFiniteTwistTransport.roots_eq (t : OrdinaryFiniteTwistTransport A N hA)
    {Z Z' : Scheme.{u}} (g : Z' ⟶ Z) (hZ : IsUnit (N : Γ(Z, ⊤))) :
    (t.roots g hZ).hom = Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf N g := by
  rw [← cancel_mono (kernel.ι (N • 𝟙 Z'.gmSheaf)),
    Scheme.upperStarRootsOfUnitySheafToRootsOfUnitySheaf_ι]
  exact (t.roots_normalization g hZ).symm

/-- The root map `z ↦ 1 ⊗ z` evaluates on sections to the generator `1 ⊗ z`. -/
theorem ordinaryFiniteRootMap_app (T : Scheme.{u}) (W : T.Etaleᵒᵖ)
    (z : (T.rootsOfUnitySheaf N).obj.obj W) :
    (ordinaryFiniteRootMap A N hA T).hom.app W z =
      Scheme.finiteEtaleTateOneGenerator A N T hA W 1 z :=
  rfl

/-- The adjoint transpose of the line transport of `t`, after the root map on `Z`, is the
adjoint transpose of the root transport followed by the root map on `Z'`. -/
theorem OrdinaryFiniteTwistTransport.rootMap_line (t : OrdinaryFiniteTwistTransport A N hA)
    {Z Z' : Scheme.{u}} (g : Z' ⟶ Z) (hZ : IsUnit (N : Γ(Z, ⊤))) :
    ordinaryFiniteRootMap A N hA Z ≫ (moduleAbelianForget A Z).map
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} A) g).homEquiv _ _
          (t.line g hZ).hom) =
      (upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv _ _ (t.roots g hZ).hom ≫
        (lowerStar AddCommGrpCat.{u + 1} g).map (ordinaryFiniteRootMap A N hA Z') := by
  apply Sheaf.hom_ext
  ext W z
  exact t.line_normalization g hZ W 1 z

end AlgebraicGeometry.Etale
