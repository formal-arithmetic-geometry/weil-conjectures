/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
public import WeilConjectures.AlgebraicGeometry.ProEtaleOperations
public import WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
import WeilConjectures.AlgebraicGeometry.ProEtaleAlgebraicInverseImage
import all WeilConjectures.AlgebraicGeometry.ProEtaleOperations
import WeilConjectures.AlgebraicGeometry.ProEtaleToposFunctorialityInverseImage

/-!
# Pro-étale module pullback preserves K-flat complexes with flat terms

## References

* Stacks Project, Tag 0G7E
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Termwise pullback of pro-étale modules carries a K-flat complex with flat terms to a
K-flat complex with flat terms. -/
theorem proEtaleRingModulePullback_isKFlat {X Y : Scheme.{u}} (f : X ⟶ Y)
    (R : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
    (S : Sheaf (ProEt.topology X) CommRingCat.{u + 1})
    (c : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj R ≅ S)
    (K : CochainComplex (proEtaleRingModules Y R) ℤ)
    (hK : CochainComplex.IsKFlatIndependentCoefficients (J := ProEt.topology Y) (R := R) K)
    (hflat : ∀ n : ℤ, SheafOfModules.IsFlatOnSite (J := ProEt.topology Y) (R := R) (K.X n)) :
    CochainComplex.IsKFlatIndependentCoefficients (J := ProEt.topology X) (R := S)
        (((proEtaleRingModulePullback f R S c).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ∧
      ∀ n : ℤ, SheafOfModules.IsFlatOnSite (J := ProEt.topology X) (R := S)
        ((proEtaleRingModulePullback f R S c).obj (K.X n)) := by
  obtain ⟨I, hI⟩ := proEtaleAlgebraicInverseImage_exists f R
  have : PreservesFiniteLimits (proEtaleSheafInverseImage f (Type (u + 1))) :=
    (AlgebraicGeometry.ProEtale.toposFunctorialityInverseImage f (𝟙 Y)).2.2.2.1
  let T := I.modules ⋙ proEtaleRingExtension f R S c
  have hT : T = proEtaleRingModulePullback f R S c := by
    dsimp only [T]
    rw [hI]
    rfl
  have : T.Additive := by
    rw [hT]
    infer_instance
  have hobj (M) : T.obj M =
      SheafOfModules.changeOfRings.{u, u + 1, u + 1} c.hom (I.modules.obj M) := rfl
  have hmap : ∀ {M N} (g : M ⟶ N), T.map g = eqToHom (hobj M) ≫
      SheafOfModules.changeOfRingsHom.{u, u + 1, u + 1} c.hom
        (I.modules.obj M) (I.modules.map g) ≫ eqToHom (hobj N).symm := by
    intro M N g
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hp := SheafOfModules.isKFlat_ringedToposPullback
    (proEtaleSheafInverseImage f (Type (u + 1)))
    (proEtaleSheafDirectImage f (Type (u + 1)))
    (proEtaleSheafAdjunction f (Type (u + 1))) I c.hom T hobj hmap K hK hflat
  simp only [T, hI] at hp
  exact hp

end AlgebraicGeometry.Scheme
