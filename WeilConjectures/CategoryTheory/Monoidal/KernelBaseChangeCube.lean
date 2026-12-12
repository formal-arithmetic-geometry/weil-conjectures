/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateCube
public import WeilConjectures.CategoryTheory.Monoidal.KernelAdjunctionClass

/-!
# Cubes of kernel base change maps

The cube of mates `CategoryTheory.mateEquiv_app_cube`, specialised to the base change map
`CategoryTheory.Adjunction.kernelBaseChange` of a square `F ⋙ A ≅ F ⋙ B`
(`CategoryTheory.Adjunction.kernelBaseChange_cube`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {DY DX DX' EY EX EX' : Type*} [Category* DY] [Category* DX] [Category* DX']
  [Category* EY] [Category* EX] [Category* EX']
  {Lf : DY ⥤ DX} {Rf : DX ⥤ DY} {Lf' : DX ⥤ DX'} {Rf' : DX' ⥤ DX}
  {Mf : EY ⥤ EX} {Sf : EX ⥤ EY} {Mf' : EX ⥤ EX'} {Sf' : EX' ⥤ EX}

/-- **Cubes of kernel base change maps.** The cube of mates `CategoryTheory.mateEquiv_app_cube`,
for the base change map `CategoryTheory.Adjunction.kernelBaseChange` of a square
`F ⋙ A ≅ F ⋙ B`. -/
lemma kernelBaseChange_cube (af : Lf ⊣ Rf) (af' : Lf' ⊣ Rf') (bf : Mf ⊣ Sf) (bf' : Mf' ⊣ Sf')
    {Hr : DX ⥤ DX'} {Gs : EY ⥤ EX} {Hs : EX ⥤ EX'} {PY : DY ⥤ EY} {PX : DX ⥤ EX}
    {PX' : DX' ⥤ EX'} (σr : Lf ⋙ Lf' ≅ Lf ⋙ Hr) (σs : Gs ⋙ Mf' ⟶ Mf ⋙ Hs)
    (αf : PY ⋙ Mf ⟶ Lf ⋙ PX) (αf' : PX ⋙ Mf' ⟶ Lf' ⋙ PX') (αg : PY ⋙ Gs ⟶ Lf ⋙ PX)
    (αg' : PX ⋙ Hs ⟶ Hr ⋙ PX')
    (h : ∀ M, Mf'.map (αg.app M) ≫ αf'.app (Lf.obj M) ≫ PX'.map (σr.hom.app M) =
      σs.app (PY.obj M) ≫ Hs.map (αf.app M) ≫ αg'.app (Lf.obj M)) (K : DX) :
    αg.app (Rf.obj K) ≫ PX.map (kernelBaseChange af af' σr K) ≫
        (mateEquiv af' bf' αf').app (Hr.obj K) =
      Gs.map ((mateEquiv af bf αf).app K) ≫ (mateEquiv bf bf' σs).app (PX.obj K) ≫
        Sf'.map (αg'.app K) := by
  rw [kernelBaseChange_eq_mateEquiv_app]
  exact mateEquiv_app_cube af af' bf bf' _ σs αf αf' αg αg' h K

end CategoryTheory.Adjunction
