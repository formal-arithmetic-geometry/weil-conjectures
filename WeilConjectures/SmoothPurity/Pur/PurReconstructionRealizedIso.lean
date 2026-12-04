/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Pur.PurNormalizedReconstructionAdjunctionCalculus

/-! # Functors are recovered from their realizations

A functor `F : N₁ ⥤ N₂` is recovered from its realization `realized eX eY F` along two
equivalences, so functors with isomorphic realizations are isomorphic.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace WeilConjectures.PurReconstruction

variable {C₁ N₁ C₂ N₂ : Type*} [Category C₁] [Category N₁] [Category C₂] [Category N₂]

/-- A functor between conjugate categories is recovered from its realization. -/
def unrealizeIso (eX : C₁ ≌ N₁) (eY : C₂ ≌ N₂) (F : N₁ ⥤ N₂) :
    eX.inverse ⋙ realized eX eY F ⋙ eY.functor ≅ F :=
  Functor.isoWhiskerLeft (eX.inverse ⋙ eX.functor ⋙ F) eY.counitIso ≪≫
    Functor.rightUnitor _ ≪≫ eX.invFunIdAssoc F

/-- Functors with isomorphic realizations are isomorphic. -/
def isoOfRealizedIso (eX : C₁ ≌ N₁) (eY : C₂ ≌ N₂) {F F' : N₁ ⥤ N₂}
    (e : realized eX eY F ≅ realized eX eY F') : F ≅ F' :=
  (unrealizeIso eX eY F).symm ≪≫
    Functor.isoWhiskerLeft eX.inverse (Functor.isoWhiskerRight e eY.functor) ≪≫
    unrealizeIso eX eY F'

end WeilConjectures.PurReconstruction
