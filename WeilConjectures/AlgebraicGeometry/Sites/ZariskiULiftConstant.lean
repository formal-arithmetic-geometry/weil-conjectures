/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.ZariskiULift
public import WeilConjectures.CategoryTheory.Sites.ConstantSheafSection
public import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
# The universe lift of the constant Zariski sheaf `ℤ`

The universe lift `AlgebraicGeometry.Scheme.zariskiULift` of abelian Zariski sheaves sends the
constant sheaf `ℤ` to the constant sheaf `ℤ` (`AlgebraicGeometry.Scheme.zariskiULiftConstIso`):
lifting the values commutes with sheafification. On global sections, this isomorphism sends `1`
to the lift of `1` (`AlgebraicGeometry.Scheme.constantSection_zariskiULiftConstIso_hom_comp`).
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Sheaf

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u})

/-- Lifting the values of abelian presheaves on the Zariski site of `T` to the next universe
commutes with sheafification. -/
theorem preservesSheafification_uliftFunctor :
    (Opens.grothendieckTopology T).PreservesSheafification
      AddCommGrpCat.uliftFunctor.{u + 1, u} := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  exact GrothendieckTopology.instPreservesSheafification _ _

/-- The additive isomorphism `ULift ℤ ≅ ULift (ULift ℤ)`. -/
noncomputable def uliftIntIso : AddCommGrpCat.of (ULift.{u + 1} ℤ) ≅
    AddCommGrpCat.uliftFunctor.{u + 1, u}.obj (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  (AddEquiv.ulift.trans (AddEquiv.ulift.symm.trans AddEquiv.ulift.symm)).toAddCommGrpIso

/-- The constant sheaf `ℤ` with values in the bigger universe is the lift of the constant sheaf
`ℤ`. -/
noncomputable def constantSheafULiftIso :
    (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≅
      (sheafCompose (Opens.grothendieckTopology T) AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) :=
  haveI := preservesSheafification_uliftFunctor T
  (presheafToSheaf _ _).mapIso ((Functor.const _).mapIso uliftIntIso ≪≫
      (Functor.constComp _ _ _).symm) ≪≫
    (sheafComposeNatIso _ AddCommGrpCat.uliftFunctor.{u + 1, u}
      (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app _

/-- The global section of the comparison `ℤ ≅ ULift ℤ` of constant sheaves is the lift of `1`. -/
lemma constantSection_constantSheafULiftIso_hom :
    constantSection isTerminalTop (constantSheafULiftIso T).hom =
      (ULift.up (constantSection isTerminalTop (𝟙 ((constantSheaf (Opens.grothendieckTopology T)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))))) :
        AddCommGrpCat.uliftFunctor.{u + 1, u}.obj _) := by
  have := preservesSheafification_uliftFunctor T
  let J := Opens.grothendieckTopology T
  let P := (Functor.const T.Opensᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let g : (Functor.const T.Opensᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
      P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} :=
    (Functor.const _).map uliftIntIso.hom ≫ (Functor.constComp _ _ _).inv
  have key : toSheafify J _ ≫ (constantSheafULiftIso T).hom.hom =
      g ≫ Functor.whiskerRight (toSheafify J P) AddCommGrpCat.uliftFunctor.{u + 1, u} := by
    rw [← sheafComposeNatTrans_fac J AddCommGrpCat.uliftFunctor.{u + 1, u}
      (sheafificationAdjunction J _) (sheafificationAdjunction J _) P]
    erw [toSheafify_naturality_assoc]
    rfl
  rw [constantSection_eq, constantSection_eq, constantSheafAdj_unit_app_eq_toSheafify,
    constantSheafAdj_unit_app_eq_toSheafify]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⊤)) (ULift.up 1)

variable (A : Type*) [Category A]

/-- Sections over the top open of a sheaf on the lifted space are its sections over the top open,
viewed as a sheaf on `T`. -/
noncomputable def zariskiSpaceSheafEquivInverseSectionsTopIso :
    (zariskiSpaceSheafEquiv T A).inverse ⋙ (sheafSections (Opens.grothendieckTopology T) A).obj
        (op ⊤) ≅ (sheafSections (Opens.grothendieckTopology T.zariskiSpace) A).obj (op ⊤) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)

/-- The universe lift of the constant sheaf `ℤ` is the constant sheaf `ℤ`. -/
noncomputable def zariskiULiftConstIso :
    (constantSheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≅
      (zariskiULift T).obj ((constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) :=
  ((((constantSheafAdj _ AddCommGrpCat.{u + 1} isTerminalTop).comp
      (zariskiSpaceSheafEquiv T _).toAdjunction).ofNatIsoRight
        (zariskiSpaceSheafEquivInverseSectionsTopIso T _)).leftAdjointUniq
          (constantSheafAdj _ _ isTerminalTop)).symm.app _ ≪≫
    (zariskiSpaceSheafEquiv T AddCommGrpCat.{u + 1}).functor.mapIso (constantSheafULiftIso T)

variable {T} in
/-- The global section of `ℤ ≅ L(ℤ) ⟶ L(X)` is the lift of the global section of `m : ℤ ⟶ X`. -/
lemma constantSection_zariskiULiftConstIso_hom_comp
    {X : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}}
    (m : (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ X) :
    constantSection isTerminalTop ((zariskiULiftConstIso T).hom ≫ (zariskiULift T).map m) =
      (ULift.up (constantSection isTerminalTop m) :
        AddCommGrpCat.uliftFunctor.{u + 1, u}.obj (X.obj.obj (op ⊤))) := by
  have h := constantSection_leftAdjointUniq_inv_app_comp isTerminalTop isTerminalTop
    (zariskiSpaceSheafEquiv T AddCommGrpCat.{u + 1}).toAdjunction
    (zariskiSpaceSheafEquivInverseSectionsTopIso T _)
    ((constantSheafULiftIso T).hom ≫ (sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1, u}).map m)
  have e : (zariskiULiftConstIso T).hom ≫ (zariskiULift T).map m =
      ((((constantSheafAdj _ AddCommGrpCat.{u + 1} isTerminalTop).comp
        (zariskiSpaceSheafEquiv T _).toAdjunction).ofNatIsoRight
          (zariskiSpaceSheafEquivInverseSectionsTopIso T _)).leftAdjointUniq
            (constantSheafAdj _ _ isTerminalTop)).inv.app _ ≫
        (zariskiSpaceSheafEquiv T AddCommGrpCat.{u + 1}).functor.map
          ((constantSheafULiftIso T).hom ≫
            (sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1, u}).map m) := by
    rw [Functor.map_comp]
    rfl
  rw [e, h, constantSection_comp, constantSection_constantSheafULiftIso_hom]
  have hu (Y : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u + 1}) :
      ((zariskiSpaceSheafEquiv T AddCommGrpCat.{u + 1}).toAdjunction.unit.app Y).hom.app (op ⊤) =
        𝟙 _ := by
    have h₁ : (zariskiSpaceOpensEquiv T).op.unitIso.hom.app (op ⊤) = 𝟙 (op (⊤ : T.Opens)) :=
      Subsingleton.elim _ _
    change Y.obj.map _ = _
    erw [h₁, Y.obj.map_id]
    rfl
  rw [hu]
  rfl

end AlgebraicGeometry.Scheme
