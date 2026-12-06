/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.AlgebraicGeometry.ProEtaleSliceOrdinaryComparison
public import WeilConjectures.AlgebraicGeometry.AdicLisseModule
public import WeilConjectures.AlgebraicGeometry.ProEtaleWeaklyEtaleLocalization
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsUnit
import all WeilConjectures.AlgebraicGeometry.ProEtaleObjectInverseImageRestriction

/-! # Linear isomorphisms on a pro-etale slice

Module pullback along a pro-etale object `V` is computed by restriction to the slice over `V`.
Hence linear isomorphisms over the slice and the unit module pull back as expected.

## References

* Stacks Project, Tags 03CE and 03EL.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits Opposite WeilConjectures
namespace AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}} (O : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}) (V : Y.ProEt)

/-- A linear isomorphism of sheaves of modules on the slice over `V` gives an isomorphism of
the restrictions to the small pro-etale site of `V` (Stacks, Tag 03CE). -/
def proEtaleSliceModuleRestrictionIsoOfOver {F G : proEtaleRingModules Y O}
    (ε : ((SheafOfModules.toSheaf ((adicLisseForget Y).obj O)).obj F).over V ≅
      ((SheafOfModules.toSheaf ((adicLisseForget Y).obj O)).obj G).over V)
    (hε : ∀ (W : (Over V)ᵒᵖ) (r : ((adicLisseForget Y).obj O).obj.obj (op W.unop.left))
      (x : F.val.obj (op W.unop.left)), ε.hom.hom.app W (r • x) =
        r • @id (G.val.obj (op W.unop.left)) (ε.hom.hom.app W x)) :
    (proEtaleSliceModuleRestriction V O).obj F ≅ (proEtaleSliceModuleRestriction V O).obj G := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun T ↦ LinearEquiv.toModuleIso
      { toFun := ε.hom.hom.app (op ((ProEt.sliceFrom Y V).obj T.unop))
        invFun := ε.inv.hom.app (op ((ProEt.sliceFrom Y V).obj T.unop))
        map_add' := map_add _
        map_smul' := hε (op ((ProEt.sliceFrom Y V).obj T.unop))
        left_inv x := by
          have h := congrArg (fun f ↦ f.hom.app (op ((ProEt.sliceFrom Y V).obj T.unop)))
            ε.hom_inv_id
          exact ConcreteCategory.congr_hom h x
        right_inv x := by
          have h := congrArg (fun f ↦ f.hom.app (op ((ProEt.sliceFrom Y V).obj T.unop)))
            ε.inv_hom_id
          exact ConcreteCategory.congr_hom h x }) ?_)
  intro T T' f
  ext x
  exact ConcreteCategory.congr_hom
    (ε.hom.hom.naturality ((ProEt.sliceFrom Y V).map f.unop).op) x

/-- A linear isomorphism of two modules on the slice over `V` gives an isomorphism of their
module pullbacks along `V.hom` (Stacks, Tags 03CE and 03EL). -/
theorem proEtaleRingModulePullback_nonempty_iso_of_over {F G : proEtaleRingModules Y O}
    (ε : ((SheafOfModules.toSheaf ((adicLisseForget Y).obj O)).obj F).over V ≅
      ((SheafOfModules.toSheaf ((adicLisseForget Y).obj O)).obj G).over V)
    (hε : ∀ (W : (Over V)ᵒᵖ) (r : ((adicLisseForget Y).obj O).obj.obj (op W.unop.left))
      (x : F.val.obj (op W.unop.left)), ε.hom.hom.app W (r • x) =
        r • @id (G.val.obj (op W.unop.left)) (ε.hom.hom.app W x)) :
    Nonempty ((proEtaleRingModulePullback V.hom O
        ((proEtaleSheafInverseImage V.hom CommRingCat.{u + 1}).obj O) (Iso.refl _)).obj F ≅
      (proEtaleRingModulePullback V.hom O
        ((proEtaleSheafInverseImage V.hom CommRingCat.{u + 1}).obj O) (Iso.refl _)).obj G) := by
  obtain ⟨i, -⟩ := proEtaleSlice_ordinary_comparison V O _ (Iso.refl _)
    (restrictionComparison V CommRingCat.{u + 1})
  exact ⟨i.app F ≪≫ (ProEtaleCoefficientSliceComparison.e V O _ (Iso.refl _)
    (restrictionComparison V CommRingCat.{u + 1})).mapIso
      (proEtaleSliceModuleRestrictionIsoOfOver O V ε hε) ≪≫ (i.app G).symm⟩

/-- Restricting the unit module to the small pro-etale site of `V` gives the unit module of
the slice ring (Stacks, Tag 03CE). -/
def proEtaleSliceModuleRestrictionUnitIso :
    (proEtaleSliceModuleRestriction V O).obj (SheafOfModules.unit _) ≅
      SheafOfModules.unit _ :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ LinearEquiv.toModuleIso
      { toFun := id
        invFun := id
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        left_inv _ := rfl
        right_inv _ := rfl }) (fun _ _ _ ↦ rfl))

/-- Module pullback along `V.hom` sends the unit module to the unit module
(Stacks, Tags 03CE and 03EL). -/
theorem proEtaleRingModulePullback_unit_nonempty_iso :
    Nonempty ((proEtaleRingModulePullback V.hom O
        ((proEtaleSheafInverseImage V.hom CommRingCat.{u + 1}).obj O) (Iso.refl _)).obj
          (SheafOfModules.unit _) ≅ SheafOfModules.unit _) := by
  obtain ⟨i, -⟩ := proEtaleSlice_ordinary_comparison V O _ (Iso.refl _)
    (restrictionComparison V CommRingCat.{u + 1})
  exact ⟨i.app _ ≪≫ (ProEtaleCoefficientSliceComparison.e V O _ (Iso.refl _)
    (restrictionComparison V CommRingCat.{u + 1})).mapIso
      (proEtaleSliceModuleRestrictionUnitIso O V) ≪≫
    SheafOfModules.restrictScalarsUnitIso
      ((sheafCompose (ProEt.topology V.left)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso
        (proEtaleSliceCoefficientIso V O _ (Iso.refl _)
          (restrictionComparison V CommRingCat.{u + 1})).symm)⟩

end AlgebraicGeometry.Scheme
