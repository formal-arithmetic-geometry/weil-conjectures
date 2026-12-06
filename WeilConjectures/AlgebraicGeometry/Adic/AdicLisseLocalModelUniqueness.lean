/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Adic.AdicLisseModuleSupplement

/-!
# Uniqueness of adic-lisse local models

Two local models of a module over the same quotient system `S` are isomorphic over `V` by an
abelian-sheaf isomorphism which is linear over the completed coefficients
(`IsAdicLisseLocalModel.exists_linearIso`): linearity is tested on the quotient projections,
locally where residues of completed scalars lift to the constant coefficient ring. Local models
are invariant under isomorphisms of quotient systems (`IsAdicLisseLocalModel.of_iso_system`),
and the quotient systems `adicLisseModuleSystem` are functorial in the module
(`adicLisseModuleSystemMap`, `adicLisseModuleSystemMapIso`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

/-- Local models are invariant under isomorphism of the quotient system. -/
theorem IsAdicLisseLocalModel.of_iso_system {Y : Scheme.{u}}
    {R₀ Rhat : Sheaf (ProEt.topology Y) RingCat.{u + 1}}
    {Rₙ : ℕ → Sheaf (ProEt.topology Y) RingCat.{u + 1}}
    {ρ : ∀ n : ℕ, R₀ ⟶ Rₙ n} {π : ∀ n : ℕ, Rhat ⟶ Rₙ n}
    {S S' : ℕᵒᵖ ⥤ ringedSiteModules.{u + 1} R₀} (e : S ≅ S')
    {F : ringedSiteModules.{u + 1} Rhat} {V : Y.ProEt}
    (h : IsAdicLisseLocalModel Y R₀ Rhat Rₙ ρ π S' F V) :
    IsAdicLisseLocalModel Y R₀ Rhat Rₙ ρ π S F V := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t ≪≫ ((ProEt.topology Y).overPullback AddCommGrpCat.{u + 1} V).mapIso
    ((SheafOfModules.toSheaf R₀).mapIso (HasLimit.isoOfNatIso e)).symm, ?_⟩
  intro n W r a x har
  have hc (y : (limit S').val.obj (op W.unop.left)) :
      (limit.π S (op n)).val.app (op W.unop.left)
          ((HasLimit.isoOfNatIso e).inv.val.app _ y) =
        (e.inv.app (op n)).val.app _ ((limit.π S' (op n)).val.app (op W.unop.left) y) := by
    exact congrArg (fun g ↦ g.val.app (op W.unop.left) y)
      (HasLimit.isoOfNatIso_inv_π e (op n))
  refine (hc _).trans ((congrArg _ (ht n W r a x har)).trans ?_)
  rw [map_smul]
  exact congrArg (a • ·) (hc _).symm

/-- The quotient systems are functorial in the module. -/
def adicLisseModuleSystemMap (X : Scheme.{u}) {A : Type (u + 1)} [CommRing A] (I : Ideal A)
    {N N' : ModuleCat.{u + 1} A} (f : N ⟶ N') :
    adicLisseModuleSystem X I N ⟶ adicLisseModuleSystem X I N' :=
  NatTrans.ofOpSequence (fun n ↦ (adicLisseConstantModules X A).map
    (ModuleCat.ofHom (Submodule.mapQ _ _ f.hom
      (Submodule.smul_top_le_comap_smul_top (I ^ (n + 1)) f.hom)))) (fun n ↦ by
    simp only [adicLisseModuleSystem, Functor.ofOpSequence_map_homOfLE_succ]
    refine ((adicLisseConstantModules X A).map_comp _ _).symm.trans
      ((congrArg (adicLisseConstantModules X A).map ?_).trans
        ((adicLisseConstantModules X A).map_comp _ _))
    ext x
    rfl)


@[simp]
theorem adicLisseModuleSystemMap_id (X : Scheme.{u}) {A : Type (u + 1)} [CommRing A]
    (I : Ideal A) (N : ModuleCat.{u + 1} A) :
    adicLisseModuleSystemMap X I (𝟙 N) = 𝟙 _ := by
  ext n : 2
  refine (congrArg (adicLisseConstantModules X A).map ?_).trans
    ((adicLisseConstantModules X A).map_id _)
  ext x
  rfl

@[reassoc, simp]
theorem adicLisseModuleSystemMap_comp (X : Scheme.{u}) {A : Type (u + 1)} [CommRing A]
    (I : Ideal A) {N N' N'' : ModuleCat.{u + 1} A} (f : N ⟶ N') (g : N' ⟶ N'') :
    adicLisseModuleSystemMap X I f ≫ adicLisseModuleSystemMap X I g =
      adicLisseModuleSystemMap X I (f ≫ g) := by
  ext n : 2
  refine ((adicLisseConstantModules X A).map_comp _ _).symm.trans
    (congrArg (adicLisseConstantModules X A).map ?_)
  ext x
  rfl

/-- An isomorphism of modules induces an isomorphism of quotient systems. -/
@[simps]
def adicLisseModuleSystemMapIso (X : Scheme.{u}) {A : Type (u + 1)} [CommRing A]
    (I : Ideal A) {N N' : ModuleCat.{u + 1} A} (e : N ≅ N') :
    adicLisseModuleSystem X I N ≅ adicLisseModuleSystem X I N' where
  hom := adicLisseModuleSystemMap X I e.hom
  inv := adicLisseModuleSystemMap X I e.inv

/-- Sections of a limit of sheaves of modules are separated by the limit projections. -/
theorem sheafOfModules_limit_section_ext {Y : Scheme.{u}}
    {R : Sheaf (ProEt.topology Y) RingCat.{u + 1}} (S : ℕᵒᵖ ⥤ SheafOfModules.{u + 1} R)
    (U : Y.ProEt) (x y : (limit S).val.obj (op U))
    (h : ∀ n : ℕ, (limit.π S (op n)).val.app (op U) x = (limit.π S (op n)).val.app (op U) y) :
    x = y :=
  Concrete.isLimit_ext (S ⋙ SheafOfModules.evaluation R (op U))
    (isLimitOfPreserves (SheafOfModules.evaluation R (op U)) (limit.isLimit S)) x y
    (fun n ↦ h n.unop)

/-- The scalar condition of a local model, restricted along a map on which the residue
of the completed scalar lifts to the constant coefficient ring. -/
theorem isAdicLisseLocalModel_map_smul {Y : Scheme.{u}}
    {R₀ Rhat : Sheaf (ProEt.topology Y) RingCat.{u + 1}}
    {Rₙ : ℕ → Sheaf (ProEt.topology Y) RingCat.{u + 1}}
    {ρ : ∀ n : ℕ, R₀ ⟶ Rₙ n} {π : ∀ n : ℕ, Rhat ⟶ Rₙ n}
    {S : ℕᵒᵖ ⥤ ringedSiteModules.{u + 1} R₀}
    {F : ringedSiteModules.{u + 1} Rhat} {V : Y.ProEt}
    (e : ((SheafOfModules.toSheaf Rhat).obj F).over V ≅
      ((SheafOfModules.toSheaf R₀).obj (limit S)).over V)
    (he : ∀ (n : ℕ) (W : (Over V)ᵒᵖ)
      (r : Rhat.obj.obj (op W.unop.left)) (a : R₀.obj.obj (op W.unop.left))
      (x : F.val.obj (op W.unop.left)),
      (ρ n).hom.app (op W.unop.left) a = (π n).hom.app (op W.unop.left) r →
        (limit.π S (op n)).val.app (op W.unop.left)
            (e.hom.hom.app W (r • x)) =
          a • (limit.π S (op n)).val.app (op W.unop.left) (e.hom.hom.app W x))
    (n : ℕ) (W : (Over V)ᵒᵖ) (r : Rhat.obj.obj (op W.unop.left))
    (x : F.val.obj (op W.unop.left)) {T : Y.ProEt} (f : T ⟶ W.unop.left)
    (a : R₀.obj.obj (op T))
    (ha : (ρ n).hom.app (op T) a = (Rₙ n).obj.map f.op ((π n).hom.app _ r)) :
    (S.obj (op n)).val.map f.op
        ((limit.π S (op n)).val.app _ (e.hom.hom.app W (r • x))) =
      a • (S.obj (op n)).val.map f.op
        ((limit.π S (op n)).val.app _ (e.hom.hom.app W x)) := by
  let W' : (Over V)ᵒᵖ := op (Over.mk (f ≫ W.unop.hom))
  let g : W ⟶ W' := (Over.homMk f : Over.mk (f ≫ W.unop.hom) ⟶ W.unop).op
  have hnat (y : F.val.obj (op W.unop.left)) :
      (S.obj (op n)).val.map f.op ((limit.π S (op n)).val.app _ (e.hom.hom.app W y)) =
        (limit.π S (op n)).val.app (op T) (e.hom.hom.app W' (F.val.map f.op y)) := by
    exact (PresheafOfModules.naturality_apply (limit.π S (op n)).val f.op _).symm.trans
      (congrArg _ (NatTrans.naturality_apply e.hom.hom g y).symm)
  rw [hnat, hnat, PresheafOfModules.map_smul]
  exact he n W' _ a _ (ha.trans (NatTrans.naturality_apply (π n).hom f.op r).symm)

/-- Two local models of a module over the same quotient system are isomorphic over `V`, by an
isomorphism of abelian sheaves which is linear over the completed coefficient ring. -/
theorem IsAdicLisseLocalModel.exists_linearIso {Y : Scheme.{u}}
    {R₀ Rhat : Sheaf (ProEt.topology Y) RingCat.{u + 1}}
    {Rₙ : ℕ → Sheaf (ProEt.topology Y) RingCat.{u + 1}}
    {ρ : ∀ n : ℕ, R₀ ⟶ Rₙ n} {π : ∀ n : ℕ, Rhat ⟶ Rₙ n}
    {S : ℕᵒᵖ ⥤ ringedSiteModules.{u + 1} R₀}
    {F G : ringedSiteModules.{u + 1} Rhat} {V : Y.ProEt}
    (hρ : ∀ n : ℕ, Presheaf.IsLocallySurjective (ProEt.topology Y) (ρ n).hom)
    (hF : IsAdicLisseLocalModel Y R₀ Rhat Rₙ ρ π S F V)
    (hG : IsAdicLisseLocalModel Y R₀ Rhat Rₙ ρ π S G V) :
    ∃ ε : ((SheafOfModules.toSheaf Rhat).obj F).over V ≅
        ((SheafOfModules.toSheaf Rhat).obj G).over V,
      ∀ (W : (Over V)ᵒᵖ) (r : Rhat.obj.obj (op W.unop.left))
        (x : F.val.obj (op W.unop.left)),
        ε.hom.hom.app W (r • x) =
          r • (show G.val.obj (op W.unop.left) from ε.hom.hom.app W x) := by
  obtain ⟨eF, hF⟩ := hF
  obtain ⟨eG, hG⟩ := hG
  refine ⟨eF ≪≫ eG.symm, fun W r x ↦ ?_⟩
  let x' : G.val.obj (op W.unop.left) := (eF ≪≫ eG.symm).hom.hom.app W x
  have hx' : eG.hom.hom.app W x' = eF.hom.hom.app W x :=
    congrArg (fun φ ↦ φ.hom.app W (eF.hom.hom.app W x)) eG.inv_hom_id
  have key : eF.hom.hom.app W (r • x) = eG.hom.hom.app W (r • x') := by
    refine sheafOfModules_limit_section_ext S _ _ _ fun n ↦ ?_
    refine Sheaf.isSeparated ((SheafOfModules.toSheaf R₀).obj (S.obj (op n))) _ _
      ((hρ n).imageSieve_mem ((π n).hom.app _ r)) _ _ fun T f ⟨a, ha⟩ ↦ ?_
    refine (isAdicLisseLocalModel_map_smul eF hF n W r x f a ha).trans ?_
    refine Eq.trans ?_ (isAdicLisseLocalModel_map_smul eG hG n W r x' f a ha).symm
    rw [hx']
  exact (congrArg (eG.inv.hom.app W) key).trans
    (congrArg (fun φ ↦ φ.hom.app W (r • x')) eG.hom_inv_id)

end AlgebraicGeometry.Scheme
