/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.UniformLocalCompletionTermComplete
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsUnit
import WeilConjectures.CategoryTheory.Sites.ConstantSheafLocallySurjective
public import
  WeilConjectures.AlgebraicGeometry.ProperBaseChange.ReconstructionUniformTowerBaseChange
public import
  WeilConjectures.AlgebraicGeometry.WeilSheaf.ProfiniteCoefficientInverseImageSupplement

/-!
# The completed coefficient ring is complete for its reduction tower

For coefficients `B ⟶ Rₙ` on the small pro-étale site exhibiting `B` as the limit of the `Rₙ`
with locally surjective projections, the ring `B`, as a module over itself, is complete for its
reduction tower `(B ⊗ Rₙ)ₙ`. The hypotheses hold for the double inverse image of the completed
coefficient ring `lim A ⧸ Iⁿ⁺¹`.

## Main statements

- `pbcExtendUnitIso`: the scalar extension of the unit module along `B ⟶ S` is the unit module.
- `localReductionComplete_unit_of_isLimit`: if `B = lim Rₙ` with locally surjective
  projections, then the unit module is complete.
- `isLimitMapConeMapConePbcAdicRings`, `isLocallySurjective_map_map_pbcAdicProjection`:
  the double inverse image of the completed coefficient ring is the limit of the double inverse
  images of the quotient rings, with locally surjective projections.

## Implementation details

Under `B ⊗ Rₙ ≅ Rₙ` the units `B ⟶ B ⊗ Rₙ` become the projections and the reduction steps
become the transition maps of `R`, so completeness is checked sectionwise. For the completed
coefficient ring, inverse images of the constant quotient tower are computed by
`proEtale_profinite_coefficient_inverse_image`.

## References

* Stacks Tags 03EK, 099L and 09C0
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}}

/-- The `B`-linear map `B ⟶ S` underlying a ring-sheaf map `φ : B ⟶ S`. -/
abbrev pbcUnitMap {B S : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}} (φ : B ⟶ S) :
    SheafOfModules.unit ((adicLisseForget Y).obj B) ⟶
      (pbcRestrict φ).obj (SheafOfModules.unit ((adicLisseForget Y).obj S)) :=
  SheafOfModules.unitToRestrictScalarsObjUnit ((adicLisseForget Y).map φ)

/-- Sectionwise, `pbcUnitMap φ` is `φ`. -/
theorem pbcUnitMap_val_app {B S : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}} (φ : B ⟶ S)
    (U : Y.ProEtᵒᵖ) (b : B.obj.obj U) :
    (pbcUnitMap φ).val.app U b = φ.hom.app U b :=
  rfl

section ExtendUnit

variable {B S : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}} (φ : B ⟶ S)

/-- The adjunct of `pbcUnitMap φ`, a map from the scalar extension of the unit module to the
unit module. -/
abbrev pbcExtendUnitHom :
    (pbcExtend φ).obj (SheafOfModules.unit ((adicLisseForget Y).obj B)) ⟶
      SheafOfModules.unit ((adicLisseForget Y).obj S) :=
  SheafOfModules.unitToUnitOfAdjunction _ (pbcScalarAdjunction φ)

/-- Under `pbcExtendUnitHom φ`, the scalar-extension unit of the unit module becomes
`pbcUnitMap φ`. -/
theorem pbcScalarAdjunction_unit_comp_extendUnitHom :
    (pbcScalarAdjunction φ).unit.app (SheafOfModules.unit ((adicLisseForget Y).obj B)) ≫
      (pbcRestrict φ).map (pbcExtendUnitHom φ) = pbcUnitMap φ :=
  SheafOfModules.unit_app_unit_comp_map_unitToUnitOfAdjunction _ _

/-- The scalar extension of the unit module is the unit module. -/
def pbcExtendUnitIso :
    (pbcExtend φ).obj (SheafOfModules.unit ((adicLisseForget Y).obj B)) ≅
      SheafOfModules.unit ((adicLisseForget Y).obj S) :=
  asIso (pbcExtendUnitHom φ)

/-- The `B`-linear map `B ⟶ S` is an epimorphism when `φ` is locally surjective. -/
theorem pbcUnitMap_epi (hφ : Presheaf.IsLocallySurjective (ProEt.topology Y) φ.hom) :
    Epi (pbcUnitMap φ) := by
  apply (SheafOfModules.toSheaf _).epi_of_epi_map
  have : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf _).map (pbcUnitMap φ)) := by
    refine ⟨fun {U} s ↦ (ProEt.topology Y).superset_covering ?_ (hφ.imageSieve_mem s)⟩
    rintro V i ⟨t, ht⟩
    exact ⟨t, (pbcUnitMap_val_app φ _ t).trans ht⟩
  exact Sheaf.epi_of_isLocallySurjective _

/-- The scalar-extension unit of the unit module is an epimorphism when `φ` is locally
surjective. -/
theorem pbcScalarAdjunction_unit_app_unit_epi
    (hφ : Presheaf.IsLocallySurjective (ProEt.topology Y) φ.hom) :
    Epi ((pbcScalarAdjunction φ).unit.app (SheafOfModules.unit ((adicLisseForget Y).obj B))) := by
  have := pbcUnitMap_epi φ hφ
  have h : (pbcScalarAdjunction φ).unit.app (SheafOfModules.unit ((adicLisseForget Y).obj B)) =
      pbcUnitMap φ ≫ (pbcRestrict φ).map (pbcExtendUnitIso φ).inv := by
    rw [← pbcScalarAdjunction_unit_comp_extendUnitHom, Category.assoc, ← Functor.map_comp]
    erw [(pbcExtendUnitIso φ).hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h]
  infer_instance

end ExtendUnit

section Transition

variable {B S T : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}} (φ : B ⟶ S) (q : S ⟶ T)
  (a : B ⟶ T) (hc : φ ≫ q = a)

/-- The `B`-linear map `S ⟶ T` underlying a map `q : S ⟶ T` of `B`-algebras. -/
def pbcRestrictUnitMap :
    (pbcRestrict φ).obj (SheafOfModules.unit ((adicLisseForget Y).obj S)) ⟶
      (pbcRestrict a).obj (SheafOfModules.unit ((adicLisseForget Y).obj T)) :=
  (pbcRestrict φ).map (pbcUnitMap q) ≫
    (pbcRestrictComp φ q a hc).hom.app (SheafOfModules.unit ((adicLisseForget Y).obj T))

/-- Sectionwise, `pbcRestrictUnitMap φ q a hc` is `q`. -/
theorem pbcRestrictUnitMap_val_app (U : Y.ProEtᵒᵖ) (x : S.obj.obj U) :
    (pbcRestrictUnitMap φ q a hc).val.app U x = q.hom.app U x :=
  ((pbcRestrictComp_exists φ q a hc).exists.choose_spec _ U _).trans (pbcUnitMap_val_app q U x)

/-- The map `S ⟶ T` of `B`-algebras is compatible with the structure maps. -/
theorem pbcUnitMap_comp_restrictUnitMap :
    pbcUnitMap φ ≫ pbcRestrictUnitMap φ q a hc = pbcUnitMap a := by
  ext U
  refine ((pbcRestrictUnitMap_val_app φ q a hc U _).trans ?_).trans
    (pbcUnitMap_val_app a U 1).symm
  erw [pbcUnitMap_val_app φ U 1, ← hc]
  rfl

end Transition

/-- A family of elements of a functor `ℕᵒᵖ ⥤ Type _` compatible with the successor maps is a
section. -/
theorem _root_.CategoryTheory.Functor.mem_sections_of_succ {F : ℕᵒᵖ ⥤ Type*}
    (s : ∀ j, F.obj j)
    (h : ∀ n : ℕ, F.map (homOfLE (Nat.le_succ n)).op (s (op (n + 1))) = s (op n)) :
    s ∈ F.sections := by
  have key (k n : ℕ) :
      F.map (homOfLE (Nat.le_add_right n k)).op (s (op (n + k))) = s (op n) := by
    induction k with
    | zero => exact F.map_id_apply (op n) (s (op n))
    | succ k ih =>
      rw [← ih, ← h (n + k), ← Functor.map_comp_apply]
      rfl
  intro i j f
  obtain ⟨m⟩ := i
  obtain ⟨n⟩ := j
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f.unop)
  exact key k n

section Tower

variable (Y : Scheme.{u}) (B : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
  (R : ℕᵒᵖ ⥤ Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
  (π : (Functor.const ℕᵒᵖ).obj B ⟶ R)

/-- The projections `B ⟶ Rₙ` are compatible with the transitions of `R`. -/
theorem localReductionProjection_comp_map (n : ℕ) :
    π.app (op (n + 1)) ≫ R.map (homOfLE (Nat.le_succ n)).op = π.app (op n) := by
  simpa using (π.naturality (homOfLE (Nat.le_succ n)).op).symm

/-- On the unit module, the reduction steps become the transition maps of `R` under the
identifications `B ⊗ Rₙ ≅ Rₙ`. -/
theorem localReductionStep_unit_comp_extendUnitIso (n : ℕ)
    (hs : Presheaf.IsLocallySurjective (ProEt.topology Y) (π.app (op (n + 1))).hom) :
    (localReductionStep Y B R π n).app (SheafOfModules.unit ((adicLisseForget Y).obj B)) ≫
        (pbcRestrict (π.app (op n))).map (pbcExtendUnitIso (π.app (op n))).hom =
      (pbcRestrict (π.app (op (n + 1)))).map (pbcExtendUnitIso (π.app (op (n + 1)))).hom ≫
        pbcRestrictUnitMap (π.app (op (n + 1))) (R.map (homOfLE (Nat.le_succ n)).op)
          (π.app (op n)) (localReductionProjection_comp_map Y B R π n) := by
  have := pbcScalarAdjunction_unit_app_unit_epi (B := B) _ hs
  rw [← cancel_epi ((pbcScalarAdjunction (π.app (op (n + 1)))).unit.app _), ← Category.assoc,
    localReductionStep_unit]
  erw [pbcScalarAdjunction_unit_comp_extendUnitHom, ← Category.assoc,
    pbcScalarAdjunction_unit_comp_extendUnitHom, pbcUnitMap_comp_restrictUnitMap]

/-- Sectionwise, the limit cone of rings `B ⟶ Rₙ` identifies `B(U)` with the compatible
families in `Rₙ(U)`. -/
theorem existsUnique_of_isLimit_ringCone (hπ : IsLimit (Cone.mk B π)) (U : Y.ProEtᵒᵖ)
    (t : ∀ n : ℕ, (R.obj (op n)).obj.obj U)
    (ht : ∀ n : ℕ, (R.map (homOfLE (Nat.le_succ n)).op).hom.app U (t (n + 1)) = t n) :
    ∃! b : B.obj.obj U, ∀ n : ℕ, (π.app (op n)).hom.app U b = t n := by
  have hl := isLimitOfPreserves (sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj U ⋙
    CategoryTheory.forget CommRingCat.{u + 1}) hπ
  have hsec : (fun j : ℕᵒᵖ ↦ t j.unop) ∈ (R ⋙ sheafToPresheaf _ _ ⋙
      (CategoryTheory.evaluation _ _).obj U ⋙
        CategoryTheory.forget CommRingCat.{u + 1}).sections :=
    @Functor.mem_sections_of_succ _ _ ht
  obtain ⟨b, hb, hb'⟩ := (Types.isLimit_iff _).1 ⟨hl⟩ _ hsec
  exact ⟨b, fun n ↦ hb (op n), fun b' h ↦ hb' b' fun j ↦ h j.unop⟩

/-- The transitions of the reduction tower of a module are the reduction steps. -/
theorem localReductionModuleTower_obj_map_succ (M : pbcModules Y B) (n : ℕ) :
    ((localReductionModuleTower Y B R π).obj M).map (homOfLE (Nat.le_succ n)).op =
      (localReductionStep Y B R π n).app M := by
  simp only [localReductionModuleTower, Functor.flip_obj_map,
    Functor.ofOpSequence_map_homOfLE_succ]

/-- If `B` is the limit of the `Rₙ` and the projections are locally surjective, then the unit
module is the limit of its reduction tower. -/
def isLimitLocalReductionConstantUnitUnit (hπ : IsLimit (Cone.mk B π))
    (hs : ∀ n : ℕ, Presheaf.IsLocallySurjective (ProEt.topology Y) (π.app (op n)).hom) :
    IsLimit (Cone.mk (SheafOfModules.unit ((adicLisseForget Y).obj B))
      ((localReductionConstantUnit Y B R π).app
        (SheafOfModules.unit ((adicLisseForget Y).obj B)))) := by
  refine isLimitOfReflects (SheafOfModules.forget _)
    (PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun U ↦ ?_)
  refine isLimitOfReflects (CategoryTheory.forget (ModuleCat _))
    ((Types.isLimit_iff _).2 fun s hs' ↦ ?_).some
  let e (n : ℕ) :=
    (pbcRestrict (π.app (op n))).mapIso (pbcExtendUnitIso (B := B) (π.app (op n)))
  have he (n : ℕ) (x) : (e n).inv.val.app U ((e n).hom.val.app U x) = x :=
    congrArg (fun f ↦ f.val.app U x) (e n).hom_inv_id
  have hu (n : ℕ) (b : B.obj.obj U) : (e n).hom.val.app U
      (((pbcScalarAdjunction (π.app (op n))).unit.app _).val.app U b) =
        (π.app (op n)).hom.app U b :=
    (congrArg (fun f ↦ f.val.app U b)
      (pbcScalarAdjunction_unit_comp_extendUnitHom (B := B) (π.app (op n)))).trans
        (pbcUnitMap_val_app _ U b)
  have ht (n : ℕ) : (R.map (homOfLE (Nat.le_succ n)).op).hom.app U
      ((e (n + 1)).hom.val.app U (s (op (n + 1)))) = (e n).hom.val.app U (s (op n)) := by
    have h1 := congrArg (fun f ↦ f.val.app U (s (op (n + 1))))
      (localReductionStep_unit_comp_extendUnitIso Y B R π n (hs (n + 1)))
    have h2 := hs' (homOfLE (Nat.le_succ n)).op
    have h3 : ((localReductionStep Y B R π n).app _).val.app U (s (op (n + 1))) = s (op n) := by
      rw [← localReductionModuleTower_obj_map_succ]
      exact h2
    exact (pbcRestrictUnitMap_val_app _ _ _ (localReductionProjection_comp_map Y B R π n) U
      _).symm.trans (h1.symm.trans (congrArg ((e n).hom.val.app U) h3))
  obtain ⟨b, hb, hb'⟩ := existsUnique_of_isLimit_ringCone Y B R π hπ U
    (fun n ↦ (e n).hom.val.app U (s (op n))) ht
  refine ⟨b, fun j ↦ ?_, fun b' hb'' ↦ hb' b' fun n ↦ ?_⟩
  · obtain ⟨n⟩ := j
    exact (he n _).symm.trans ((congrArg ((e n).inv.val.app U) ((hu n b).trans (hb n))).trans
      (he n _))
  · exact (hu n b').symm.trans (congrArg _ (hb'' (op n)))

end Tower

/-- If `B` is the limit of the coefficient tower `Rₙ` and the projections `B ⟶ Rₙ` are locally
surjective, then `B`, as a module over itself, is complete for the reduction tower. -/
theorem localReductionComplete_unit_of_isLimit (Y : Scheme.{u})
    (B : Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
    (R : ℕᵒᵖ ⥤ Sheaf (ProEt.topology Y) CommRingCat.{u + 1})
    (π : (Functor.const ℕᵒᵖ).obj B ⟶ R)
    (hπ : IsLimit (Cone.mk B π))
    (hs : ∀ n : ℕ, Presheaf.IsLocallySurjective (ProEt.topology Y) (π.app (op n)).hom) :
    LocalReductionComplete Y B R π (SheafOfModules.unit ((adicLisseForget Y).obj B)) := by
  refine ⟨fun n ↦ ?_, ⟨isLimitLocalReductionConstantUnitUnit Y B R π hπ hs⟩⟩
  rw [localReductionModuleTower_obj_map_succ]
  have := pbcScalarAdjunction_unit_app_unit_epi (B := B) _ (hs n)
  exact epi_of_epi_fac (localReductionStep_unit Y B R π n _)


section Profinite

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- The tower of finite quotient rings `A ⧸ I ^ (n + 1)`. -/
abbrev adicQuotientRingTower : ℕᵒᵖ ⥤ CommRingCat.{u + 1} :=
  Functor.ofOpSequence (X := fun n ↦ CommRingCat.of (A ⧸ d.ideal ^ (n + 1)))
    (fun n ↦ CommRingCat.ofHom (Ideal.Quotient.factorPowSucc d.ideal (n + 1)))

instance (n : ℕᵒᵖ) : Finite ((adicQuotientRingTower d).obj n) := d.quotientFinite n.unop

/-- The quotient maps `A ⟶ A ⧸ I ^ (n + 1)`, as a cone over the quotient tower. -/
def adicQuotientRingCone : Cone (adicQuotientRingTower d) where
  pt := CommRingCat.of A
  π := NatTrans.ofOpSequence (fun n ↦ CommRingCat.ofHom (Ideal.Quotient.mk (d.ideal ^ (n + 1))))
    (fun n ↦ by
      simp only [Functor.ofOpSequence_map_homOfLE_succ, Functor.const_obj_map]
      ext x
      rfl)

/-- The projections of the limit of the constant quotient tower are locally surjective. -/
theorem limit_π_proEtaleCoefficientTower_isLocallySurjective (W : Scheme.{u}) (n : ℕ) :
    Presheaf.IsLocallySurjective (ProEt.topology W)
      (limit.π (proEtaleCoefficientTower W (adicQuotientRingTower d)) (op n)).hom := by
  let : EssentiallySmall.{u + 1} W.ProEt := essentiallySmallSelf.{0, u, u + 1} _
  let : (ProEt.topology W).WEqualsLocallyBijective CommRingCat.{u + 1} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  have : Presheaf.IsLocallySurjective (ProEt.topology W) ((sheafToPresheaf _ _).map
      (((constantSheaf _ CommRingCat.{u + 1}).mapCone (adicQuotientRingCone d)).π.app (op n))) :=
    constantSheaf_map_isLocallySurjective (ProEt.topology W)
      ((adicQuotientRingCone d).π.app (op n)) Ideal.Quotient.mk_surjective
  have h := limit.lift_π ((constantSheaf (ProEt.topology W) CommRingCat.{u + 1}).mapCone
    (adicQuotientRingCone d)) (op n)
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac (ProEt.topology W)
    (congrArg (sheafToPresheaf _ _).map h)

variable {W V : Scheme.{u}} (f : W ⟶ V)

/-- The inverse image of the constant quotient tower is the constant quotient tower. -/
def proEtaleCoefficientTowerInverseImageIso :
    proEtaleCoefficientTower V (adicQuotientRingTower d) ⋙
        proEtaleSheafInverseImage f CommRingCat.{u + 1} ≅
      proEtaleCoefficientTower W (adicQuotientRingTower d) :=
  NatIso.ofComponents
    (fun n ↦ have := (proEtale_profinite_coefficient_inverse_image
      (adicQuotientRingTower d)).1 W V f n
      asIso ((proEtaleConstantComparison f).app ((adicQuotientRingTower d).obj n)))
    (fun a ↦ (Functor.whiskerLeft (adicQuotientRingTower d)
      (proEtaleConstantComparison f)).naturality a)

/-- The inverse image of the limit of the constant quotient tower is a limit. -/
def isLimitInverseImageLimitCone :
    IsLimit ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).mapCone
      (limit.cone (proEtaleCoefficientTower V (adicQuotientRingTower d)))) :=
  have := (proEtale_profinite_coefficient_inverse_image (adicQuotientRingTower d)).2.1 W V f
  (IsLimit.postcomposeHomEquiv (proEtaleCoefficientTowerInverseImageIso d f) _)
    (IsLimit.ofIsoLimit (limit.isLimit _)
      (Cone.ext (asIso (proEtaleProfiniteComparison f (adicQuotientRingTower d))) fun n ↦
        ((proEtale_profinite_coefficient_inverse_image
          (adicQuotientRingTower d)).2.2.1 W V f n).symm).symm)

/-- The inverse image of a limit cone over a diagram isomorphic to the constant quotient tower
is a limit cone. -/
def isLimitInverseImageMapCone {D : ℕᵒᵖ ⥤ Sheaf (ProEt.topology V) CommRingCat.{u + 1}}
    (e : D ≅ proEtaleCoefficientTower V (adicQuotientRingTower d)) {c : Cone D}
    (hc : IsLimit c) : IsLimit ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).mapCone c) :=
  have : PreservesLimit (proEtaleCoefficientTower V (adicQuotientRingTower d))
      (proEtaleSheafInverseImage f CommRingCat.{u + 1}) :=
    preservesLimit_of_preserves_limit_cone (limit.isLimit _) (isLimitInverseImageLimitCone d f)
  have : PreservesLimit D (proEtaleSheafInverseImage f CommRingCat.{u + 1}) :=
    preservesLimit_of_iso_diagram _ e.symm
  isLimitOfPreserves _ hc

/-- The inverse images of the projections of a limit cone over a diagram isomorphic to the
constant quotient tower are locally surjective. -/
theorem inverseImage_map_π_isLocallySurjective
    {D : ℕᵒᵖ ⥤ Sheaf (ProEt.topology V) CommRingCat.{u + 1}}
    (e : D ≅ proEtaleCoefficientTower V (adicQuotientRingTower d)) {c : Cone D}
    (hc : IsLimit c) (n : ℕ) :
    Presheaf.IsLocallySurjective (ProEt.topology W)
      ((proEtaleSheafInverseImage f CommRingCat.{u + 1}).map (c.π.app (op n))).hom := by
  let L := proEtaleSheafInverseImage f CommRingCat.{u + 1}
  let i := hc.conePointUniqueUpToIso (limit.isLimit D) ≪≫ HasLimit.isoOfNatIso e
  have hi : c.π.app (op n) = i.hom ≫ limit.π _ (op n) ≫ e.inv.app (op n) := by
    simp [i]
  have hP := proEtale_profinite_coefficient_inverse_image (adicQuotientRingTower d)
  have := hP.2.1 W V f
  have := hP.1 W V f (op n)
  have key : L.map (c.π.app (op n)) =
      (L.map i.hom ≫ proEtaleProfiniteComparison f (adicQuotientRingTower d)) ≫
        limit.π (proEtaleCoefficientTower W (adicQuotientRingTower d)) (op n) ≫
          inv ((proEtaleConstantComparison f).app ((adicQuotientRingTower d).obj (op n))) ≫
            L.map (e.inv.app (op n)) := by
    rw [hi, L.map_comp, L.map_comp, Category.assoc, reassoc_of% (hP.2.2.1 W V f (op n)),
      IsIso.hom_inv_id_assoc]
  have : Sheaf.IsLocallySurjective
      (limit.π (proEtaleCoefficientTower W (adicQuotientRingTower d)) (op n)) :=
    limit_π_proEtaleCoefficientTower_isLocallySurjective d W n
  have : Sheaf.IsLocallySurjective (L.map (c.π.app (op n))) := by
    rw [key]
    infer_instance
  exact this

/-- The constant quotient tower is the tower of constant quotient rings. -/
def proEtaleCoefficientTowerIsoAdicLisseRingSystem (W : Scheme.{u}) :
    proEtaleCoefficientTower W (adicQuotientRingTower d) ≅ adicLisseRingSystem W d.ideal :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun f ↦ (NatTrans.ofOpSequence
      (F := proEtaleCoefficientTower W (adicQuotientRingTower d))
      (G := adicLisseRingSystem W d.ideal) (fun _ ↦ 𝟙 _) (fun n ↦ by
        simp [proEtaleCoefficientTower, adicLisseRingSystem])).naturality f)

/-- The quotient coefficient diagram is the constant quotient tower. -/
def pbcAdicRingsIso (W : Scheme.{u}) :
    pbcAdicRings W d ≅ proEtaleCoefficientTower W (adicQuotientRingTower d) :=
  (pbcConstantSystemComparison W d).symm ≪≫
    (proEtaleCoefficientTowerIsoAdicLisseRingSystem d W).symm

/-- The inverse image of the quotient coefficient diagram is the constant quotient tower. -/
def pbcAdicRingsInverseImageIso :
    pbcAdicRings V d ⋙ adicTowerInverseImage f ≅
      proEtaleCoefficientTower W (adicQuotientRingTower d) :=
  Functor.isoWhiskerRight (pbcAdicRingsIso d V) _ ≪≫ proEtaleCoefficientTowerInverseImageIso d f

end Profinite

section Specific

variable {X Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y)
  {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- The double inverse image of the completed coefficient ring is the limit of the double
inverse images of the quotient rings. -/
def isLimitMapConeMapConePbcAdicRings :
    IsLimit ((adicTowerInverseImage h).mapCone
      ((adicTowerInverseImage g).mapCone (limit.cone (pbcAdicRings X d)))) :=
  isLimitInverseImageMapCone d h (pbcAdicRingsInverseImageIso d g)
    (isLimitInverseImageMapCone d g (pbcAdicRingsIso d X) (limit.isLimit _))

/-- The double inverse images of the projections of the completed coefficient ring are locally
surjective. -/
theorem isLocallySurjective_map_map_pbcAdicProjection (n : ℕ) :
    Presheaf.IsLocallySurjective (ProEt.topology Z)
      ((adicTowerInverseImage h).map
        ((adicTowerInverseImage g).map (pbcAdicProjection X d n))).hom :=
  inverseImage_map_π_isLocallySurjective d h (pbcAdicRingsInverseImageIso d g)
    (isLimitInverseImageMapCone d g (pbcAdicRingsIso d X) (limit.isLimit _)) n

end Specific

end AlgebraicGeometry.Scheme
