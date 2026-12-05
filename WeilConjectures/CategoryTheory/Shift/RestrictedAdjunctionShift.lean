/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import WeilConjectures.CategoryTheory.Shift.CommShiftExt

/-!
# Shifts and adjunctions between full subcategories

Two criteria for compatibility with shifts of transformations built from an adjunction between
full subcategories, which itself carries no shift:

* `NatTrans.CommShift.of_transpose`: a transformation `u : H ⟶ H ⋙ F ⋙ Exc` whose image under
  an equivalence is, up to an invertible counit and the counit of the equivalence, the
  transpose of a comparison `κ` through composite adjunctions commuting with shifts, commutes
  with shifts.
* `rightComposite_commShift`: for an adjunction transported along two equivalences
  `IX ≌ PX.FullSubcategory`, `IY ≌ PY.FullSubcategory` realized by reduction/limit adjunctions,
  if the unit of the subcategory adjunction commutes with shifts (after restriction along the
  equivalence), then the ambient comparison of the right adjoint commutes with its adjoint
  shift.
-/

@[expose] public noncomputable section

set_option synthInstance.maxSize 4096

open CategoryTheory Category Functor

namespace CategoryTheory

/-- A natural transformation commutes with shifts if, after whiskering with a faithful functor,
it agrees up to invertible transformations commuting with shifts with one commuting with
shifts. -/
theorem NatTrans.CommShift.of_whiskerRight_eq {I C D : Type*} [Category* I] [Category* C]
    [Category* D] [HasShift I ℤ] [HasShift C ℤ] [HasShift D ℤ]
    {H K : I ⥤ C} [H.CommShift ℤ] [K.CommShift ℤ] (u : H ⟶ K) (e : C ⥤ D) [e.CommShift ℤ]
    [e.Faithful] {A B : I ⥤ D} [A.CommShift ℤ] [B.CommShift ℤ]
    (α : A ⟶ H ⋙ e) (β : K ⋙ e ⟶ B) (ξ : A ⟶ B) [IsIso α] [IsIso β]
    [NatTrans.CommShift α ℤ] [NatTrans.CommShift β ℤ] [NatTrans.CommShift ξ ℤ]
    (h : α ≫ Functor.whiskerRight u e ≫ β = ξ) : NatTrans.CommShift u ℤ := by
  have hu : Functor.whiskerRight u e = inv α ≫ ξ ≫ inv β := by
    rw [← h]; simp
  have := NatTrans.CommShift.of_isIso α ℤ
  have := NatTrans.CommShift.of_isIso β ℤ
  have : NatTrans.CommShift (Functor.whiskerRight u e) ℤ := by
    rw [hu]; infer_instance
  exact NatTrans.CommShift.of_comp_faithful (h := this)

section Transpose

variable {I C₁ C₂ P₁ P₂ E₁ E₂ : Type*} [Category* I] [Category* C₁] [Category* C₂]
  [Category* P₁] [Category* P₂] [Category* E₁] [Category* E₂]
  (H : I ⥤ C₁) (cX : C₁ ≌ P₁) (cY : C₂ ≌ P₂)
  {iX : E₁ ⥤ P₁} {dX : P₁ ⥤ E₁} (adjX : iX ⊣ dX)
  {iY : E₂ ⥤ P₂} {dY : P₂ ⥤ E₂} (adjY : iY ⊣ dY)
  {S : E₁ ⥤ E₂} {R : E₂ ⥤ E₁} (adjG : S ⊣ R)
  (T : P₁ ⥤ P₂) (κ : dX ⋙ S ⋙ iY ⟶ T)

/-- The transpose through `S ⋙ iY ⊣ dY ⋙ R` of `κ`, followed by `iX`. -/
def transposeComparison :
    dX ⋙ iX ⟶ T ⋙ cY.inverse ⋙ cY.functor ⋙ (dY ⋙ R ⋙ iX) :=
  Functor.whiskerRight ((Functor.rightUnitor dX).inv ≫
      Functor.whiskerLeft dX (adjG.comp adjY).unit ≫
      (Functor.associator dX (S ⋙ iY) (dY ⋙ R)).inv ≫
      Functor.whiskerRight (κ ≫ (Functor.rightUnitor T).inv ≫
        Functor.whiskerLeft T cY.counitIso.inv) (dY ⋙ R)) iX ≫
    (Functor.associator (T ⋙ (cY.inverse ⋙ cY.functor)) (dY ⋙ R) iX).hom ≫
    (Functor.associator T (cY.inverse ⋙ cY.functor) ((dY ⋙ R) ⋙ iX)).hom ≫
    Functor.whiskerLeft T (Functor.associator cY.inverse cY.functor ((dY ⋙ R) ⋙ iX)).hom ≫
    Functor.whiskerLeft T (Functor.whiskerLeft cY.inverse
      (Functor.whiskerLeft cY.functor (Functor.associator dY R iX).hom))

theorem transposeComparison_app (Q : P₁) :
    (transposeComparison (iX := iX) cY adjY adjG T κ).app Q =
      iX.map (adjG.homEquiv _ _ (adjY.unit.app (S.obj (dX.obj Q)) ≫
        dY.map (κ.app Q ≫ cY.counitIso.inv.app (T.obj Q)))) := by
  simp [transposeComparison, Adjunction.homEquiv_unit]


variable [HasShift I ℤ] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift P₁ ℤ] [HasShift P₂ ℤ]
  [HasShift E₁ ℤ] [HasShift E₂ ℤ] [H.CommShift ℤ]
  [cX.functor.CommShift ℤ] [cX.inverse.CommShift ℤ]
  [cY.functor.CommShift ℤ] [cY.inverse.CommShift ℤ]
  [NatTrans.CommShift cX.counitIso.hom ℤ] [NatTrans.CommShift cY.counitIso.hom ℤ]
  [iX.CommShift ℤ] [dX.CommShift ℤ] [adjX.CommShift ℤ]
  [iY.CommShift ℤ] [dY.CommShift ℤ] [adjY.CommShift ℤ]
  [S.CommShift ℤ] [R.CommShift ℤ] [adjG.CommShift ℤ]
  [T.CommShift ℤ] [NatTrans.CommShift κ ℤ]

theorem transposeComparison_commShift :
    NatTrans.CommShift (transposeComparison (iX := iX) cY adjY adjG T κ) ℤ := by
  have : NatTrans.CommShift cY.counitIso.inv ℤ := inferInstance
  have h1 : NatTrans.CommShift (adjG.comp adjY).unit ℤ := inferInstance
  have h2 : NatTrans.CommShift (Functor.whiskerLeft dX (adjG.comp adjY).unit) ℤ := inferInstance
  have h3 : NatTrans.CommShift (Functor.associator dX (S ⋙ iY) (dY ⋙ R)).inv ℤ := inferInstance
  have h4 : NatTrans.CommShift (κ ≫ (Functor.rightUnitor T).inv ≫
      Functor.whiskerLeft T cY.counitIso.inv) ℤ := inferInstance
  dsimp only [transposeComparison]
  infer_instance

/-- A transformation `u : H ⟶ H ⋙ F ⋙ Exc`, with `F = cX ⋙ T ⋙ cY⁻¹` and
`Exc = cY ⋙ (dY ⋙ R ⋙ iX) ⋙ cX⁻¹`, whose image under `cX` is the transpose of `κ` up to the
counits of `iX ⊣ dX` (invertible on the relevant objects) and of `cX`, commutes with
shifts. -/
theorem NatTrans.CommShift.of_transpose
    (u : H ⟶ H ⋙ (cX.functor ⋙ T ⋙ cY.inverse) ⋙
      (cY.functor ⋙ (dY ⋙ R ⋙ iX) ⋙ cX.inverse))
    (hε : ∀ K, IsIso (adjX.counit.app (cX.functor.obj (H.obj K))))
    (hu : ∀ K, adjX.counit.app (cX.functor.obj (H.obj K)) ≫ cX.functor.map (u.app K) ≫
      cX.counitIso.hom.app ((dY ⋙ R ⋙ iX).obj (cY.functor.obj
        (cY.inverse.obj (T.obj (cX.functor.obj (H.obj K)))))) =
      iX.map (adjG.homEquiv _ _ (adjY.unit.app (S.obj (dX.obj (cX.functor.obj (H.obj K)))) ≫
        dY.map (κ.app (cX.functor.obj (H.obj K)) ≫
          cY.counitIso.inv.app (T.obj (cX.functor.obj (H.obj K))))))) :
    NatTrans.CommShift u ℤ := by
  have := transposeComparison_commShift (iX := iX) cY adjY adjG T κ
  let α : (H ⋙ cX.functor) ⋙ dX ⋙ iX ⟶ H ⋙ cX.functor :=
    Functor.whiskerLeft (H ⋙ cX.functor) adjX.counit ≫ (Functor.rightUnitor _).hom
  let γ : (cY.functor ⋙ (dY ⋙ R ⋙ iX) ⋙ cX.inverse) ⋙ cX.functor ⟶
      cY.functor ⋙ (dY ⋙ R ⋙ iX) :=
    (Functor.associator cY.functor ((dY ⋙ R ⋙ iX) ⋙ cX.inverse) cX.functor).hom ≫
      Functor.whiskerLeft cY.functor
        ((Functor.associator (dY ⋙ R ⋙ iX) cX.inverse cX.functor).hom ≫
          Functor.whiskerLeft (dY ⋙ R ⋙ iX) cX.counitIso.hom ≫
          (Functor.rightUnitor (dY ⋙ R ⋙ iX)).hom)
  let β : (H ⋙ (cX.functor ⋙ T ⋙ cY.inverse) ⋙
      (cY.functor ⋙ (dY ⋙ R ⋙ iX) ⋙ cX.inverse)) ⋙ cX.functor ⟶
      (H ⋙ cX.functor) ⋙ T ⋙ cY.inverse ⋙ cY.functor ⋙ (dY ⋙ R ⋙ iX) :=
    (Functor.associator H ((cX.functor ⋙ T ⋙ cY.inverse) ⋙
        (cY.functor ⋙ (dY ⋙ R ⋙ iX) ⋙ cX.inverse)) cX.functor).hom ≫
      Functor.whiskerLeft H ((Functor.associator (cX.functor ⋙ T ⋙ cY.inverse)
          (cY.functor ⋙ (dY ⋙ R ⋙ iX) ⋙ cX.inverse) cX.functor).hom ≫
        (Functor.associator cX.functor (T ⋙ cY.inverse)
          ((cY.functor ⋙ (dY ⋙ R ⋙ iX) ⋙ cX.inverse) ⋙ cX.functor)).hom ≫
        Functor.whiskerLeft cX.functor ((Functor.associator T cY.inverse
          ((cY.functor ⋙ (dY ⋙ R ⋙ iX) ⋙ cX.inverse) ⋙ cX.functor)).hom ≫
          Functor.whiskerLeft T (Functor.whiskerLeft cY.inverse γ))) ≫
      (Functor.associator H cX.functor (T ⋙ cY.inverse ⋙ cY.functor ⋙ (dY ⋙ R ⋙ iX))).inv
  have : IsIso α := by
    have : ∀ K, IsIso (α.app K) := fun K ↦ by
      dsimp [α]; rw [Category.comp_id]; exact hε K
    exact NatIso.isIso_of_isIso_app α
  have : IsIso β := by
    have : ∀ K, IsIso (β.app K) := fun K ↦ by
      dsimp [β, γ]
      simp only [Category.id_comp, Category.comp_id]
      infer_instance
    exact NatIso.isIso_of_isIso_app β
  have : NatTrans.CommShift α ℤ := by dsimp only [α]; infer_instance
  have : NatTrans.CommShift γ ℤ := by dsimp only [γ]; infer_instance
  have : NatTrans.CommShift β ℤ := by dsimp only [β]; infer_instance
  refine NatTrans.CommShift.of_whiskerRight_eq u cX.functor α β
    (Functor.whiskerLeft (H ⋙ cX.functor) (transposeComparison (iX := iX) cY adjY adjG T κ)) ?_
  ext K
  have := hu K
  simp only [α, β, γ, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, rightUnitor_hom_app,
    associator_hom_app, associator_inv_app, transposeComparison_app, comp_obj,
    Category.comp_id, Category.id_comp, Category.assoc] at this ⊢
  simpa using this

end Transpose

section Realized

variable {IX IY AX AY C₁ C₂ : Type*} [Category* IX] [Category* IY] [Category* AX]
  [Category* AY] [Category* C₁] [Category* C₂]
  {jX : IX ⥤ AX} {jY : IY ⥤ AY}
  {redX : AX ⥤ C₁} {limX : C₁ ⥤ AX} (adjX : redX ⊣ limX)
  {redY : AY ⥤ C₂} {limY : C₂ ⥤ AY} (adjY : redY ⊣ limY)
  {PX : ObjectProperty C₁} {PY : ObjectProperty C₂}
  (eX : IX ≌ PX.FullSubcategory) (eY : IY ≌ PY.FullSubcategory)
  (ρX : eX.functor ⋙ PX.ι ≅ jX ⋙ redX) (limIsoX : eX.inverse ⋙ jX ≅ PX.ι ⋙ limX)
  (ρY : eY.functor ⋙ PY.ι ≅ jY ⋙ redY) (limIsoY : eY.inverse ⋙ jY ≅ PY.ι ⋙ limY)
  {F : C₁ ⥤ C₂} {Exc : C₂ ⥤ C₁}
  {hF : ∀ M : PX.FullSubcategory, PY (F.obj M.obj)}
  {hG : ∀ N : PY.FullSubcategory, PX (Exc.obj N.obj)}
  (a : PY.lift (PX.ι ⋙ F) hF ⊣ PX.lift (PY.ι ⋙ Exc) hG)

/-- The unit of the subcategory adjunction, restricted along `eX`. -/
def restrictedUnit : eX.functor ⋙ PX.ι ⟶ (eX.functor ⋙ PX.ι) ⋙ F ⋙ Exc where
  app K := (a.unit.app (eX.functor.obj K)).hom
  naturality _ _ g := congrArg InducedCategory.Hom.hom
    (a.unit.naturality (eX.functor.map g))

/-- The composite adjunction transported along `eX` and `eY`. -/
def compAdjunction :
    eX.functor ⋙ PY.lift (PX.ι ⋙ F) hF ⋙ eY.inverse ⊣
      eY.functor ⋙ PX.lift (PY.ι ⋙ Exc) hG ⋙ eX.inverse :=
  (eX.toAdjunction.comp a).comp eY.symm.toAdjunction

/-- The ambient comparison of the left adjoint of the composite adjunction. -/
def leftComparison :
    (eX.functor ⋙ PY.lift (PX.ι ⋙ F) hF ⋙ eY.inverse) ⋙ jY ≅
      jX ⋙ redX ⋙ F ⋙ limY :=
  isoWhiskerLeft (eX.functor ⋙ PY.lift (PX.ι ⋙ F) hF) limIsoY ≪≫ isoWhiskerRight ρX (F ⋙ limY)

/-- The ambient comparison of the right adjoint of the composite adjunction. -/
def rightComparison :
    (eY.functor ⋙ PX.lift (PY.ι ⋙ Exc) hG ⋙ eX.inverse) ⋙ jX ≅
      jY ⋙ redY ⋙ Exc ⋙ limX :=
  isoWhiskerLeft (eY.functor ⋙ PX.lift (PY.ι ⋙ Exc) hG) limIsoX ≪≫
    isoWhiskerRight ρY (Exc ⋙ limX)

variable (hunit : ∀ K, jX.map (eX.unitIso.hom.app K) ≫ limIsoX.hom.app (eX.functor.obj K) ≫
    limX.map (ρX.hom.app K) = adjX.unit.app (jX.obj K))
  (hcounit : ∀ N, ρY.hom.app (eY.inverse.obj N) ≫ redY.map (limIsoY.hom.app N) ≫
    adjY.counit.app N.obj = PY.ι.map (eY.counitIso.hom.app N))

/-- The reduction of the left comparison followed by the counit, as a transformation
`L ⋙ jY ⋙ redY ⟶ (eX ⋙ ι) ⋙ F`. -/
def counitComparison :
    (eX.functor ⋙ PY.lift (PX.ι ⋙ F) hF ⋙ eY.inverse) ⋙ jY ⋙ redY ⟶
      (eX.functor ⋙ PX.ι) ⋙ F :=
  (Functor.associator _ jY redY).inv ≫
    Functor.whiskerRight (leftComparison eX eY ρX limIsoY).hom redY ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft jX (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft jX (Functor.whiskerLeft redX (Functor.associator _ _ _).hom) ≫
    Functor.whiskerLeft jX (Functor.whiskerLeft redX (Functor.whiskerLeft F adjY.counit)) ≫
    Functor.whiskerLeft jX (Functor.whiskerLeft redX (Functor.rightUnitor F).hom) ≫
    (Functor.associator jX redX F).inv ≫ Functor.whiskerRight ρX.inv F

include hcounit in
theorem counitComparison_app (K : IX) :
    (counitComparison adjY eX eY ρX limIsoY).app K =
      ρY.inv.app _ ≫ (eY.counitIso.hom.app
        ((PY.lift (PX.ι ⋙ F) hF).obj (eX.functor.obj K))).hom := by
  have h := hcounit ((PY.lift (PX.ι ⋙ F) hF).obj (eX.functor.obj K))
  have h' : (eY.counitIso.hom.app ((PY.lift (PX.ι ⋙ F) hF).obj (eX.functor.obj K))).hom = _ :=
    h.symm
  rw [h', Iso.inv_hom_id_app_assoc]
  have hn := adjY.counit.naturality (F.map (ρX.hom.app K))
  simp only [Functor.comp_map, Functor.id_map] at hn
  simp only [counitComparison, leftComparison, NatTrans.comp_app, whiskerLeft_app,
    whiskerRight_app, associator_hom_app, associator_inv_app, rightUnitor_hom_app,
    Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, Functor.map_comp, Category.assoc,
    Category.id_comp, comp_obj]
  erw [reassoc_of% hn]
  simp

variable [HasShift IX ℤ] [HasShift IY ℤ] [HasShift AX ℤ] [HasShift AY ℤ] [HasShift C₁ ℤ]
  [HasShift C₂ ℤ] [jX.CommShift ℤ] [jY.CommShift ℤ] [jX.Full] [jX.Faithful] [jY.Full] [jY.Faithful]
  [redX.CommShift ℤ] [limX.CommShift ℤ] [redY.CommShift ℤ] [limY.CommShift ℤ]
  [adjX.CommShift ℤ] [adjY.CommShift ℤ] [F.CommShift ℤ] [Exc.CommShift ℤ]

include hunit hcounit in
/-- If the restricted unit commutes with shifts, then for the shift of the left adjoint
transported along `leftComparison`, the comparison `rightComparison` commutes with the adjoint
shift of the right adjoint. -/
theorem rightComparison_commShift
    (hu : letI : (eX.functor ⋙ PX.ι).CommShift ℤ := Functor.CommShift.ofIso ρX.symm ℤ
      NatTrans.CommShift (restrictedUnit eX a) ℤ) :
    letI := Functor.CommShift.ofComp (leftComparison (hF := hF) eX eY ρX limIsoY) ℤ
    letI := (compAdjunction eX eY a).rightAdjointCommShift ℤ
    NatTrans.CommShift (rightComparison (hG := hG) eX eY limIsoX ρY).hom ℤ := by
  let : (eX.functor ⋙ PX.ι).CommShift ℤ := Functor.CommShift.ofIso ρX.symm ℤ
  have : NatTrans.CommShift ρX.symm.hom ℤ := Functor.CommShift.ofIso_compatibility ρX.symm ℤ
  have : NatTrans.CommShift ρX.inv ℤ := this
  let sL := Functor.CommShift.ofComp (leftComparison (hF := hF) eX eY ρX limIsoY) ℤ
  have : NatTrans.CommShift (leftComparison (hF := hF) eX eY ρX limIsoY).hom ℤ :=
    Functor.CommShift.ofComp_compatibility _ ℤ
  let τ := Functor.CommShift.ofComp (rightComparison (hG := hG) eX eY limIsoX ρY) ℤ
  have hR : NatTrans.CommShift (rightComparison (hG := hG) eX eY limIsoX ρY).hom ℤ :=
    Functor.CommShift.ofComp_compatibility _ ℤ
  -- the counit comparison is invertible and commutes with shifts
  let μ := counitComparison (hF := hF) adjY eX eY ρX limIsoY
  have : NatTrans.CommShift μ ℤ := by dsimp only [μ, counitComparison]; infer_instance
  have : IsIso μ := by
    have : ∀ K, IsIso (μ.app K) := fun K ↦ by
      rw [counitComparison_app _ _ _ _ _ _ hcounit]; infer_instance
    exact NatIso.isIso_of_isIso_app μ
  have := NatTrans.CommShift.of_isIso μ ℤ
  have := hu
  -- the image of the unit of the composite adjunction under `jX`
  let Θ : 𝟭 IX ⋙ jX ⟶ ((eX.functor ⋙ PY.lift (PX.ι ⋙ F) hF ⋙ eY.inverse) ⋙
      (eY.functor ⋙ PX.lift (PY.ι ⋙ Exc) hG ⋙ eX.inverse)) ⋙ jX :=
    (Functor.leftUnitor jX).hom ≫ (Functor.rightUnitor jX).inv ≫ Functor.whiskerLeft jX adjX.unit ≫
      (Functor.associator jX redX limX).inv ≫ Functor.whiskerRight ρX.inv limX ≫
      Functor.whiskerRight (restrictedUnit eX a ≫ (Functor.associator _ F Exc).inv ≫
        Functor.whiskerRight (inv μ) Exc) limX ≫
      (Functor.associator _ Exc limX).hom ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (eX.functor ⋙ PY.lift (PX.ι ⋙ F) hF ⋙ eY.inverse)
        ((Functor.associator jY redY _).hom ≫
          (rightComparison (hG := hG) eX eY limIsoX ρY).inv) ≫
      (Functor.associator _ _ _).inv
  have hΘ : NatTrans.CommShift Θ ℤ := by dsimp only [Θ]; infer_instance
  have hΘeq : Functor.whiskerRight (compAdjunction eX eY a).unit jX = Θ := by
    ext K
    have hinv : inv (μ.app K) = (eY.counitIso.inv.app
        ((PY.lift (PX.ι ⋙ F) hF).obj (eX.functor.obj K))).hom ≫ ρY.hom.app _ := by
      apply IsIso.inv_eq_of_hom_inv_id
      rw [counitComparison_app _ _ _ _ _ _ hcounit]
      rw [Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom_assoc, Iso.hom_inv_id_app]
      simp
    have h1 : jX.map (eX.unitIso.hom.app K) = adjX.unit.app (jX.obj K) ≫
        limX.map (ρX.inv.app K) ≫ limIsoX.inv.app (eX.functor.obj K) := by
      rw [← hunit K]; simp
    have h2 : ∀ {M M' : PX.FullSubcategory} (g : M ⟶ M'), jX.map (eX.inverse.map g) =
        limIsoX.hom.app M ≫ limX.map g.hom ≫ limIsoX.inv.app M' := by
      intro M M' g
      rw [← cancel_mono (limIsoX.hom.app M')]
      simpa using limIsoX.hom.naturality g
    simp only [Functor.whiskerRight_app, compAdjunction, Adjunction.comp_unit_app,
      Equivalence.toAdjunction_unit, Functor.map_comp, h1, h2]
    simp only [Θ, NatTrans.comp_app, restrictedUnit, rightComparison]
    simp only [comp_obj, id_obj, ObjectProperty.ι_obj, ObjectProperty.lift_obj_obj, assoc,
      Iso.inv_hom_id_app_assoc, Equivalence.symm_unit, Functor.comp_map, ObjectProperty.lift_map,
      ObjectProperty.ι_map, leftUnitor_hom_app, rightUnitor_inv_app, whiskerLeft_app,
      associator_inv_app, whiskerRight_app, whiskerRight_comp, whiskerRight_twice,
      NatTrans.comp_app, map_id, associator_hom_app, NatIso.isIso_inv_app, Functor.map_inv, comp_id,
      id_comp, Iso.trans_inv, isoWhiskerRight_inv, isoWhiskerLeft_inv, whiskerLeft_comp,
      whiskerLeft_twice]
    rw [h2, ← Functor.map_inv, ← Functor.map_inv, hinv]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]
    rw [← limX.map_comp_assoc (Exc.map (ρY.hom.app _)), ← Exc.map_comp, Iso.hom_inv_id_app,
      Exc.map_id, limX.map_id, Category.id_comp]
    rfl
  have hunitc : NatTrans.CommShift (compAdjunction eX eY a).unit ℤ := by
    have : NatTrans.CommShift (Functor.whiskerRight (compAdjunction eX eY a).unit jX) ℤ := by
      rw [hΘeq]; exact hΘ
    exact NatTrans.CommShift.of_comp_faithful (h := this)
  have hadj : (compAdjunction eX eY a).CommShift ℤ :=
    Adjunction.CommShift.mk' _ _ hunitc
  have heq : τ = (compAdjunction eX eY a).rightAdjointCommShift ℤ := by
    apply Functor.commShift_ext
    intro n
    refine Adjunction.CommShift.compatibilityUnit_unique_right (compAdjunction eX eY a)
      ((eX.functor ⋙ PY.lift (PX.ι ⋙ F) hF ⋙ eY.inverse).commShiftIso n) _ _ ?_
      (Adjunction.RightAdjointCommShift.compatibilityUnit_iso _ n)
    intro K
    rw [← Adjunction.unit_app_commShiftIso_hom_app (compAdjunction eX eY a) ℤ n K,
      Functor.commShiftIso_comp_hom_app]
  rw [← heq]
  exact hR

end Realized

end CategoryTheory
