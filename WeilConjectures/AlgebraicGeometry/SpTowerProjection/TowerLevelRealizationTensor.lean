/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicRealizationTensorComplex
public import WeilConjectures.PoincareDuality.Biduality.EtaleReadingHomTensor
public import WeilConjectures.CategoryTheory.RingedSignedTensor.RingedTensorSignedCancellation
public import WeilConjectures.Algebra.Category.ModuleCat.Presheaf.ProEtaleSheafificationTensorComparison
public import WeilConjectures.AlgebraicGeometry.Sf.SfIntrinsicRealizationTransport
public import WeilConjectures.AlgebraicGeometry.SemilinearSystemModels

/-!
# The realization of finite coefficients is compatible with tensor products

The canonical realization `finiteCoefficientIntrinsicRealization T A` of pro-étale sheaves of
`A`-modules as modules over the constant ring sheaf commutes with ordinary tensor products, and
this is the ordinary input for the derived tensor compatibility of the level equivalences.

## Main statements

* `AlgebraicGeometry.ProEtale.nonempty_finiteCoefficientIntrinsicRealization_tensorIso`
* `AlgebraicGeometry.ProEtale.exists_finiteCoefficientIntrinsicRealization_tensorIso_pure`: the
  comparison can be chosen to send pure tensors to pure tensors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.ProEtale

private noncomputable instance constModuleMonoidal' (T : Scheme.{u}) (A : Type u) [CommRing A] :
    MonoidalCategory (PresheafOfModules.{u + 1}
      ((Functor.const T.ProEtᵒᵖ).obj (RingCat.of (ULift.{u + 1, u} A)))) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModules.{u + 1}
    (((Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of (ULift.{u + 1, u} A))) ⋙
      forget₂ CommRingCat RingCat)))

private theorem moduleSheafificationUnit_isIso'
    (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]
    (P : T.ProEtᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1, u} A)) :
    let E := finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)
    let S := PresheafOfModules.sheafification.{u + 1} (finiteCoefficientIntrinsicScalarMap T A)
    IsIso (S.map (E.map (toSheafify (Scheme.ProEt.topology T) P))) := by
  dsimp only
  rw [← MorphismProperty.isomorphisms.iff]
  change ((MorphismProperty.isomorphisms _).inverseImage
    (PresheafOfModules.sheafification.{u + 1} (finiteCoefficientIntrinsicScalarMap T A))) _
  rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
  change (Scheme.ProEt.topology T).W
    (Functor.whiskerRight (toSheafify (Scheme.ProEt.topology T) P)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) AddCommGrpCat.{u + 1}))
  let : (Scheme.ProEt.topology T).PreservesSheafification
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) AddCommGrpCat.{u + 1}) :=
    Sheaf.preservesSheafification_of_adjunction _
      (ModuleCat.forget₂CoinduceAdj (ULift.{u + 1, u} A))
  exact (Scheme.ProEt.topology T).W_of_preservesSheafification _ _
    ((Scheme.ProEt.topology T).W_toSheafify P)

/-- The canonical realization of finite coefficients commutes with ordinary tensor products:
`F(M ⊗ N) ≅ F M ⊗ F N` naturally in `M` and `N`. -/
theorem nonempty_finiteCoefficientIntrinsicRealization_tensorIso (T : Scheme.{u}) (A : Type u)
    [CommRing A] [Finite A] :
    let F := finiteCoefficientIntrinsicRealization T A
    letI := SheafOfModules.monoidalCategory (Scheme.proEtaleConstantRing T A)
    Nonempty (tensor _ ⋙ F ≅ F.prod F ⋙ tensor _) := by
  let J := Scheme.ProEt.topology T
  let B := ModuleCat.{u + 1} (ULift.{u + 1, u} A)
  let E := finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)
  let S := PresheafOfModules.sheafification.{u + 1} (finiteCoefficientIntrinsicScalarMap T A)
  let U := sheafToPresheaf J B
  let L := presheafToSheaf J B
  let F := finiteCoefficientIntrinsicRealization T A
  let := SheafOfModules.monoidalCategory (Scheme.proEtaleConstantRing T A)
  let t : E ⋙ S ⟶ L ⋙ F :=
    Functor.whiskerRight (sheafificationAdjunction J B).unit (E ⋙ S)
  have : IsIso t := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro P
    exact moduleSheafificationUnit_isIso' T A P
  let h : E ⋙ S ≅ L ⋙ F := asIso t
  let c := asIso (sheafificationAdjunction J B).counit
  let e : U.prod U ⋙ tensor _ ⋙ L ≅ tensor _ :=
    Functor.isoWhiskerLeft (U.prod U) (Functor.Monoidal.μNatIso L).symm ≪≫
      Functor.isoWhiskerRight (NatIso.prod c c) (tensor _)
  let eE : tensor _ ⋙ E ≅ E.prod E ⋙ tensor _ := Iso.refl _
  obtain ⟨eS, _⟩ := PresheafOfModules.exists_sheafificationTensorIso_proEtaleUniverses
    (O := (Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of (ULift.{u + 1, u} A)))
    (finiteCoefficientIntrinsicScalarMap T A)
  exact ⟨(Functor.isoWhiskerRight e F).symm ≪≫
    Functor.isoWhiskerLeft (U.prod U ⋙ tensor _) h.symm ≪≫
    Functor.isoWhiskerLeft (U.prod U) (Functor.isoWhiskerRight eE S) ≪≫
    Functor.isoWhiskerLeft ((U ⋙ E).prod (U ⋙ E)) eS.symm⟩


/-- The sheafification of a tensor product, on pure tensors: for sheaves `M`, `N`, the
section `μ (x ⊗ y)` of `M ⊗ N` is sent by the inverse of the tensorator of sheafification and
the counits to the sheafification of `x ⊗ y`. -/
theorem sheafToPresheaf_μ_comp_map_inv {C : Type*} [Category* C] (J : GrothendieckTopology C)
    (A : Type*) [Category* A] [MonoidalCategory A] [(J.W (A := A)).IsMonoidal]
    [HasWeakSheafify J A] (M N : Sheaf J A) :
    letI := Sheaf.monoidalCategory J A
    Functor.LaxMonoidal.μ (sheafToPresheaf J A) M N ≫ (sheafToPresheaf J A).map
      (((asIso (sheafificationAdjunction J A).counit).inv.app M ⊗ₘ
        (asIso (sheafificationAdjunction J A).counit).inv.app N) ≫
        Functor.LaxMonoidal.μ (presheafToSheaf J A) M.obj N.obj) =
      (sheafificationAdjunction J A).unit.app (M.obj ⊗ N.obj) := by
  let := Sheaf.monoidalCategory J A
  rw [Adjunction.IsMonoidal.leftAdjoint_μ (adj := sheafificationAdjunction J A),
    Category.assoc, ← Functor.map_comp]
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
    asIso_inv, IsIso.hom_inv_id,
    NatTrans.id_app, NatTrans.id_app]
  erw [id_tensorHom_id, Category.id_comp,
    Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl


/-- **The realization tensor comparison on pure tensors.** The canonical realization of finite
coefficients commutes with ordinary tensor products by an isomorphism sending the realization of
a pure tensor `x ⊗ y` to the pure tensor of the realizations of `x` and `y`. -/
theorem exists_finiteCoefficientIntrinsicRealization_tensorIso_pure (T : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A] :
    ∃ t : tensor _ ⋙ finiteCoefficientIntrinsicRealization T A ≅
        (finiteCoefficientIntrinsicRealization T A).prod
          (finiteCoefficientIntrinsicRealization T A) ⋙
          @tensor _ _ (SheafOfModules.monoidalCategory (Scheme.proEtaleConstantRing T A)),
      ∀ (M N : Sheaf (Scheme.ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
        (U : T.ProEtᵒᵖ) (x : M.obj.obj U) (y : N.obj.obj U),
        (t.hom.app (M, N)).val.app U (Scheme.sfIntrinsicRealizationUnit T A (M ⊗ N) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y))) =
        WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1}
          (Scheme.ProEt.topology T) (Scheme.proEtaleConstantRing T A)
          ((finiteCoefficientIntrinsicRealization T A).obj M)
          ((finiteCoefficientIntrinsicRealization T A).obj N) U
          (Scheme.sfIntrinsicRealizationUnit T A M U x)
          (Scheme.sfIntrinsicRealizationUnit T A N U y) := by
  let J := Scheme.ProEt.topology T
  let B := ModuleCat.{u + 1} (ULift.{u + 1, u} A)
  let E := finiteCoefficientModulePresheaf T.ProEt (ULift.{u + 1, u} A)
  let S := PresheafOfModules.sheafification.{u + 1} (finiteCoefficientIntrinsicScalarMap T A)
  let Usp := sheafToPresheaf J B
  let L := presheafToSheaf J B
  let F := finiteCoefficientIntrinsicRealization T A
  let := SheafOfModules.monoidalCategory (Scheme.proEtaleConstantRing T A)
  let adjS := PresheafOfModules.sheafificationAdjunction.{u + 1, u, u + 1, u + 1}
    (finiteCoefficientIntrinsicScalarMap T A)
  let t : E ⋙ S ⟶ L ⋙ F :=
    Functor.whiskerRight (sheafificationAdjunction J B).unit (E ⋙ S)
  have : IsIso t := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro P
    exact moduleSheafificationUnit_isIso' T A P
  let h : E ⋙ S ≅ L ⋙ F := asIso t
  let c := asIso (sheafificationAdjunction J B).counit
  let e : Usp.prod Usp ⋙ tensor _ ⋙ L ≅ tensor _ :=
    Functor.isoWhiskerLeft (Usp.prod Usp) (Functor.Monoidal.μNatIso L).symm ≪≫
      Functor.isoWhiskerRight (NatIso.prod c c) (tensor _)
  let eE : tensor _ ⋙ E ≅ E.prod E ⋙ tensor _ := Iso.refl _
  obtain ⟨eS, heS⟩ := PresheafOfModules.exists_sheafificationTensorIso_proEtaleUniverses
    (O := (Functor.const T.ProEtᵒᵖ).obj (CommRingCat.of (ULift.{u + 1, u} A)))
    (finiteCoefficientIntrinsicScalarMap T A)
  let Φ : tensor _ ⋙ F ≅ F.prod F ⋙ tensor _ := (Functor.isoWhiskerRight e F).symm ≪≫
    Functor.isoWhiskerLeft (Usp.prod Usp ⋙ tensor _) h.symm ≪≫
    Functor.isoWhiskerLeft (Usp.prod Usp) (Functor.isoWhiskerRight eE S) ≪≫
    Functor.isoWhiskerLeft ((Usp ⋙ E).prod (Usp ⋙ E)) eS.symm
  refine ⟨Φ, ?_⟩
  intro M N U x y
  -- the realization unit is natural
  have hnat {P Q : Sheaf J B} (g : P ⟶ Q) (z : P.obj.obj U) :
      (F.map g).val.app U (Scheme.sfIntrinsicRealizationUnit T A P U z) =
        Scheme.sfIntrinsicRealizationUnit T A Q U (g.hom.app U z) :=
    (congrArg (fun k ↦ k.app U z) (adjS.unit.naturality (E.map g.hom))).symm
  -- the inverse of `e` on pure tensors
  have h1 : (e.inv.app (M, N)).hom.app U
      ((Functor.LaxMonoidal.μ (sheafToPresheaf J B) M N).app U (x ⊗ₜ y)) =
      ((sheafificationAdjunction J B).unit.app (M.obj ⊗ N.obj)).app U (x ⊗ₜ y) :=
    congrArg (fun k ↦ k.app U (x ⊗ₜ y)) (sheafToPresheaf_μ_comp_map_inv J B M N)
  -- the inverse of `h` on sheafified sections
  have h2 (P : T.ProEtᵒᵖ ⥤ B) (w : P.obj U) :
      (h.inv.app P).val.app U (Scheme.sfIntrinsicRealizationUnit T A (L.obj P) U
        (((sheafificationAdjunction J B).unit.app P).app U w)) =
      (adjS.unit.app (E.obj P)).app U w := by
    have hh : (h.hom.app P).val.app U ((adjS.unit.app (E.obj P)).app U w) =
        Scheme.sfIntrinsicRealizationUnit T A (L.obj P) U
          (((sheafificationAdjunction J B).unit.app P).app U w) :=
      (congrArg (fun k ↦ k.app U w)
        (adjS.unit.naturality (E.map ((sheafificationAdjunction J B).unit.app P)))).symm
    rw [← hh]
    exact congrArg (fun k ↦ k.val.app U ((adjS.unit.app (E.obj P)).app U w)) (h.hom_inv_id_app P)
  have key (z : ((F.obj (M ⊗ N)).val.obj U)) : (Φ.hom.app (M, N)).val.app U z =
      (eS.inv.app (E.obj (Usp.obj M), E.obj (Usp.obj N))).val.app U
        ((S.map (eE.hom.app (Usp.obj M, Usp.obj N))).val.app U
          ((h.inv.app (Usp.obj M ⊗ Usp.obj N)).val.app U
            ((F.map (e.inv.app (M, N))).val.app U z))) := rfl
  have hE : S.map (eE.hom.app (Usp.obj M, Usp.obj N)) = 𝟙 _ := S.map_id _
  refine (key _).trans ?_
  have s1 := (hnat (e.inv.app (M, N))
    ((Functor.LaxMonoidal.μ (sheafToPresheaf J B) M N).app U (x ⊗ₜ y))).trans
      (congrArg (Scheme.sfIntrinsicRealizationUnit T A _ U) h1)
  refine (congrArg (fun z ↦ (eS.inv.app (E.obj (Usp.obj M), E.obj (Usp.obj N))).val.app U
    ((S.map (eE.hom.app (Usp.obj M, Usp.obj N))).val.app U
      ((h.inv.app (Usp.obj M ⊗ Usp.obj N)).val.app U z))) s1).trans ?_
  refine (congrArg (fun z ↦ (eS.inv.app (E.obj (Usp.obj M), E.obj (Usp.obj N))).val.app U
    ((S.map (eE.hom.app (Usp.obj M, Usp.obj N))).val.app U z)) (h2 _ (x ⊗ₜ y))).trans ?_
  have hE : S.map (eE.hom.app (Usp.obj M, Usp.obj N)) = 𝟙 _ := S.map_id _
  rw [hE]
  exact heS (E.obj (Usp.obj M)) (E.obj (Usp.obj N)) U x y

end AlgebraicGeometry.ProEtale
