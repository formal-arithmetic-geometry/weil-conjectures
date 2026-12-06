/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenStrictMateIdentification
public import WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenExtensionZeroExchange
public import WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenScalarUnitMate
public import WeilConjectures.AlgebraicGeometry.Completed.Open.CompletedOpenLimitMapScalarOpen

/-!
# The completed open exchange is the derived limit of the strict open exchange

After scalar restriction to constant coefficients, the completed open exchange of an
open-immersion square is the derived inverse limit of the constant-coefficient strict open
unit-mate, transported to the fixed completed endpoints (`cbcDatumCompletedExchange_rlim`).

## Implementation details

Rather than comparing with the strict exchange `cbcReductionStrictExchange`, the proof goes
through the unit-mate of the strict tower pullback square, `cbcTowerOpenExchangeInv`:

* its derived limit, after the constant-diagram limit comparison of `j'_!` and the inverse
  quotient/open comparison, is a left inverse of the completed open exchange
  (`cbcDatumCompletedExchange_comp_cbcCompletedOpenExchangeInv`), hence its inverse;
* after scalar restriction it is the constant-coefficient open-unit transpose
  `ProEtale.StrictTower.betaInv`, the inverse of `ProEtale.StrictTower.beta`
  (`cbcTowerOpenExchangeInv_exchangeTowerRes`);
* the limit comparisons of open extension and scalar restriction paste along the scalar/open
  comparisons (`cbcRealizationLimitMap_scalarOpen`).

These are assembled in `cbcCompletedOpenExchangeInv_rlim` by a computation with abstract
functors and natural transformations (`rlim_assembly`), so that the kernel never unfolds the
derived functors involved.

## References

* Stacks Project, Tags 03DI, 091N, 099N
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
attribute [-instance] WeilConjectures.SemilinearSections.moduleAbelian
  WeilConjectures.SemilinearSections.hasDerived CategoryTheory.flatConstantModulesAbelian
universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)
variable {U' U T' T : Scheme.{u}} {v : U' ⟶ U} {j' : U' ⟶ T'}
  {j : U ⟶ T} {g : T' ⟶ T} [IsOpenImmersion j] [IsOpenImmersion j']

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- The computation behind `cbcCompletedOpenExchangeInv_rlim`, for abstract functors and natural
transformations. -/
private theorem rlim_assembly {Cm PU QT₀ XU XT₀ PT QT XT XT' P Q X₀ X₁ : Type*} [Category Cm]
    [Category PU] [Category QT₀] [Category XU] [Category XT₀] [Category PT] [Category QT]
    [Category XT] [Category XT'] [Category P] [Category Q] [Category X₀] [Category X₁]
    (Red : Cm ⥤ PU) (Jt : PU ⥤ QT₀) (Pv : PU ⥤ PT) (Pg : QT₀ ⥤ QT) (Jt' : PT ⥤ QT)
    (TRU : PU ⥤ XU) (TRT : QT₀ ⥤ XT₀) (TR₀ : PT ⥤ XT) (TR' : QT ⥤ XT')
    (Gv : XU ⥤ XT) (Gg : XT₀ ⥤ XT') (JA : XU ⥤ XT₀) (JA' : XT ⥤ XT')
    (RL : PT ⥤ P) (RLQ : QT ⥤ Q) (RLA₀ : XT ⥤ X₀) (RLA : XT' ⥤ X₁)
    (Jc : P ⥤ Q) (R : Q ⥤ X₁) (RU : P ⥤ X₀) (mJ : X₀ ⥤ X₁)
    (LM : RL ⋙ Jc ⟶ Jt' ⋙ RLQ) (Ψ : Pv ⋙ Jt' ⟶ Jt ⋙ Pg)
    (RLm : RLQ ⋙ R ≅ TR' ⋙ RLA) (RLm₀ : RL ⋙ RU ≅ TR₀ ⋙ RLA₀)
    (eg : Pg ⋙ TR' ≅ TRT ⋙ Gg) (ev : Pv ⋙ TR₀ ≅ TRU ⋙ Gv)
    (τ : Jt ⋙ TRT ≅ TRU ⋙ JA) (τ' : Jt' ⋙ TR' ≅ TR₀ ⋙ JA')
    (DSO : Jc ⋙ R ≅ RU ⋙ mJ) (OL : RLA₀ ⋙ mJ ≅ JA' ⋙ RLA)
    (βinv : Gv ⋙ JA' ⟶ JA ⋙ Gg) (β : JA ⋙ Gg ≅ Gv ⋙ JA')
    (hβ : ∀ X, βinv.app X ≫ β.hom.app X = 𝟙 _)
    (K : Cm) (L : QT₀) (ρ : L ≅ Jt.obj (Red.obj K)) (ρinv : Jt.obj (Red.obj K) ⟶ L)
    (hρ : ρinv = ρ.inv)
    (hII : TR'.map (Ψ.app (Red.obj K)) ≫ eg.hom.app (Jt.obj (Red.obj K)) ≫
        Gg.map (τ.hom.app (Red.obj K)) =
      τ'.hom.app (Pv.obj (Red.obj K)) ≫ JA'.map (ev.hom.app (Red.obj K)) ≫
        βinv.app (TRU.obj (Red.obj K)))
    (hC2 : R.map (LM.app (Pv.obj (Red.obj K))) ≫ RLm.hom.app (Jt'.obj (Pv.obj (Red.obj K))) ≫
        RLA.map (τ'.hom.app (Pv.obj (Red.obj K))) =
      DSO.hom.app (RL.obj (Pv.obj (Red.obj K))) ≫ mJ.map (RLm₀.hom.app (Pv.obj (Red.obj K))) ≫
        OL.hom.app (TR₀.obj (Pv.obj (Red.obj K)))) :
    R.map (LM.app (Pv.obj (Red.obj K)) ≫ RLQ.map (Ψ.app (Red.obj K) ≫ Pg.map ρinv)) ≫
        ((RLm.app (Pg.obj L) ≪≫ RLA.mapIso (eg.app L)) ≪≫
          RLA.mapIso (Gg.mapIso (TRT.mapIso ρ ≪≫ τ.app (Red.obj K)))).hom ≫
        RLA.map (β.app ((Red ⋙ TRU).obj K)).hom =
      (DSO.app ((Red ⋙ Pv ⋙ RL).obj K) ≪≫
          mJ.mapIso (RLm₀.app (Pv.obj (Red.obj K)) ≪≫ RLA₀.mapIso (ev.app (Red.obj K)))).hom ≫
        OL.hom.app (Gv.obj ((Red ⋙ TRU).obj K)) := by
  subst hρ
  have n1 := RLm.hom.naturality (Ψ.app (Red.obj K) ≫ Pg.map ρ.inv)
  have n2 := eg.hom.naturality ρ.inv
  have n3 := OL.hom.naturality (ev.hom.app (Red.obj K))
  simp only [Functor.comp_map, Functor.comp_obj] at n1 n2 n3
  simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Iso.app_hom, CategoryTheory.Functor.map_comp, Category.assoc,
    Functor.comp_obj]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at n1
  have hII' := congrArg RLA.map hII
  simp only [CategoryTheory.Functor.map_comp] at hII'
  have hβ' := congrArg RLA.map (hβ (TRU.obj (Red.obj K)))
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hβ'
  have hρ' : RLA.map (Gg.map (TRT.map ρ.inv)) ≫ RLA.map (Gg.map (TRT.map ρ.hom)) = 𝟙 _ := by
    simp only [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% n1, ← RLA.map_comp_assoc (TR'.map (Pg.map ρ.inv)), n2, RLA.map_comp_assoc,
    reassoc_of% hρ', reassoc_of% hII', hβ']
  erw [Category.comp_id]
  rw [reassoc_of% hC2, n3]

/-- After scalar restriction, the derived limit of the tower unit-mate is, in the fixed endpoints,
the inverse open/limit comparison followed by the inverse of the derived limit of the
constant-coefficient strict open unit-mate. -/
theorem cbcCompletedOpenExchangeInv_rlim (sq : OpenImmersionSquare v j' j g) [QuasiCompact j']
    (K : DerivedCategory (pbcModules U (pbcAdicCompletion U d))) :
    (cbcRealizationRes d T').mapDerivedCategory.map (cbcCompletedOpenExchangeInv d sq K) ≫
        (cbcOpenMateCompletedA d (j := j) (g := g) K).hom ≫
        (completedRlim T' (exchangeConstantRing T' A)).map (cbcOpenMateBeta d sq K).hom =
      (cbcOpenMateCompletedB d (j' := j') (v := v) K).hom ≫
        (cbcRealizationOpenLimit d j').hom.app
          ((ProEtale.StrictTower.G A v).obj ((cbcOpenMateM d (U := U)).obj K)) := by
  unfold cbcCompletedOpenExchangeInv cbcOpenMateCompletedA cbcOpenMateCompletedB
    cbcRealizationPullLimit cbcRealizationQuotientOpen cbcOpenMateBeta
  exact rlim_assembly (completedReductionTower U d) (cbcRealizationJ d j) (d.towerPull v)
    (d.towerPull g) (cbcRealizationJ d j') (exchangeTowerRes d U) (exchangeTowerRes d T)
    (exchangeTowerRes d U') (exchangeTowerRes d T') (ProEtale.StrictTower.G A v)
    (ProEtale.StrictTower.G A g) (ProEtale.StrictTower.J A j) (ProEtale.StrictTower.J A j')
    (completedRlim U' (d.completedRing U')) (completedRlim T' (d.completedRing T'))
    (completedRlim U' (exchangeConstantRing U' A)) (completedRlim T' (exchangeConstantRing T' A))
    (cbcDerivedOpenShriek d j' inferInstance) (cbcRealizationRes d T').mapDerivedCategory
    (cbcRealizationRes d U').mapDerivedCategory
    (ProEtale.StrictTower.moduleJ A j').mapDerivedCategory
    (cbcRealizationLimitMap (cbcOpenShriek d j' inferInstance)) (cbcTowerOpenExchangeInv d sq)
    (cbcRealizationResLimit d T') (cbcRealizationResLimit d U') (exchangeResPull d g)
    (exchangeResPull d v) (cbcRealizationTowerScalarOpen d j) (cbcRealizationTowerScalarOpen d j')
    (cbcRealizationDerivedScalarOpen d j') (cbcRealizationOpenLimit d j')
    (ProEtale.StrictTower.betaInv A v j' j g sq.w)
    (ProEtale.StrictTower.beta A v j' j g sq.w
      (IsPullback.of_iso_pullback sq.toCommSq sq.isoPullback sq.hom_fst sq.hom_snd))
    (fun X ↦ (ProEtale.StrictTower.beta A v j' j g sq.w (IsPullback.of_iso_pullback sq.toCommSq
      sq.isoPullback sq.hom_fst sq.hom_snd)).inv_hom_id_app X)
    K ((completedReductionTower T d).obj ((cbcDerivedOpenShriek d j inferInstance).obj K))
    (cbcRealizationReduction d j K) (cbcRealizationReductionInv d j K) rfl
    (cbcTowerOpenExchangeInv_exchangeTowerRes d sq _)
    (cbcRealizationLimitMap_scalarOpen d j' _)

/-- After scalar restriction, the completed open exchange of a complete object is, in the fixed
endpoints `cbcOpenMateCompletedA` and `cbcOpenMateCompletedB`, the derived limit of the
constant-coefficient strict open unit-mate followed by the inverse open/limit comparison. -/
theorem cbcDatumCompletedExchange_rlim (sq : OpenImmersionSquare v j' j g) [QuasiCompact j]
    (r : ℕ) (a : Fin r → A) (ha : Ideal.span (Set.range a) = d.ideal)
    (K : DerivedCategory (pbcModules U (pbcAdicCompletion U d)))
    (hK : cbcCompleteProperty d U r a ha K) :
    (cbcRealizationRes d T').mapDerivedCategory.map
        ((cbcDatumCompletedExchange d sq r a ha).app ⟨K, hK⟩) ≫
        (cbcOpenMateCompletedB d (j' := j') (v := v) K).hom =
      (cbcOpenMateCompletedA d (j := j) (g := g) K).hom ≫
        (completedRlim T' (exchangeConstantRing T' A)).map (cbcOpenMateBeta d sq K).hom ≫
        (@cbcRealizationOpenLimit _ _ d U' T' j' inferInstance (cbcOpenMateQC sq)).inv.app
          ((ProEtale.StrictTower.G A v).obj ((cbcOpenMateM d (U := U)).obj K)) := by
  have : QuasiCompact j' := cbcOpenMateQC sq
  have hI := cbcDatumCompletedExchange_comp_cbcCompletedOpenExchangeInv d sq r a ha K hK
  have hk := cbcCompletedOpenExchangeInv_rlim d sq K
  rw [← cancel_mono ((cbcRealizationOpenLimit d j').hom.app
    ((ProEtale.StrictTower.G A v).obj ((cbcOpenMateM d (U := U)).obj K)))]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [← hk]
  erw [← CategoryTheory.Functor.map_comp_assoc, hI, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

end AlgebraicGeometry.Scheme
