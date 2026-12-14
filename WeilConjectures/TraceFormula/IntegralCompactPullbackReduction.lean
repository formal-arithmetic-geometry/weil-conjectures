/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.IntegralReductionIterate
public import WeilConjectures.TraceFormula.IntegralReductionLowerShriek

/-!

# The reduction modulo `ℓⁿ` of the pullback on compactly supported cohomology

Write `red_X` for the reduction modulo `ℓⁿ` read on the small étale site
(`ProEtale.CondensedRing.etaleReduction`). For a proper endomorphism `h` of `X`, the
reduction of the pullback `h^♯ : RΓ_c(X, K) ⟶ RΓ_c(X, Lh^* K)` on compactly supported
cohomology with `𝒪_E`-coefficients is the étale pullback `h^♯` of `red_X K`
(`ProEtale.CondensedRing.PadicIntegersRingObj.etaleReduction_map_compactPullback_app`), through
the comparison `ProEtale.CondensedRing.etaleReductionChosenShriekIso` of `red` with `Ra_!`.

The pullback `h^♯` is assembled from the unit of `Lh^* ⊣ Rh_*`, the identification
`Rh_! ≅ Rh_*` and the composition isomorphism of the lower shriek on both sides; their
compatibilities with the reduction are
`ProEtale.CondensedRing.etaleReduction_map_unit_comp_etaleReductionLowerStarMateIso`,
`PadicIntegersRingObj.squareCompatible_etaleReductionChosenShriekIso_lowerShriekIsoLowerStar`
and `ProEtale.CondensedRing.squareCompatible_etaleReductionChosenShriekIso_comp`.

-/
@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'

/-! ### Abstract identities -/

section Abstract

variable {DX DP DX' DP' : Type*} [Category* DX] [Category* DP] [Category* DX'] [Category* DP']
  {TX : DX ⥤ DX'} {TP : DP ⥤ DP'} {u : DX ⥤ DX} {u' : DX' ⥤ DX'} {s : DX ⥤ DX}
  {s' : DX' ⥤ DX'} {t : DX ⥤ DX} {t' : DX' ⥤ DX'} {cX : DX ⥤ DP} {cX' : DX' ⥤ DP'}

/-- The pullback on compactly supported cohomology `cX ⟶ cX s u ≅ cX t u ≅ cX u` is compatible
with comparisons `T u ≅ u' T`, `T s ≅ s' T`, `T t ≅ t' T`, `T cX ≅ cX' T` compatible with the units
of `u ⊣ s` and `u' ⊣ s'`, with identifications `t ≅ s`, `t' ≅ s'` and with `t ⋙ cX ≅ cX`,
`t' ⋙ cX' ≅ cX'`. -/
private lemma map_compactPullback_aux' (adj : u ⊣ s) (adj' : u' ⊣ s') (i : t ≅ s) (i' : t' ≅ s')
    (c : t ⋙ cX ≅ cX) (c' : t' ⋙ cX' ≅ cX') (σ : u ⋙ TX ≅ TX ⋙ u') (ls : s ⋙ TX ≅ TX ⋙ s')
    (lt : t ⋙ TX ≅ TX ⋙ t') (lX : cX ⋙ TP ≅ TX ⋙ cX')
    (hU : ∀ K, TX.map (adj.unit.app K) ≫ ls.hom.app (u.obj K) ≫ s'.map (σ.hom.app K) =
      adj'.unit.app (TX.obj K))
    (hP : ∀ M, TX.map (i.inv.app M) ≫ lt.hom.app M = ls.hom.app M ≫ i'.inv.app (TX.obj M))
    (hC : ∀ M, TP.map (c.hom.app M) ≫ lX.hom.app M =
      lX.hom.app (t.obj M) ≫ cX'.map (lt.hom.app M) ≫ c'.hom.app (TX.obj M))
    (K : DX) :
    TP.map (cX.map (adj.unit.app K) ≫ cX.map (i.inv.app (u.obj K)) ≫ c.hom.app (u.obj K)) ≫
        lX.hom.app (u.obj K) ≫ cX'.map (σ.hom.app K) =
      lX.hom.app K ≫ cX'.map (adj'.unit.app (TX.obj K)) ≫
        cX'.map (i'.inv.app (u'.obj (TX.obj K))) ≫ c'.hom.app (u'.obj (TX.obj K)) := by
  have h₁ := lX.hom.naturality (adj.unit.app K)
  have h₂ := lX.hom.naturality (i.inv.app (u.obj K))
  have h₃ := c'.hom.naturality (σ.hom.app K)
  have h₄ := i'.inv.naturality (σ.hom.app K)
  have h₅ := hP (u.obj K)
  have h₆ := hU K
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₁ h₂ h₃ h₄ h₅ h₆
  have key : TX.map (adj.unit.app K) ≫ TX.map (i.inv.app (u.obj K)) ≫
      lt.hom.app (u.obj K) ≫ t'.map (σ.hom.app K) =
      adj'.unit.app (TX.obj K) ≫ i'.inv.app (u'.obj (TX.obj K)) := by
    rw [reassoc_of% h₅, ← h₄, reassoc_of% h₆]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (hC (u.obj K)), ← h₃, reassoc_of% h₂, reassoc_of% h₁]
  simp only [← Functor.map_comp_assoc, key]

/-- `map_compactPullback_aux'` for a natural transformation `p : cX' ⟶ u' ⋙ cX'` given as the
pullback on compactly supported cohomology, in the shape of `Etale.lowerShriekPullback`. -/
private lemma map_compactPullback_aux'' (adj : u ⊣ s) (adj' : u' ⊣ s') (i : t ≅ s)
    (i' : t' ≅ s') (c : t ⋙ cX ≅ cX) (c' : t' ⋙ cX' ≅ cX') (σ : u ⋙ TX ≅ TX ⋙ u')
    (ls : s ⋙ TX ≅ TX ⋙ s') (lt : t ⋙ TX ≅ TX ⋙ t') (lX : cX ⋙ TP ≅ TX ⋙ cX')
    (hU : ∀ K, TX.map (adj.unit.app K) ≫ ls.hom.app (u.obj K) ≫ s'.map (σ.hom.app K) =
      adj'.unit.app (TX.obj K))
    (hP : ∀ M, TX.map (i.inv.app M) ≫ lt.hom.app M = ls.hom.app M ≫ i'.inv.app (TX.obj M))
    (hC : ∀ M, TP.map (c.hom.app M) ≫ lX.hom.app M =
      lX.hom.app (t.obj M) ≫ cX'.map (lt.hom.app M) ≫ c'.hom.app (TX.obj M))
    (p : cX' ⟶ u' ⋙ cX')
    (hp : p = (Functor.leftUnitor cX').inv ≫ Functor.whiskerRight adj'.unit cX' ≫
        (Functor.associator u' s' cX').hom ≫
          Functor.whiskerLeft u' (Functor.whiskerRight i'.inv cX' ≫ c'.hom))
    (K : DX) :
    TP.map (cX.map (adj.unit.app K) ≫ cX.map (i.inv.app (u.obj K)) ≫ c.hom.app (u.obj K)) ≫
        lX.hom.app (u.obj K) ≫ cX'.map (σ.hom.app K) =
      lX.hom.app K ≫ p.app (TX.obj K) := by
  subst hp
  rw [map_compactPullback_aux' adj adj' i i' c c' σ ls lt lX hU hP hC K]
  simp

end Abstract

section Proper

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

open BoundedConstructiblePushforwardData renaming
  boundedConstructibleOpenImmersionLowerShriekOfIsProperIso_eq_shId → ofIsProperIso_eq_shId in
/-- **The reduction modulo `ℓⁿ` is compatible with the identifications `Rf_! ≅ Rf_*`** of a
proper `f` on both sides, through the comparisons `etaleReductionChosenShriekIso` and
`etaleReductionLowerStarMateIso`. -/
theorem squareCompatible_etaleReductionChosenShriekIso_lowerShriekIsoLowerStar (f : X ⟶ Y)
    [IsProper f.left] [HasCompactification f.left] :
    NatTrans.SquareCompatible (etaleReductionChosenShriekIso ℓ E n f)
      (etaleReductionLowerStarMateIso ℓ E.val n f)
      (boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E.val f).hom
      (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
        (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) f.left).hom := by
  have := quasiCompact_left_of_over f
  have hA := squareCompatible_etaleReductionShriekIso_shriekIso ℓ E n (compactificationOverField f)
    (Compactification.ofIsProper f.left)
  have hB₀ : NatTrans.SquareCompatible
      (etaleReductionOpenImmersionLowerShriekIso ℓ E.val n
        (Compactification.ofIsProper f.left).overI)
      (Functor.idSquareIso (etaleReduction ℓ E.val n X))
      (boundedConstructibleOpenImmersionLowerShriekOfIsProperIso _ ℓ f).hom
      ((Etale.unboundedCompactSupportFormalism
        (integersModPowCoeff.{u} ℓ E.val n)).shId X.left).hom := by
    rw [ofIsProperIso_eq_shId (padicIntegersPushforwardData ℓ k E.val) f]
    exact (etaleReductionExchangeFormalismMorphism ℓ k E n).squareCompatible_shId
      (SepFinType.mk (Compactification.ofIsProper f.left).overObj)
  have hB := NatTrans.SquareCompatible.whiskerRight (etaleReductionLowerStarMateIso ℓ E.val n f) hB₀
  have hC := NatTrans.SquareCompatible.leftUnitor_hom (etaleReductionLowerStarMateIso ℓ E.val n f)
  have h := (hA.comp (hB.comp hC)).trans_isoWhiskerLeft_left
    ((Etale.unboundedCompactSupportFormalism (integersModPowCoeff.{u} ℓ E.val n)).shriekIso
      (compactificationOverField f) (HasCompactification.compactification f.left))
  refine NatTrans.SquareCompatible.of_eq_natTrans h ?_ ?_
  · rw [boundedConstructibleLowerShriekIsoLowerStar_padicIntegers_eq_pushforwardData]
    rfl
  · exact (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_eq_shriekIso
      (integersModPowCoeff.{u} ℓ E.val n) f.left (compactificationOverField f)).symm

end Proper

section Comp

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The comparisons `etaleReductionChosenShriekIso` along equal morphisms `g₁ = g₂` agree, up to
the transports along `g₁ = g₂`. -/
lemma squareCompatible_etaleReductionChosenShriekIso_congr {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂)
    [HasCompactification g₁.left] [HasCompactification g₂.left] :
    NatTrans.SquareCompatible (etaleReductionChosenShriekIso ℓ E n g₁)
      (etaleReductionChosenShriekIso ℓ E n g₂) (eqToHom (by rw [e]))
      (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.val n)
        (congrArg Over.Hom.left e)).hom := by
  subst e
  intro K
  simp [Etale.rightDerivedLowerShriekCongrIso_refl]

/-- The composition isomorphism transported along `f ≫ g = h` and the congruence along `h = h'`
is the composition isomorphism followed by the congruence along `f ≫ g = h'`. -/
private lemma rightDerivedLowerShriekCompIsoOfEq_inv_comp_congrIso {X' Y' S' : Scheme.{u}}
    (f : X' ⟶ Y') (g : Y' ⟶ S') (h h' : X' ⟶ S') (w : f ≫ g = h) (w' : h = h')
    (w'' : f ≫ g = h') [HasCompactification f] [HasCompactification g] [HasCompactification h]
    [HasCompactification h'] [QuasiCompact h] [HasCompactification (f ≫ g)]
    [QuasiCompact (f ≫ g)] :
    (Etale.rightDerivedLowerShriekCompIsoOfEq (integersModPowCoeff.{u} ℓ E.val n) f g h w).inv ≫
        (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.val n) w').hom =
      (Etale.rightDerivedLowerShriekCompIso (integersModPowCoeff.{u} ℓ E.val n) f g).inv ≫
        (Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.val n) w'').hom := by
  subst w' w
  simp [Etale.rightDerivedLowerShriekCompIsoOfEq, Etale.rightDerivedLowerShriekCongrIso_refl]

end Comp

section LowerShriekPullback

-- The definition is unfolded on natural transformations, which the kernel checks cheaply.
set_option maxRecDepth 20000 in
/-- The pullback `h^♯ : Ra_! ⟶ Lh^* ⋙ Ra_!` on compactly supported cohomology as a composite of
natural transformations. -/
lemma lowerShriekPullback_eq (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {X' s' : Scheme.{u}}
    {a : X' ⟶ s'} [QuasiCompact a] [HasCompactification a] (h : X' ⟶ X') [IsProper h]
    (ha : h ≫ a = a) [HasCompactification (h ≫ a)] [QuasiCompact (h ≫ a)] :
    Etale.lowerShriekPullback Λ h ha =
      (Functor.leftUnitor _).inv ≫
        Functor.whiskerRight
          (Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit _ ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft _
          (Functor.whiskerRight
            (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar _ h).inv _ ≫
            ((Etale.rightDerivedLowerShriekCompIso Λ h a).symm ≪≫
              Etale.rightDerivedLowerShriekCongrIso Λ ha).hom) :=
  rfl

end LowerShriekPullback

section CompactPullback

-- The comparisons are only used through their compatibilities; unfolding them is expensive.
attribute [local irreducible] etaleReductionChosenShriekIso etaleReductionLowerStarMateIso
  etaleReductionUpperStarIso
  Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar

variable {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]

-- Elaborating the explicit functors of the abstract identity needs a deeper recursion.
set_option maxRecDepth 20000 in
/-- **The reduction modulo `ℓⁿ` of the pullback `h^♯` on compactly supported cohomology** along a
proper endomorphism `h` is the étale pullback `h^♯`, through the comparisons
`etaleReductionChosenShriekIso` of `Ra_!` and the pullback comparison `etaleReductionUpperStarIso`
of `h`. -/
theorem etaleReduction_map_compactPullback_app (h : X ⟶ X) [IsProper h.left]
    [HasCompactification (toPoint X).left] [QuasiCompact (toPoint X).left]
    (hh : h.left ≫ (toPoint X).left = (toPoint X).left)
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (etaleReduction ℓ E.val n (point k)).map ((compactPullback ℓ E.val h).app K) ≫
        (etaleReductionChosenShriekIso ℓ E n (toPoint X)).hom.app
          ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ h).obj K) ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          (toPoint X).left).map ((etaleReductionUpperStarIso ℓ E.val n h).hom.app K) =
      (etaleReductionChosenShriekIso ℓ E n (toPoint X)).hom.app K ≫
        (Etale.lowerShriekPullback (integersModPowCoeff.{u} ℓ E.val n) h.left hh).app
          ((etaleReduction ℓ E.val n X).obj K) := by
  have := HasCompactification.of_over h
  have : HasCompactification (h ≫ toPoint X).left := HasCompactification.of_over (h ≫ toPoint X)
  have : HasCompactification (h.left ≫ (toPoint X).left) := by rw [hh]; infer_instance
  have : QuasiCompact (h.left ≫ (toPoint X).left) := by rw [hh]; infer_instance
  -- compatibility with the composition isomorphisms
  have hc := ((squareCompatible_etaleReductionChosenShriekIso_comp ℓ E n h (toPoint X)).inv
    (e := boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val h (toPoint X))
    (e' := Etale.rightDerivedLowerShriekCompIsoOfEq (integersModPowCoeff.{u} ℓ E.val n) h.left
      (toPoint X).left (h ≫ toPoint X).left rfl)).comp
    (squareCompatible_etaleReductionChosenShriekIso_congr ℓ E n (comp_toPoint h))
  have hC (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
      (etaleReduction ℓ E.val n (point k)).map
          ((boundedConstructibleLowerShriekCompToPoint ℓ E.val h).hom.app M) ≫
        (etaleReductionChosenShriekIso ℓ E n (toPoint X)).hom.app M =
      (etaleReductionChosenShriekIso ℓ E n (toPoint X)).hom.app
          ((PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val h).obj M) ≫
        (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
          (toPoint X).left).map ((etaleReductionChosenShriekIso ℓ E n h).hom.app M) ≫
        ((Etale.rightDerivedLowerShriekCompIso (integersModPowCoeff.{u} ℓ E.val n) h.left
          (toPoint X).left).symm ≪≫
          Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.val n) hh).hom.app
            ((etaleReduction ℓ E.val n X).obj M) := by
    have e := rightDerivedLowerShriekCompIsoOfEq_inv_comp_congrIso ℓ E n h.left (toPoint X).left
      (h ≫ toPoint X).left (toPoint X).left rfl (congrArg Over.Hom.left (comp_toPoint h)) hh
    have hM := hc M
    simp only [Functor.pasteSquareIso_hom_app, NatTrans.comp_app] at hM
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    have e' := congrArg (fun α ↦ α.app ((etaleReduction ℓ E.val n X).obj M)) e
    simp only [NatTrans.comp_app] at e'
    simp only [Category.assoc] at hM
    simp only [e'] at hM
    exact hM
  have hP := NatTrans.SquareCompatible.inv
    (e := boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E.val h)
    (e' := Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) h.left)
    (squareCompatible_etaleReductionChosenShriekIso_lowerShriekIsoLowerStar ℓ E n h)
  have hP' (M : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
      (etaleReduction ℓ E.val n X).map
          ((boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E.val h).inv.app M) ≫
        (etaleReductionChosenShriekIso ℓ E n h).hom.app M =
      (etaleReductionLowerStarMateIso ℓ E.val n h).hom.app M ≫
        (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) h.left).inv.app
            ((etaleReduction ℓ E.val n X).obj M) := hP M
  have key := map_compactPullback_aux''
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ E.val h)
    (Etale.derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) h.left)
    (boundedConstructibleLowerShriekIsoLowerStar_padicIntegers ℓ E.val h)
    (Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) h.left)
    (boundedConstructibleLowerShriekCompToPoint ℓ E.val h)
    ((Etale.rightDerivedLowerShriekCompIso (integersModPowCoeff.{u} ℓ E.val n) h.left
      (toPoint X).left).symm ≪≫
      Etale.rightDerivedLowerShriekCongrIso (integersModPowCoeff.{u} ℓ E.val n) hh)
    (etaleReductionUpperStarIso ℓ E.val n h) (etaleReductionLowerStarMateIso ℓ E.val n h)
    (etaleReductionChosenShriekIso ℓ E n h) (etaleReductionChosenShriekIso ℓ E n (toPoint X))
    (TP := etaleReduction ℓ E.val n (point k)) (TX := etaleReduction ℓ E.val n X)
    (u := boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ h)
    (u' := L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) h.left))
    (s := PadicIntegersRingObj.boundedConstructibleLowerStar ℓ E.val h)
    (s' := R(Etale.lowerStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) h.left))
    (t := PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val h)
    (t' := Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
      h.left)
    (cX := PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val (toPoint X))
    (cX' := Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
      (toPoint X).left)
    (hU := etaleReduction_map_unit_comp_etaleReductionLowerStarMateIso ℓ E.val n h)
    (hP := hP') (hC := hC)
    (p := Etale.lowerShriekPullback (integersModPowCoeff.{u} ℓ E.val n) h.left hh)
    (hp := lowerShriekPullback_eq (integersModPowCoeff.{u} ℓ E.val n) h.left hh) K
  exact (congrArg (· ≫ _) (congrArg (etaleReduction ℓ E.val n (point k)).map
    (compactPullback_app ℓ E.val h K))).trans key

end CompactPullback

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
