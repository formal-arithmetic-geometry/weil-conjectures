/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Cbc.CbcOpenCoefficientSquare
public import WeilConjectures.AlgebraicGeometry.Cbc.CbcOrdinaryOpenExchangeMate
public import WeilConjectures.AlgebraicGeometry.Complete.CompleteProperOpenGamma
public import WeilConjectures.AlgebraicGeometry.Pbc.PbcDatumActualExchange
public import WeilConjectures.CategoryTheory.Adjunction.MateUnitInverse
import all WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedExchangeCoherence
import WeilConjectures.Tactic.TransportModProofs
import WeilConjectures.Tactic.ExactModProofs

/-! # The completed open restriction square and the completed open exchange

For an open-immersion square, completed pullback commutes with ordinary pullback along the
open immersion, by a unique isomorphism compatible with the ordinary-to-completed comparisons
(`cbcCompletedOpenSquare_existsUnique`). The completed open exchange restricts, along the open
units, to this isomorphism (`cbcDatumCompletedExchange_openUnit`).

## Main statements

- `AlgebraicGeometry.Scheme.AdicCoefficientDatum.pull_towerComplete`: ordinary pullback along
  an open immersion preserves quotient-tower completeness.
- `AlgebraicGeometry.Scheme.cbcSquarePull_eq_cbcDatumPullSquareIso_symm`: the two presentations
  of the ordinary pullback square agree.
- `AlgebraicGeometry.Scheme.cbcDatumOrdinaryExchange_openUnit`: the ordinary open exchange
  restricts along the open units to the ordinary pullback square.
- `AlgebraicGeometry.Scheme.cbcCompletedOpenSquare_existsUnique`.
- `AlgebraicGeometry.Scheme.cbcDatumCompletedExchange_openUnit`.

## Implementation details

The completed statements are reduced to ordinary ones by the reflection property of the
ordinary-to-completed comparison (`AdicCoefficientDatum.completedPull_reflection`), transported
through the pullback/direct-image adjunction. The ordinary statement is the unit equation of the
mate of the pullback square, whose two presentations are compared through
`pbcPullComparison_pullSquare`.

## References

* Stacks Project, Tags 099N, 03DI
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- Ordinary pullback along an open immersion preserves quotient-tower completeness. -/
theorem AdicCoefficientDatum.pull_towerComplete {U T : Scheme.{u}} (j : U ⟶ T)
    [IsOpenImmersion j] (L : d.derived T) (hL : d.TowerComplete T L) :
    d.TowerComplete U ((d.pull j).obj L) :=
  have := cbcOpenRestriction_additive d j inferInstance
  have := cbcOpenRestriction_preservesFiniteLimits d j inferInstance
  have := cbcOpenRestriction_preservesFiniteColimits d j inferInstance
  d.towerComplete_of_iso
    ((Functor.mapDerivedCategoryNatIso
      (@asIso _ _ _ _ (cbcPullToRestriction d j) (cbcPullToRestriction_isIso d j))).app L)
    (cbcDerivedOpenRestriction_towerComplete d j inferInstance L hL)

/-- Precomposition with the pullback of an ordinary-to-completed comparison is bijective on
maps into quotient-tower complete objects. -/
theorem AdicCoefficientDatum.pull_map_ordinaryToCompleted_bijective {U V W : Scheme.{u}}
    (k : U ⟶ V) (h : V ⟶ W) (M : d.derived W) (N : d.derived U) (hN : d.TowerComplete U N) :
    Function.Bijective (fun a : (d.pull k).obj ((d.completedPull h).obj M) ⟶ N ↦
      (d.pull k).map (d.ordinaryToCompleted h M) ≫ a) :=
  adjunction_precomp_bijective (cbcPullPushAdjunction d k) (d.ordinaryToCompleted h M) N
    ((d.completedPull_reflection h).2 M ((d.push k).obj N) (d.push_complete k N hN))

/-- A natural isomorphism is uniquely determined by its composite with a natural map whose
components are reflections into a class of objects containing both targets. -/
private theorem existsUnique_iso_of_reflections {C D : Type*} {_ : Category C}
    {_ : Category D} (P F G : C ⥤ D) (p : ∀ K, P.obj K ⟶ F.obj K)
    (hp : ∀ {K L : C} (f : K ⟶ L), P.map f ≫ p L = p K ≫ F.map f)
    (q : ∀ K, P.obj K ⟶ G.obj K)
    (hq : ∀ {K L : C} (f : K ⟶ L), P.map f ≫ q L = q K ≫ G.map f) (S : D → Prop)
    (hF : ∀ K, S (F.obj K)) (hG : ∀ K, S (G.obj K))
    (hpb : ∀ K N, S N → Function.Bijective (fun a : F.obj K ⟶ N ↦ p K ≫ a))
    (hqb : ∀ K N, S N → Function.Bijective (fun a : G.obj K ⟶ N ↦ q K ≫ a)) :
    ∃! α : F ≅ G, ∀ K, p K ≫ α.hom.app K = q K :=
  unit_normalized_iso P F G { app := p, naturality := fun _ _ f ↦ hp f }
    { app := q, naturality := fun _ _ f ↦ hq f } S hF hG hpb hqb

/-- `existsUnique_iso_of_reflections` on a full subcategory, for components defined on the
ambient category; the normalization is also stated on explicit objects of the subcategory. -/
private theorem exists_iso_of_reflections_fullSubcategory {C D : Type*} {_ : Category C}
    {_ : Category D} (P : ObjectProperty C) (F₀ F G : C ⥤ D) (p : ∀ X, F₀.obj X ⟶ F.obj X)
    (hp : ∀ {X Y : C} (f : X ⟶ Y), F₀.map f ≫ p Y = p X ≫ F.map f)
    (q : ∀ X, F₀.obj X ⟶ G.obj X)
    (hq : ∀ {X Y : C} (f : X ⟶ Y), F₀.map f ≫ q Y = q X ≫ G.map f) (S : D → Prop)
    (hF : ∀ X, S (F.obj X)) (hG : ∀ X, S (G.obj X))
    (hpb : ∀ X N, S N → Function.Bijective (fun a : F.obj X ⟶ N ↦ p X ≫ a))
    (hqb : ∀ X N, S N → Function.Bijective (fun a : G.obj X ⟶ N ↦ q X ≫ a)) :
    ∃ α : P.ι ⋙ F ≅ P.ι ⋙ G, (∀ H : P.FullSubcategory, p H.obj ≫ α.hom.app H = q H.obj) ∧
      (∀ (M : C) (hM : P M), p M ≫ α.hom.app ⟨M, hM⟩ = q M) ∧
      ∀ β : P.ι ⋙ F ≅ P.ι ⋙ G, (∀ H : P.FullSubcategory, p H.obj ≫ β.hom.app H = q H.obj) →
        β = α := by
  obtain ⟨α, hα, hu⟩ := existsUnique_iso_of_reflections (P.ι ⋙ F₀) (P.ι ⋙ F) (P.ι ⋙ G)
    (fun H ↦ p H.obj) (fun f ↦ hp f.hom) (fun H ↦ q H.obj) (fun f ↦ hq f.hom) S
    (fun H ↦ hF H.obj) (fun H ↦ hG H.obj) (fun H N hN ↦ hpb H.obj N hN)
    (fun H N hN ↦ hqb H.obj N hN)
  exact ⟨α, hα, fun M hM ↦ hα ⟨M, hM⟩, hu⟩

/-- For an open immersion `j'` with `a ≫ j = j' ≫ h`, completed pullback along `h` followed by
ordinary pullback along `j'` is uniquely isomorphic, on any full subcategory, to ordinary
pullback along `j` followed by completed pullback along `a`, compatibly with the
ordinary-to-completed comparisons. -/
theorem cbcCompletedOpenSquare_existsUnique {U' U X' X : Scheme.{u}} {a : U' ⟶ U}
    {j' : U' ⟶ X'} {j : U ⟶ X} {h : X' ⟶ X} [IsOpenImmersion j'] (w : a ≫ j = j' ≫ h)
    (P : ObjectProperty (d.derived X)) :
    ∃ c : P.ι ⋙ d.completedPull h ⋙ d.pull j' ≅ P.ι ⋙ d.pull j ⋙ d.completedPull a,
      (∀ H : P.FullSubcategory, (d.pull j').map (d.ordinaryToCompleted h H.obj) ≫ c.hom.app H =
        (cbcSquarePull d a j' j h w).hom.app H.obj ≫
          d.ordinaryToCompleted a ((d.pull j).obj H.obj)) ∧
      (∀ (M : d.derived X) (hM : P M),
        (d.pull j').map (d.ordinaryToCompleted h M) ≫ c.hom.app ⟨M, hM⟩ =
          (cbcSquarePull d a j' j h w).hom.app M ≫ d.ordinaryToCompleted a ((d.pull j).obj M)) ∧
      ∀ c' : P.ι ⋙ d.completedPull h ⋙ d.pull j' ≅ P.ι ⋙ d.pull j ⋙ d.completedPull a,
        (∀ H : P.FullSubcategory,
          (d.pull j').map (d.ordinaryToCompleted h H.obj) ≫ c'.hom.app H =
            (cbcSquarePull d a j' j h w).hom.app H.obj ≫
              d.ordinaryToCompleted a ((d.pull j).obj H.obj)) → c' = c := by
  refine exists_iso_of_reflections_fullSubcategory P (d.pull h ⋙ d.pull j')
    (d.completedPull h ⋙ d.pull j') (d.pull j ⋙ d.completedPull a)
    (fun M ↦ (d.pull j').map (d.ordinaryToCompleted h M)) (fun f ↦ ?_)
    (fun M ↦ (cbcSquarePull d a j' j h w).hom.app M ≫
      d.ordinaryToCompleted a ((d.pull j).obj M)) (fun f ↦ ?_) (d.TowerComplete U')
    (fun M ↦ d.pull_towerComplete j' _ ((d.completedPull_reflection h).1 M))
    (fun M ↦ (d.completedPull_reflection a).1 _)
    (fun M N hN ↦ d.pull_map_ordinaryToCompleted_bijective j' h M N hN)
    (fun M N hN ↦ by
      convert (iso_precomp_bijective ((cbcSquarePull d a j' j h w).app M) N).comp
        ((d.completedPull_reflection a).2 _ N hN) using 1
      funext b
      simp only [Function.comp_apply, Iso.app_hom, Category.assoc])
  · simp only [Functor.comp_map, ← Functor.map_comp]
    exact congrArg (d.pull j').map (ordinaryToCompleted_naturality d h f)
  · have hn := (cbcSquarePull d a j' j h w).hom.naturality f
    simp only [Functor.comp_map] at hn
    simp only [Functor.comp_map, Category.assoc]
    rw [reassoc_of% hn, ordinaryToCompleted_naturality]


section OrdinarySquare

variable {X' X Y' Y : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The pullback square built from the composition comparisons of `d.pull` is the ambient
ringed pullback square. -/
theorem cbcSquarePull_hom_eq_ambient (sq : ChosenCartesianSquare g' f' f g) :
    (cbcSquarePull d g' f' f g sq.w).hom =
      (proEtaleAmbientRingedPullbackComparison sq (d.completedRing X) (d.completedRing Y)
        (d.completedRing X') (d.completedRing Y') (d.integralRingIso f) (d.integralRingIso g)
        (d.integralRingIso g') (d.integralRingIso f') (d.integral_coherent sq)).hom := by
  have hSq : (proEtaleAmbientRingedPullbackComparison sq (d.completedRing X) (d.completedRing Y)
        (d.completedRing X') (d.completedRing Y') (d.integralRingIso f) (d.integralRingIso g)
        (d.integralRingIso g') (d.integralRingIso f') (d.integral_coherent sq)).hom =
      ((proEtaleCanonicalDerivedPullbackComparison f' g (d.completedRing Y) (d.completedRing Y')
        (d.completedRing X') (d.integralRingIso g) (d.integralRingIso f')).inv ≫
      eqToHom (by rw [← d.integralRingIso_comp, ← d.integralRingIso_comp, sq.w])) ≫
      (proEtaleCanonicalDerivedPullbackComparison g' f (d.completedRing Y) (d.completedRing X)
        (d.completedRing X') (d.integralRingIso f) (d.integralRingIso g')).hom := rfl
  rw [hSq]
  simp only [cbcSquarePull, AdicCoefficientDatum.pullComp, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc]

end OrdinarySquare

section OpenSquare

variable {U U' Z Z' : Scheme.{u}} {j : U ⟶ Z} {j' : U' ⟶ Z'} {g : Z' ⟶ Z} {gu : U' ⟶ U}

/-- The pullback square of an open-immersion square built from the composition comparisons of
`d.pull` is the inverse of the transported actual pullback square. -/
theorem cbcSquarePull_eq_cbcDatumPullSquareIso_symm (sq : OpenImmersionSquare gu j' j g) :
    cbcSquarePull d gu j' j g sq.w = (cbcDatumPullSquareIso d sq).symm := by
  apply Iso.ext
  rw [cbcSquarePull_hom_eq_ambient d sq.toChosenCartesianSquare]
  ext N
  have hS := pbcPullComparison_pullSquare d sq.toChosenCartesianSquare N
  simp only [pbcPullComparison_eq_transport_inv] at hS
  simp only [cbcDatumPullSquareIso, Iso.symm_hom, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Iso.symm_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  have hP : (cbcDatumOrdinaryTransport d gu).inv.app ((d.pull j).obj N) ≫
      (completedOrdinaryPullback gu d).map ((cbcDatumOrdinaryTransport d j).inv.app N) ≫
      (cbcDatumOrdinaryTransport d gu).hom.app ((completedOrdinaryPullback j d).obj N) ≫
      (d.pull gu).map ((cbcDatumOrdinaryTransport d j).hom.app N) = 𝟙 _ := by
    rw [(cbcDatumOrdinaryTransport d gu).hom.naturality_assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id,
      Iso.inv_hom_id_app]
  calc _ = _ ≫ ((cbcDatumOrdinaryTransport d gu).inv.app ((d.pull j).obj N) ≫
        (completedOrdinaryPullback gu d).map ((cbcDatumOrdinaryTransport d j).inv.app N) ≫
        (cbcDatumOrdinaryTransport d gu).hom.app ((completedOrdinaryPullback j d).obj N) ≫
        (d.pull gu).map ((cbcDatumOrdinaryTransport d j).hom.app N)) := by
        rw [hP, Category.comp_id]
    _ = _ := by
        simp only [← Category.assoc] at hS ⊢
        rw [hS]


/-- Along the open units, the ordinary open exchange restricts to the ordinary pullback square. -/
theorem cbcDatumOrdinaryExchange_openUnit [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) (K : d.derived U) :
    haveI := cbcOpenUnit_isIso d j
    haveI := cbcOpenUnit_isIso d j'
    (d.pull j').map ((cbcDatumOrdinaryExchange d sq).app K) ≫
        inv ((cbcDerivedOpenAdjunction d j').unit.app ((d.pull gu).obj K)) =
      (cbcSquarePull d gu j' j g sq.w).hom.app ((cbcDerivedOpenShriek d j inferInstance).obj K) ≫
        (d.pull gu).map (inv ((cbcDerivedOpenAdjunction d j).unit.app K)) := by
  have := cbcOpenUnit_isIso d j
  have := cbcOpenUnit_isIso d j'
  rw [cbcSquarePull_eq_cbcDatumPullSquareIso_symm d sq, Iso.symm_hom]
  exact map_app_comp_inv_unit_app_of_mateEquiv_symm_comp (cbcDerivedOpenAdjunction d j)
    (cbcDerivedOpenAdjunction d j') (cbcDatumPullSquareIso d sq) (cbcDatumOrdinaryExchange d sq)
    (cbcDatumOrdinaryExchange_mate_comp d sq) K

/-- Along the open units, the completed open exchange restricts to any isomorphism between the
two composites of completed and open pullback which is compatible with the
ordinary-to-completed comparisons. -/
theorem cbcDatumCompletedExchange_openUnit [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : OpenImmersionSquare gu j' j g) [QuasiCompact j]
    (r : ℕ) (a : Fin r → A) (ha : Ideal.span (Set.range a) = d.ideal)
    (P : ObjectProperty (d.derived Z))
    (c : P.ι ⋙ d.completedPull g ⋙ d.pull j' ≅ P.ι ⋙ d.pull j ⋙ d.completedPull gu)
    (hc : ∀ (M : d.derived Z) (hM : P M),
      (d.pull j').map (d.ordinaryToCompleted g M) ≫ c.hom.app ⟨M, hM⟩ =
        (cbcSquarePull d gu j' j g sq.w).hom.app M ≫
          d.ordinaryToCompleted gu ((d.pull j).obj M))
    (K : DerivedCategory (pbcModules U (pbcAdicCompletion U d)))
    (hK : cbcCompleteProperty d U r a ha K)
    (hJ : P ((cbcDerivedOpenShriek d j inferInstance).obj K)) :
    (d.pull j').map ((cbcDatumCompletedExchange d sq r a ha).app ⟨K, hK⟩) ≫
        (@asIso _ _ _ _ (cbcDerivedOpenAdjunction d j').unit (cbcOpenUnit_isIso d j')).inv.app
          ((d.completedPull gu).obj K) =
      c.hom.app ⟨(cbcDerivedOpenShriek d j inferInstance).obj K, hJ⟩ ≫
        (d.completedPull gu).map
          ((@asIso _ _ _ _ (cbcDerivedOpenAdjunction d j).unit (cbcOpenUnit_isIso d j)).inv.app
            K) := by
  have := cbcOpenUnit_isIso d j
  have := cbcOpenUnit_isIso d j'
  have h1 := cbcDatumCompletedExchange_ordinaryToCompleted d sq r a ha K hK
  have hinv {X Y : d.derived U'} (f : X ⟶ Y) :
      (d.pull j').map ((cbcDerivedOpenShriek d j' sq.isOpenImmersion').map f) ≫
          inv ((cbcDerivedOpenAdjunction d j').unit.app Y) =
        inv ((cbcDerivedOpenAdjunction d j').unit.app X) ≫ f := by
    have hn : (d.pull j').map ((cbcDerivedOpenShriek d j' inferInstance).map f) ≫
          inv ((cbcDerivedOpenAdjunction d j').unit.app Y) =
        inv ((cbcDerivedOpenAdjunction d j').unit.app X) ≫ f := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact ((cbcDerivedOpenAdjunction d j').unit.naturality f).symm
    transport_mod_proofs hn
  have h2 : (d.pull j').map ((cbcDatumOrdinaryExchange d sq).app K) ≫
        inv ((cbcDerivedOpenAdjunction d j').unit.app ((d.pull gu).obj K)) =
      (cbcSquarePull d gu j' j g sq.w).hom.app
          ((cbcDerivedOpenShriek d j sq.isOpenImmersion).obj K) ≫
        (d.pull gu).map (inv ((cbcDerivedOpenAdjunction d j).unit.app K)) := by
    transport_mod_proofs cbcDatumOrdinaryExchange_openUnit d sq K
  have h3 : (d.pull j').map (d.ordinaryToCompleted g
        ((cbcDerivedOpenShriek d j sq.isOpenImmersion).obj K)) ≫
        c.hom.app ⟨(cbcDerivedOpenShriek d j inferInstance).obj K, hJ⟩ =
      (cbcSquarePull d gu j' j g sq.w).hom.app
          ((cbcDerivedOpenShriek d j sq.isOpenImmersion).obj K) ≫
        d.ordinaryToCompleted gu ((d.pull j).obj
          ((cbcDerivedOpenShriek d j sq.isOpenImmersion).obj K)) := by
    have h : (d.pull j').map (d.ordinaryToCompleted g
          ((cbcDerivedOpenShriek d j inferInstance).obj K)) ≫
          c.hom.app ⟨(cbcDerivedOpenShriek d j inferInstance).obj K, hJ⟩ =
        (cbcSquarePull d gu j' j g sq.w).hom.app
            ((cbcDerivedOpenShriek d j inferInstance).obj K) ≫
          d.ordinaryToCompleted gu ((d.pull j).obj
            ((cbcDerivedOpenShriek d j inferInstance).obj K)) := hc _ hJ
    transport_mod_proofs h
  have h4 : (d.pull gu).map (inv ((cbcDerivedOpenAdjunction d j).unit.app K)) ≫
        d.ordinaryToCompleted gu K =
      d.ordinaryToCompleted gu ((d.pull j).obj
          ((cbcDerivedOpenShriek d j sq.isOpenImmersion).obj K)) ≫
        (d.completedPull gu).map (inv ((cbcDerivedOpenAdjunction d j).unit.app K)) := by
    have h := ordinaryToCompleted_naturality d gu
      (inv ((cbcDerivedOpenAdjunction d j).unit.app K))
    dsimp only [Functor.id_obj, Functor.comp_obj] at h ⊢
    exact_mod_proofs h
  simp only [asIso_inv, NatIso.isIso_inv_app]
  apply (d.pull_map_ordinaryToCompleted_bijective j' g _ _
    ((d.completedPull_reflection gu).1 K)).1
  dsimp only [ObjectProperty.ι_obj]
  rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, hinv, ← Category.assoc, h2,
    Category.assoc, h4, ← Category.assoc, ← h3, Category.assoc]

end OpenSquare

end AlgebraicGeometry.Scheme
