/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.PullbackOfComp
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.Correspondence
public import WeilConjectures.SixFunctors.Etale.Derived.FrobeniusCorrespondenceOperator
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit

/-!
# The global operator of a cohomological correspondence with finite coefficients

Let `a : X ⟶ s` admit a compactification, `Λ` be a finite ring and
`c = (C, c₁, c₂, u)` a cohomological correspondence on `K ∈ D(X_ét, Λ)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence`), with `u : Lc₂^* K ⟶ Rc₁^! K`. If the
pullback leg `c₂` is proper, `c` acts on compactly supported cohomology `RΓ_c(X, K)` by its
*global operator* (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.globalOperator`)
```
T_c(u) : Ra_! K ⟶ Ra_! Rc₂_* Lc₂^* K ≅ Ra_! Rc₂_! Lc₂^* K ≅ R(c₂ ≫ a)_! Lc₂^* K
  = R(c₁ ≫ a)_! Lc₂^* K --u--> R(c₁ ≫ a)_! Rc₁^! K ≅ Ra_! Rc₁_! Rc₁^! K ⟶ Ra_! K,
```
the unit of `Lc₂^* ⊣ Rc₂_*`, the identification `Rc₂_! ≅ Rc₂_*`, the composition isomorphisms of
the lower shriek and the counit of `Rc₁_! ⊣ Rc₁^!`, followed by `RΓ(s, -)`.

For the graph correspondence `(𝟙, h)` of a proper endomorphism `h` over `s` and a map
`ψ : Lh^* K ⟶ K`, the global operator is the operator `T(ψ) = RΓ_c(X, ψ) ∘ h^♯`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.globalOperator_graph`).

## Main definitions

- `AlgebraicGeometry.Etale.correspondencePullback`: the pullback along the pullback leg on
  compactly supported cohomology.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.coeff`: the coefficient map
  `Lc₂^* K ⟶ Rc₁^! K` read through `Lc₂^* ≅ Dc₂^*`.
- `AlgebraicGeometry.Etale.CohomologicalCorrespondence.globalOperator`: the global operator.

-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {X s : Scheme.{u}} {a : X ⟶ s}
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

section LowerShriekOperator

variable [QuasiCompact a] [HasCompactification a]

/-- The pullback along the pullback leg `c₂ : C ⟶ X` of a correspondence over `s`, on compactly
supported cohomology:
```
Ra_! ⟶ Ra_! Rc₂_* Lc₂^* ≅ Ra_! Rc₂_! Lc₂^* ≅ R(c₂ ≫ a)_! Lc₂^* = R(c₁ ≫ a)_! Lc₂^*,
```
the unit of `Lc₂^* ⊣ Rc₂_*`, the identification `Rc₂_! ≅ Rc₂_*` of the proper `c₂` and the
composition isomorphism of the lower shriek. -/
noncomputable def correspondencePullback {C : Scheme.{u}} (c₁ c₂ : C ⟶ X)
    (w : c₁ ≫ a = c₂ ≫ a) [IsProper c₂] [HasCompactification (c₁ ≫ a)] [QuasiCompact (c₁ ≫ a)] :
    R(a)_![ModuleCat.{u + 1} Λ] ⟶
      L((c₂)^*[ModuleCat.{u + 1} Λ]) ⋙ R(c₁ ≫ a)_![ModuleCat.{u + 1} Λ] :=
  have : HasCompactification (c₂ ≫ a) := HasCompactification.of_eq w
  have : QuasiCompact (c₂ ≫ a) := by
    rw [← w]
    infer_instance
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) c₂).unit _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _
      (Functor.whiskerRight (rightDerivedLowerShriekIsoRightDerivedLowerStar _ c₂).inv _ ≫
        (rightDerivedLowerShriekCompIso Λ c₂ a).inv ≫
        (rightDerivedLowerShriekCongrIso Λ w.symm).hom)

/-- The global operator, before taking global sections, of a correspondence with legs
`c₁, c₂ : C ⟶ X` over `s` and coefficient `u : Lc₂^* K ⟶ Rc₁^! K`, with proper pullback leg:
```
Ra_! K ⟶ Ra_! Rc₂_* Lc₂^* K ≅ Ra_! Rc₂_! Lc₂^* K ≅ R(c₂ ≫ a)_! Lc₂^* K
  = R(c₁ ≫ a)_! Lc₂^* K --u--> R(c₁ ≫ a)_! Rc₁^! K ≅ Ra_! Rc₁_! Rc₁^! K ⟶ Ra_! K.
```
-/
noncomputable def lowerShriekOperatorMk {C : Scheme.{u}} (c₁ c₂ : C ⟶ X) (w : c₁ ≫ a = c₂ ≫ a)
    [HasCompactification c₁] [IsProper c₂] [HasCompactification (c₁ ≫ a)]
    [QuasiCompact (c₁ ≫ a)]
    (u : (L((c₂)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ (R(c₁)^![Λ]).obj K) :
    (R(a)_![ModuleCat.{u + 1} Λ]).obj K ⟶ (R(a)_![ModuleCat.{u + 1} Λ]).obj K :=
  (correspondencePullback c₁ c₂ w).app K ≫ (R(c₁ ≫ a)_![ModuleCat.{u + 1} Λ]).map u ≫
    (rightDerivedLowerShriekCompIso Λ c₁ a).hom.app _ ≫
    (R(a)_![ModuleCat.{u + 1} Λ]).map ((rightDerivedUpperShriekAdjunction Λ c₁).counit.app K)

end LowerShriekOperator

namespace CohomologicalCorrespondence

variable (c : CohomologicalCorrespondence Λ a K)

/-- The coefficient map `Lc₂^* K ⟶ Rc₁^! K` of a cohomological correspondence, read through the
identification `Lc₂^* ≅ Dc₂^*` of the derived pullback with the functor induced by the exact
pullback. -/
noncomputable def coeff :
    (L((c.c₂)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ (R(c.c₁)^![Λ]).obj K :=
  (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) c.c₂).hom.app K ≫ c.u

/-- The global operator of a correspondence with proper pullback leg, before taking global
sections, as an endomorphism of `Ra_! K` in `D(s_ét, Λ)` (`lowerShriekOperatorMk`). -/
noncomputable def lowerShriekOperator [QuasiCompact a] [HasCompactification a]
    [HasCompactification (c.c₁ ≫ a)] [IsProper c.c₂] :
    (R(a)_![ModuleCat.{u + 1} Λ]).obj K ⟶ (R(a)_![ModuleCat.{u + 1} Λ]).obj K :=
  haveI : QuasiCompact (c.c₁ ≫ a) := c.quasiCompact
  lowerShriekOperatorMk c.c₁ c.c₂ c.w c.coeff

/-- The *global operator* `T_c(u)` on `RΓ_c(X, K) = RΓ(s, Ra_! K)` of a cohomological
correspondence with proper pullback leg `c₂`:
```
Ra_! K ⟶ Ra_! Rc₂_* Lc₂^* K ≅ Ra_! Rc₂_! Lc₂^* K ≅ R(c₂ ≫ a)_! Lc₂^* K
  = R(c₁ ≫ a)_! Lc₂^* K --u--> R(c₁ ≫ a)_! Rc₁^! K ≅ Ra_! Rc₁_! Rc₁^! K ⟶ Ra_! K,
```
followed by `RΓ(s, -)`. -/
noncomputable def globalOperator [QuasiCompact a] [HasCompactification a]
    [HasCompactification (c.c₁ ≫ a)] [IsProper c.c₂] :
    (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K ⟶
      (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K :=
  (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) s).map c.lowerShriekOperator

end CohomologicalCorrespondence

/-! ### Graph correspondences -/

omit [Finite Λ] in
/-- Two congruence isomorphisms of the lower shriek compose to a congruence isomorphism. -/
lemma rightDerivedLowerShriekCongrIso_hom_comp_hom {Y Z : Scheme.{u}} {f f' f'' : Y ⟶ Z}
    [HasCompactification f] [HasCompactification f'] [HasCompactification f'']
    (e : f = f') (e' : f' = f'') :
    (rightDerivedLowerShriekCongrIso Λ e).hom ≫ (rightDerivedLowerShriekCongrIso Λ e').hom =
      (rightDerivedLowerShriekCongrIso Λ (e.trans e')).hom := by
  subst e e'
  simp [rightDerivedLowerShriekCongrIso]

/-- The counit of an adjunction `I ⊣ U` with `I ≅ 𝟭`, after a functor `G` and a composition
isomorphism `F ≅ I ⋙ G` whose composite with `I ≅ 𝟭` is `F ≅ G`, for abstract functors. -/
lemma map_comp_compIso_hom_app_map_counit_aux {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮]
    {I U : 𝒳 ⥤ 𝒳} {F G : 𝒳 ⥤ 𝒮} (comp : F ≅ I ⋙ G) (idI : I ≅ 𝟭 𝒳) (cg : F ≅ G)
    (hcomp : ∀ K, comp.hom.app K ≫ G.map (idI.hom.app K) = cg.hom.app K)
    {M N : 𝒳} (g : M ⟶ U.obj N) (φ : U.obj N ⟶ N) (ε : I.obj (U.obj N) ⟶ N)
    (hε : I.map φ ≫ idI.hom.app N = ε) :
    F.map g ≫ comp.hom.app _ ≫ G.map ε = cg.hom.app M ≫ G.map (g ≫ φ) := by
  subst hε
  have h₁ := idI.hom.naturality φ
  rw [Functor.id_map] at h₁
  rw [h₁, G.map_comp, reassoc_of% (hcomp (U.obj N)), cg.hom.naturality_assoc, G.map_comp]

/-- The counit of `R(𝟙 X)_! ⊣ R(𝟙 X)^!` after a lower shriek: for `g : M ⟶ R(𝟙)^! N`,
```
R(𝟙 ≫ a)_! M --g--> R(𝟙 ≫ a)_! R(𝟙)^! N ≅ Ra_! R(𝟙)_! R(𝟙)^! N --counit--> Ra_! N
```
is `R(𝟙 ≫ a)_! = Ra_!` followed by `Ra_!` of `g` and `R(𝟙)^! ≅ 𝟭`. -/
lemma rightDerivedLowerShriekCompIso_id_hom_app_counit [QuasiCompact a] [HasCompactification a]
    [HasCompactification (𝟙 X ≫ a)] [QuasiCompact (𝟙 X ≫ a)]
    {M N : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (g : M ⟶ (R(𝟙 X)^![Λ]).obj N) :
    (R(𝟙 X ≫ a)_![ModuleCat.{u + 1} Λ]).map g ≫
        (rightDerivedLowerShriekCompIso Λ (𝟙 X) a).hom.app _ ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map
          ((rightDerivedUpperShriekAdjunction Λ (𝟙 X)).counit.app N) =
      (rightDerivedLowerShriekCongrIso Λ (Category.id_comp a)).hom.app M ≫
        (R(a)_![ModuleCat.{u + 1} Λ]).map (g ≫ (rightDerivedUpperShriekIdIso Λ X).hom.app N) := by
  rw [rightDerivedUpperShriekIdIso_eq]
  exact map_comp_compIso_hom_app_map_counit_aux (rightDerivedLowerShriekCompIso Λ (𝟙 X) a)
    (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X)
    (rightDerivedLowerShriekCongrIso Λ (Category.id_comp a))
    (rightDerivedLowerShriekCompIso_id_left_hom_app Λ a) g _ _
    (rightDerivedUpperShriekAdjunction_id_counit_app Λ X N)

/-- For the graph `(𝟙, h)` of a proper endomorphism `h` over `s`, the pullback along `h`
followed by `R(𝟙 ≫ a)_! = Ra_!` is the pullback `h^♯` on compactly supported cohomology. -/
lemma correspondencePullback_comp_whiskerLeft [QuasiCompact a] [HasCompactification a]
    (h : X ⟶ X) [IsProper h] (hh : h ≫ a = a) [HasCompactification (𝟙 X ≫ a)]
    [QuasiCompact (𝟙 X ≫ a)] (w : 𝟙 X ≫ a = h ≫ a) :
    correspondencePullback (𝟙 X) h w ≫
        Functor.whiskerLeft _ (rightDerivedLowerShriekCongrIso Λ (Category.id_comp a)).hom =
      lowerShriekPullback Λ h hh := by
  rw [correspondencePullback, lowerShriekPullback]
  simp only [Category.assoc, ← Functor.whiskerLeft_comp,
    rightDerivedLowerShriekCongrIso_hom_comp_hom]

/-- The global operator of a graph correspondence, before taking global sections, for a
coefficient map `cf : Lh^* K ⟶ R(𝟙 X)^! K` reading as `ψ` through `R(𝟙 X)^! ≅ 𝟭`: it is
`Ra_! ψ ∘ h^♯`. -/
lemma lowerShriekOperatorMk_id [QuasiCompact a] [HasCompactification a] (h : X ⟶ X) [IsProper h]
    (hh : h ≫ a = a) [HasCompactification (𝟙 X ≫ a)] [QuasiCompact (𝟙 X ≫ a)]
    (w : 𝟙 X ≫ a = h ≫ a) (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K)
    (cf : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ (R(𝟙 X)^![Λ]).obj K)
    (hcf : cf ≫ (rightDerivedUpperShriekIdIso Λ X).hom.app K = ψ) :
    lowerShriekOperatorMk (𝟙 X) h w cf =
      (lowerShriekPullback Λ h hh).app K ≫ (R(a)_![ModuleCat.{u + 1} Λ]).map ψ := by
  rw [lowerShriekOperatorMk, rightDerivedLowerShriekCompIso_id_hom_app_counit, hcf,
    ← correspondencePullback_comp_whiskerLeft h hh w]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]

namespace CohomologicalCorrespondence

variable [IsSeparated a] [LocallyOfFiniteType a] [QuasiCompact a] [HasCompactification a]

instance (h : X ⟶ X) (hh : h ≫ a = a) (v : (D((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    HasCompactification ((graph Λ h hh v).c₁ ≫ a) :=
  HasCompactification.of_eq (Category.id_comp a).symm

instance (h : X ⟶ X) [IsProper h] (hh : h ≫ a = a)
    (v : (D((h)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) : IsProper (graph Λ h hh v).c₂ :=
  inferInstanceAs (IsProper h)

/-- The graph correspondence of `h` with coefficient `Lh^* K ≅ Dh^* K --ψ--> K`. -/
noncomputable abbrev graphOfLeftDerived (h : X ⟶ X) (hh : h ≫ a = a)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) : CohomologicalCorrespondence Λ a K :=
  graph Λ h hh ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) h).inv.app K ≫ ψ)

omit [HasCompactification a] in
/-- The coefficient map of the graph correspondence with coefficient `ψ`, read through
`R(𝟙 X)^! ≅ 𝟭`, is `ψ`. -/
lemma coeff_graphOfLeftDerived_comp (h : X ⟶ X) (hh : h ≫ a = a)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (graphOfLeftDerived h hh ψ).coeff ≫ (rightDerivedUpperShriekIdIso Λ X).hom.app K = ψ := by
  rw [coeff]
  dsimp only [graphOfLeftDerived, graph]
  simp

/-- **The global operator of a graph correspondence**: for a proper endomorphism `h` of `X` over
`s` and `ψ : Lh^* K ⟶ K`, the global operator of the graph correspondence `(𝟙, h)` with
coefficient `ψ` is the operator `T(ψ) = RΓ_c(X, ψ) ∘ h^♯`. -/
theorem globalOperator_graph (h : X ⟶ X) [IsProper h] (hh : h ≫ a = a)
    (ψ : L((h)^*[ModuleCat.{u + 1} Λ]).obj K ⟶ K) :
    (graphOfLeftDerived h hh ψ).globalOperator = correspondenceOperator Λ h hh ψ := by
  have : HasCompactification (𝟙 X ≫ a) := HasCompactification.of_eq (Category.id_comp a).symm
  have : QuasiCompact (𝟙 X ≫ a) := by
    rw [Category.id_comp]
    infer_instance
  rw [globalOperator, correspondenceOperator, lowerShriekOperator]
  exact congrArg _ (lowerShriekOperatorMk_id h hh _ ψ _ (coeff_graphOfLeftDerived_comp h hh ψ))

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
