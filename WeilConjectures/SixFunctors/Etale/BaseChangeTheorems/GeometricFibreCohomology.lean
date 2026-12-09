/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DerivedGlobalGerm
public import WeilConjectures.AlgebraicGeometry.StrictLocalGlobalGermIso
public import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.Proper
public import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.GeometricFibreStalk
import all WeilConjectures.AlgebraicGeometry.StrictlyHenselianSectionsStalk

/-!
# Cohomology of geometric fibres of a proper morphism

Let `f : X ⟶ Y` be proper and `ȳ : Spec Ω ⟶ Y` a geometric point (`Ω` separably closed), with
geometric fibre `X_ȳ = X ×_Y Spec Ω` and projection `i : X_ȳ ⟶ X`. For a bounded below complex
`K` of abelian étale sheaves on `X` with torsion cohomology sheaves, the derived stalk of `Rf_* K`
at `ȳ` is the derived global sections `RΓ(X_ȳ, i^* K)` of the restriction of `K` to the fibre
(`AlgebraicGeometry.Etale.sheafFiberRightDerivedLowerStarIsoOfIsProper`). Its degreewise form for
a sheaf of modules over a finite ring is
`AlgebraicGeometry.Etale.nonempty_addEquiv_sheafFiber_homology_rightDerivedLowerStar_of_isProper`.

## Main statements

- `AlgebraicGeometry.Etale.sheafFiberRightDerivedLowerStarIsoOfIsProper`:
  `(Rf_* K)_ȳ ≅ RΓ(X_ȳ, i^* K)`.
- `AlgebraicGeometry.Etale.moduleSheafFiberRightDerivedLowerStarIsoOfIsProper`: the same
  isomorphism in `D⁺(Λ)`, for `K ∈ D⁺(X_ét, Λ)` with torsion cohomology sheaves.
- `AlgebraicGeometry.Etale.cohomology_geometricFibres`: the derived and the degreewise statements.

## Implementation details

The isomorphism applies proper base change (`AlgebraicGeometry.Etale.isIso_baseChange_of_isProper`)
to the cartesian square of the geometric fibre, so that the stalk of `Rf_* K` at `ȳ` is the stalk
of `R(f_ȳ)_* (i^* K)` at the closed point of `Spec Ω`. Over the strictly local scheme `Spec Ω`,
taking the stalk at the closed point is taking global sections
(`AlgebraicGeometry.Etale.strictLocal_globalGerm_isIso`), and `RΓ(Spec Ω, R(f_ȳ)_* -) = RΓ(X_ȳ, -)`
(`AlgebraicGeometry.Etale.derivedGlobalGerm`).

As for `AlgebraicGeometry.Etale.isIso_baseChange_of_isProper_of_torsionHomology`, the statement is
made on the étale site rather than the pro-étale site.
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance] GrothendieckTopology.Point.sheafFiber_additive

/-- The closed point `Spec κ(Ω) ⟶ Spec Ω` of the spectrum of a field `Ω`, as an isomorphism. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.specResidueFieldIso (Ω : Type u) [Field Ω] :
    Spec (.of (IsLocalRing.ResidueField Ω)) ≅ Spec (.of Ω) :=
  have : IsIso (CommRingCat.ofHom (IsLocalRing.residue Ω)) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(IsLocalRing.residue Ω).injective, IsLocalRing.residue_surjective⟩
  asIso (Spec.map (CommRingCat.ofHom (IsLocalRing.residue Ω)))

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y)

/-- **Cohomology of geometric fibres**: let `f : X ⟶ Y` be proper, `ȳ : Spec Ω ⟶ Y` a geometric
point with geometric fibre `X_ȳ = X ×_Y Spec Ω` and projection `i : X_ȳ ⟶ X`, and let
`K ∈ D⁺(X_ét)` have torsion cohomology sheaves. Then the derived stalk at `ȳ` of `Rf_* K` is
canonically isomorphic to the derived global sections of `i^* K` on the geometric fibre:
`(Rf_* K)_ȳ ≅ RΓ(X_ȳ, i^* K)`. -/
noncomputable def sheafFiberRightDerivedLowerStarIsoOfIsProper
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.torsionHomology X K) :
    D+((pointSmallEtale y).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
        (R+((f)_*[AddCommGrpCat.{u + 1}]).obj K) ≅
      R+(Sheaf.Γ (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (D+((pullback.fst f y)^*[AddCommGrpCat.{u + 1}]).obj K) :=
  let sq := IsPullback.of_hasPullback f y
  let t₀ := (specResidueFieldIso Ω).hom
  have : IsIso (globalGerm t₀) := (strictLocal_globalGerm_isIso (RingHom.id Ω)).2
  have := isIso_derivedGlobalGerm (pullback.snd f y) t₀
  have : IsIso ((baseChange AddCommGrpCat.{u + 1} sq.toCommSq).app K) :=
    isIso_baseChange_of_isProper sq K hK
  have : IsIso ((derivedBaseChangeMapPlus AddCommGrpCat.{u + 1} sq.toCommSq).app K) := by
    rwa [← baseChange_eq_derivedBaseChangeMapPlus]
  (Functor.mapDerivedCategoryPlusNatIso (GrothendieckTopology.Point.sheafFiberIso
      (pointSmallEtaleCongr (specResidueFieldIso Ω) y).symm)).app _ ≪≫
    (Functor.mapDerivedCategoryPlusNatIso (upperStarCompSheafFiberIso _ y t₀).symm).app _ ≪≫
    (Functor.mapDerivedCategoryPlusCompIso _ _).app _ ≪≫
    D+((pointSmallEtale t₀).sheafFiber).mapIso
      (asIso ((derivedBaseChangeMapPlus AddCommGrpCat.{u + 1} sq.toCommSq).app K)) ≪≫
    (asIso ((derivedGlobalGerm (pullback.snd f y) t₀).app _)).symm

/-- **Cohomology of geometric fibres** of a proper morphism `f : X ⟶ Y` at a geometric point
`ȳ : Spec Ω ⟶ Y`, with geometric fibre `X_ȳ = X ×_Y Spec Ω` and projection `i : X_ȳ ⟶ X`.

1. For `K ∈ D⁺(X_ét)` with torsion cohomology sheaves, `(Rf_* K)_ȳ ≅ RΓ(X_ȳ, i^* K)`.
2. For a sheaf `F` of modules over a finite ring `Λ` and `q ≥ 0`,
   `(Rᵠf_* F)_ȳ ≃ Hᵠ(X_ȳ, i^* F)`. -/
theorem cohomology_geometricFibres :
    (∀ (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})),
      DerivedCategory.Plus.torsionHomology X K →
        Nonempty (D+((pointSmallEtale y).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
            (R+((f)_*[AddCommGrpCat.{u + 1}]).obj K) ≅
          R+(Sheaf.Γ (pullback f y).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (D+((pullback.fst f y)^*[AddCommGrpCat.{u + 1}]).obj K))) ∧
    ∀ (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
      (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (q : ℕ),
      Nonempty (((pointSmallEtale y).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
          ((_root_.DerivedCategory.homologyFunctor _ (q : ℤ)).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj
              ((_root_.DerivedCategory.singleFunctor _ 0).obj F))) ≃+
        Sheaf.H ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((pullback.fst f y)^*[ModuleCat.{u + 1} Λ].obj F)) q) :=
  ⟨fun K hK ↦ ⟨sheafFiberRightDerivedLowerStarIsoOfIsProper f y K hK⟩,
    fun _ _ _ F q ↦ nonempty_addEquiv_sheafFiber_homology_rightDerivedLowerStar_of_isProper f y F q⟩

section Module

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The global germ `Γ(Y, F) ⟶ F_t` of sheaves of `Λ`-modules at a geometric point `t` of `Y`,
using the terminal object of the small étale site. -/
noncomputable def moduleGlobalGerm {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ Y) :
    Sheaf.Γ Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⟶ (pointSmallEtale t).sheafFiber :=
  (Sheaf.ΓNatIsoSheafSections _ _
    (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) Y)).hom ≫
    Functor.whiskerLeft (sheafToPresheaf _ _)
      ((pointSmallEtale t).toPresheafFiberNatTrans (Scheme.Etale.mk (𝟙 Y))
        (Over.homMk t (Category.comp_id t)))

set_option backward.isDefEq.respectTransparency false in
/-- Over a strictly henselian local ring, the global germ of sheaves of `Λ`-modules at a
geometric point lying over the closed point is an isomorphism. -/
theorem isIso_moduleGlobalGerm {R : Type u} [CommRing R] [IsLocalRing R]
    (hR : IsStrictlyHenselianLocalRing R) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of R)) (hs : s default = IsLocalRing.closedPoint R) :
    IsIso (moduleGlobalGerm Λ s) := by
  suffices h : ∀ F : Sheaf (Spec (.of R)).smallEtaleTopology (ModuleCat.{u + 1} Λ),
      IsIso ((pointSmallEtale s).toPresheafFiber (Scheme.Etale.mk (𝟙 _))
        (Over.homMk s (Category.comp_id s)) F.obj) by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun F ↦ ?_)
    unfold moduleGlobalGerm
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app,
      GrothendieckTopology.Point.toPresheafFiberNatTrans_app]
    change IsIso ((Sheaf.ΓNatIsoSheafSections _ _
      (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) _)).hom.app F ≫
        (pointSmallEtale s).toPresheafFiber (Scheme.Etale.mk (𝟙 _))
          (Over.homMk s (Category.comp_id s)) F.obj)
    have := h F
    infer_instance
  have : IsStrictlyHenselianLocalRing R := hR
  have : PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  have : LocallySmall.{u} (Spec (.of R)).Etale := locallySmall_self _
  let Φ := pointSmallEtale s
  let T := Scheme.Etale.mk (𝟙 (Spec (.of R)))
  let t : Φ.fiber.obj T := Over.homMk s (Category.comp_id s)
  have hsec (X : (Spec (.of R)).Etale) (x : Φ.fiber.obj X) :
      ∃ g : T ⟶ X, Φ.fiber.map g t = x := by
    obtain ⟨σ, hσ, hsσ⟩ := strictlyHenselianSections_pointedSection hR X.hom x.left s x.w hs
    exact ⟨MorphismProperty.Over.homMk σ hσ, Over.OverMorphism.ext hsσ⟩
  intro F
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro a b hab
    obtain ⟨Y, f, y, _, heq⟩ := (Φ.toPresheafFiber_eq_iff' (P := F.obj) T t a b).mp hab
    obtain ⟨g, _⟩ := hsec Y y
    have hgf : g ≫ f = 𝟙 T := by
      apply MorphismProperty.Over.Hom.ext
      have hf' : f.left ≫ T.hom = Y.hom := f.w
      have hg' : g.left ≫ Y.hom = T.hom := g.w
      change g.left ≫ f.left = 𝟙 _
      have hf'' : f.left = Y.hom := by
        change f.left ≫ 𝟙 _ = Y.hom at hf'
        simpa only [Category.comp_id] using hf'
      rw [hf'']
      exact hg'
    have h := congrArg (F.obj.map g.op) heq
    simpa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hgf] using h
  · intro z
    obtain ⟨X, x, a, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := F.obj) z
    obtain ⟨g, hg⟩ := hsec X x
    exact ⟨F.obj.map g.op a, by rw [Φ.toPresheafFiber_w_apply, hg]⟩

/-- The derived global germ `RΓ(X, -) ⟶ (Rf_* -)_t` of sheaves of `Λ`-modules: the Leray
identification `RΓ(X, -) ≅ RΓ(Y, Rf_* -)` followed by the derived global germ at `t`. -/
noncomputable def moduleDerivedGlobalGerm {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y) :
    (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).rightDerivedFunctorPlus ⟶
      (f)_*[ModuleCat.{u + 1} Λ].rightDerivedFunctorPlus ⋙
        (pointSmallEtale t).sheafFiber.mapDerivedCategoryPlus := by
  letI := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
  exact (Functor.rightDerivedFunctorPlusCompIso' _ _
    (lowerStarCompGlobalSectionsIso (ModuleCat.{u + 1} Λ) f)).inv ≫
    Functor.whiskerLeft (f)_*[ModuleCat.{u + 1} Λ].rightDerivedFunctorPlus
      (Functor.rightDerivedFunctorPlusNatTrans (moduleGlobalGerm Λ t) ≫
        (pointSmallEtale t).sheafFiber.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.hom)

/-- If the global germ at `t` is invertible, so is the derived global germ. -/
lemma isIso_moduleDerivedGlobalGerm {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y)
    [IsIso (moduleGlobalGerm Λ t)] : IsIso (moduleDerivedGlobalGerm Λ f t) := by
  unfold moduleDerivedGlobalGerm
  infer_instance

variable {Λ} in
/-- **Cohomology of geometric fibres** with `Λ`-module coefficients: let `f : X ⟶ Y` be proper,
`ȳ : Spec Ω ⟶ Y` a geometric point with geometric fibre `X_ȳ = X ×_Y Spec Ω` and projection
`i : X_ȳ ⟶ X`, and let `K ∈ D⁺(X_ét, Λ)` have torsion cohomology sheaves. Then
`(Rf_* K)_ȳ ≅ RΓ(X_ȳ, i^* K)` in `D⁺(Λ)`. -/
noncomputable def moduleSheafFiberRightDerivedLowerStarIsoOfIsProper
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (hK : DerivedCategory.Plus.moduleTorsionHomology Λ X K) :
    D+((pointSmallEtale y).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        (R+((f)_*[ModuleCat.{u + 1} Λ]).obj K) ≅
      R+(Sheaf.Γ (pullback f y).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj
        (D+((pullback.fst f y)^*[ModuleCat.{u + 1} Λ]).obj K) :=
  let sq := IsPullback.of_hasPullback f y
  let t₀ := (specResidueFieldIso Ω).hom
  have : IsIso (moduleGlobalGerm Λ t₀) := by
    refine isIso_moduleGlobalGerm Λ
      ((isStrictlyHenselianLocalRing_iff_henselianLocalRing_and_isSepClosed Ω).2
        ⟨inferInstance, inferInstance⟩) t₀ ?_
    change Spec.map _ _ = _
    rw [Spec.map_apply, Subsingleton.elim (default : Spec (.of (IsLocalRing.ResidueField Ω)))
      (IsLocalRing.closedPoint (IsLocalRing.ResidueField Ω))]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue Ω)
  have := isIso_moduleDerivedGlobalGerm Λ (pullback.snd f y) t₀
  have := isIso_baseChange_of_isProper_of_torsionHomology Λ sq K hK
  (Functor.mapDerivedCategoryPlusNatIso (GrothendieckTopology.Point.sheafFiberIso
      (pointSmallEtaleCongr (specResidueFieldIso Ω) y).symm)).app _ ≪≫
    (Functor.mapDerivedCategoryPlusNatIso (upperStarCompSheafFiberIso _ y t₀).symm).app _ ≪≫
    (Functor.mapDerivedCategoryPlusCompIso _ _).app _ ≪≫
    D+((pointSmallEtale t₀).sheafFiber).mapIso
      (asIso ((derivedBaseChangeMapPlus (ModuleCat.{u + 1} Λ) sq.toCommSq).app K)) ≪≫
    (asIso ((moduleDerivedGlobalGerm Λ (pullback.snd f y) t₀).app _)).symm

end Module

end AlgebraicGeometry.Etale
