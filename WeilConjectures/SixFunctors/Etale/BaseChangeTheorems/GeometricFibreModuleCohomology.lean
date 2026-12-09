/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.GeometricFibreCohomology
import all WeilConjectures.AlgebraicGeometry.StrictlyHenselianSectionsStalk

/-!
# Cohomology of geometric fibres with coefficients in a ring

Let `Λ` be a commutative ring, `f : X ⟶ Y` proper and `ȳ : Spec Ω ⟶ Y` a geometric point, with
geometric fibre `X_ȳ = X ×_Y Spec Ω` and projection `i : X_ȳ ⟶ X`. For a bounded below
complex `K` of étale sheaves of `Λ`-modules on `X` whose cohomology sheaves are torsion as
abelian sheaves, the derived stalk of `Rf_* K` at `ȳ` is `RΓ(X_ȳ, i^* K)` in `D⁺(Λ)`
(`AlgebraicGeometry.Etale.moduleSheafFiberRightDerivedLowerStarIsoOfIsProper`).

## Main statements

- `AlgebraicGeometry.Etale.moduleSheafFiberRightDerivedLowerStarIsoOfIsProper`:
  `(Rf_* K)_ȳ ≅ RΓ(X_ȳ, i^* K)` for `K ∈ D⁺(X_ét, Λ)` with torsion cohomology sheaves.
- `AlgebraicGeometry.Etale.cohomology_geometricFibres_of_torsion`: this isomorphism, together
  with `(Rᵠf_* F)_ȳ ≃ Hᵠ(X_ȳ, i^* F)` for every torsion sheaf `F` of `Λ`-modules.

## Implementation details

The proof is that of `AlgebraicGeometry.Etale.sheafFiberRightDerivedLowerStarIsoOfIsProper`,
with the global germ `Γ(Y, -) ⟶ (-)_ȳ` of sheaves of `Λ`-modules
(`AlgebraicGeometry.Etale.moduleGlobalGerm`), which is invertible over a strictly henselian
local base.
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

attribute [local instance] GrothendieckTopology.Point.sheafFiber_additive

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- The global germ `Γ(Y, F) ⟶ F_t` of sheaves of `Λ`-modules at a geometric point `t`. -/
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
geometric point over the closed point is invertible. -/
theorem isIso_moduleGlobalGerm {R : Type u} [CommRing R]
    (hR : IsStrictlyHenselianLocalRing R) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of R)) (hs : s default = IsLocalRing.closedPoint R) :
    IsIso (moduleGlobalGerm (Λ := Λ) s) := by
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
    let := h F
    infer_instance
  let : IsStrictlyHenselianLocalRing R := hR
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  let : LocallySmall.{u} (Spec (.of R)).Etale := locallySmall_self _
  let Φ := pointSmallEtale s
  let T := Scheme.Etale.mk (𝟙 (Spec (.of R)))
  let t : Φ.fiber.obj T := Over.homMk s (Category.comp_id s)
  have hsec (X : (Spec (.of R)).Etale) (x : Φ.fiber.obj X) :
      ∃ g : T ⟶ X, Φ.fiber.map g t = x := by
    obtain ⟨σ, hσ, hsσ⟩ := strictlyHenselianSections_pointedSection hR X.hom x.left s x.w hs
    refine ⟨MorphismProperty.Over.homMk σ hσ, ?_⟩
    apply Over.OverMorphism.ext
    exact hsσ
  intro F
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro a b hab
    obtain ⟨Y, f, y, _, heq⟩ :=
      (Φ.toPresheafFiber_eq_iff' (P := F.obj) T t a b).mp hab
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
    refine ⟨F.obj.map g.op a, ?_⟩
    rw [Φ.toPresheafFiber_w_apply, hg]

/-- The derived global germ `RΓ(X, -) ⟶ (Rf_* -)_t` of complexes of sheaves of `Λ`-modules,
for `f : X ⟶ Y` and a geometric point `t` of `Y`. -/
noncomputable def derivedModuleGlobalGerm {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y) :
    (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).rightDerivedFunctorPlus ⟶
      (f)_*[ModuleCat.{u + 1} Λ].rightDerivedFunctorPlus ⋙
        (pointSmallEtale t).sheafFiber.mapDerivedCategoryPlus := by
  letI := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
  exact (Functor.rightDerivedFunctorPlusCompIso' _ _
    (lowerStarCompGlobalSectionsIso (ModuleCat.{u + 1} Λ) f)).inv ≫
    Functor.whiskerLeft (f)_*[ModuleCat.{u + 1} Λ].rightDerivedFunctorPlus
      (Functor.rightDerivedFunctorPlusNatTrans (moduleGlobalGerm t) ≫
        (pointSmallEtale t).sheafFiber.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.hom)

/-- If the global germ is invertible, so is the derived global germ. -/
theorem isIso_derivedModuleGlobalGerm {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y)
    [IsIso (moduleGlobalGerm (Λ := Λ) t)] : IsIso (derivedModuleGlobalGerm (Λ := Λ) f t) := by
  unfold derivedModuleGlobalGerm
  infer_instance

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y)

/-- **Cohomology of geometric fibres** with coefficients in a ring `Λ`: let `f : X ⟶ Y` be
proper, `ȳ : Spec Ω ⟶ Y` a geometric point with geometric fibre `X_ȳ = X ×_Y Spec Ω` and
projection `i : X_ȳ ⟶ X`, and let `K ∈ D⁺(X_ét, Λ)` have torsion cohomology sheaves. Then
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
  have : IsIso (moduleGlobalGerm (Λ := Λ) t₀) := by
    have hΩ : IsStrictlyHenselianLocalRing Ω :=
      (isStrictlyHenselianLocalRing_iff_henselianLocalRing_and_isSepClosed Ω).2
        ⟨inferInstance, inferInstance⟩
    refine isIso_moduleGlobalGerm hΩ t₀ ?_
    exact Subsingleton.elim _ _
  have := isIso_derivedModuleGlobalGerm (Λ := Λ) (pullback.snd f y) t₀
  have : IsIso ((derivedBaseChangeMapPlus (ModuleCat.{u + 1} Λ) sq.toCommSq).app K) :=
    isIso_baseChange_of_isProper_of_torsionHomology Λ sq K hK
  (Functor.mapDerivedCategoryPlusNatIso (GrothendieckTopology.Point.sheafFiberIso
      (pointSmallEtaleCongr (specResidueFieldIso Ω) y).symm)).app _ ≪≫
    (Functor.mapDerivedCategoryPlusNatIso (upperStarCompSheafFiberIso _ y t₀).symm).app _ ≪≫
    (Functor.mapDerivedCategoryPlusCompIso _ _).app _ ≪≫
    D+((pointSmallEtale t₀).sheafFiber).mapIso
      (asIso ((derivedBaseChangeMapPlus (ModuleCat.{u + 1} Λ) sq.toCommSq).app K)) ≪≫
    (asIso ((derivedModuleGlobalGerm (pullback.snd f y) t₀).app _)).symm

variable (Λ) in
/-- **Cohomology of geometric fibres** of a proper morphism `f : X ⟶ Y` at a geometric point
`ȳ : Spec Ω ⟶ Y`, with geometric fibre `X_ȳ = X ×_Y Spec Ω`, projection `i : X_ȳ ⟶ X` and
coefficients in a commutative ring `Λ`.

1. For `K ∈ D⁺(X_ét, Λ)` with torsion cohomology sheaves, `(Rf_* K)_ȳ ≅ RΓ(X_ȳ, i^* K)`.
2. For a torsion sheaf `F` of `Λ`-modules and `q ≥ 0`, `(Rᵠf_* F)_ȳ ≃ Hᵠ(X_ȳ, i^* F)`. -/
theorem cohomology_geometricFibres_of_torsion :
    (∀ (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))),
      DerivedCategory.Plus.moduleTorsionHomology Λ X K →
        Nonempty (D+((pointSmallEtale y).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
            (R+((f)_*[ModuleCat.{u + 1} Λ]).obj K) ≅
          R+(Sheaf.Γ (pullback f y).smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj
            (D+((pullback.fst f y)^*[ModuleCat.{u + 1} Λ]).obj K))) ∧
    ∀ (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) [IsTorsionModuleSheaf F] (q : ℕ),
      Nonempty (((pointSmallEtale y).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
          ((_root_.DerivedCategory.homologyFunctor _ (q : ℤ)).obj
            ((R((f)_*[ModuleCat.{u + 1} Λ])).obj
              ((_root_.DerivedCategory.singleFunctor _ 0).obj F))) ≃+
        Sheaf.H ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((pullback.fst f y)^*[ModuleCat.{u + 1} Λ].obj F)) q) :=
  ⟨fun K hK ↦ ⟨moduleSheafFiberRightDerivedLowerStarIsoOfIsProper f y K hK⟩,
    fun F _ q ↦ nonempty_addEquiv_sheafFiber_homology_rightDerivedLowerStar_of_isProper f y F q⟩

end AlgebraicGeometry.Etale
