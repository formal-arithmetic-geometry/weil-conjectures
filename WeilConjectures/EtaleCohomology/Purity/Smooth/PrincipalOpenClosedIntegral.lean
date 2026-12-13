/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassPrincipal
public import WeilConjectures.AlgebraicGeometry.CartierPoleBoundaryPrincipal
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.ConstantSheafExtendScalarsInt
public import WeilConjectures.AlgebraicGeometry.SupportedIntegralStalks
public import WeilConjectures.CategoryTheory.Sites.ConstantSheafSection

/-!
# The integral open–closed sequence of a principal divisor

Let `i : V(f) ⟶ T` be cut out by a global function `f`, with complement `j : T_f ⟶ T`, and let
`0 → L → ℤ → i_* ℤ → 0` be a short exact sequence in which `L` corepresents the sections over
`T_f`, with `L ⟶ ℤ` corresponding to `1`.

* The inclusion `j_! j^* Λ ⟶ Λ ≅ Λ ⊗ ℤ` lifts through `Λ ⊗ L ⟶ Λ ⊗ ℤ`
  (`AlgebraicGeometry.Etale.exists_openClosedShortComplex_f_lift`).
* On `T_f` the map `L ⟶ ℤ` is an isomorphism
  (`AlgebraicGeometry.Etale.isIso_upperStar_map_of_shortExact`), and through it the restriction
  of the morphism `L ⟶ 𝔾ₘ` of the unit `f|_{T_f}` is the morphism `ℤ ⟶ 𝔾ₘ` of this unit
  (`AlgebraicGeometry.Etale.upperStar_map_symm_comp_upperStarGmSheafToGmSheaf`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

/-- The restriction along `V ⟶ T` of the global section `m(1)` of a morphism `m : ℤ ⟶ F` out of
the constant sheaf is the value of `m` on the section `1` over `V`. -/
lemma _root_.CategoryTheory.Sheaf.map_constantSection {C : Type*} [Category* C]
    {J : GrothendieckTopology C} [HasWeakSheafify J AddCommGrpCat.{u + 1}] {T : C}
    (hT : IsTerminal T) (V : C) {F : Sheaf J AddCommGrpCat.{u + 1}}
    (m : (constantSheaf J AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ F) :
    F.obj.map (hT.from V).op (Sheaf.constantSection hT m) =
      m.hom.app (Opposite.op V) ((toSheafify J ((Functor.const Cᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app (Opposite.op V) (ULift.up 1)) := by
  rw [Sheaf.constantSection_eq, constantSheafAdj_unit_app_eq_toSheafify]
  erw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  rfl

/-- The global section `1 ↦ v` of the morphism `ℤ ⟶ 𝔾ₘ` of a unit `v`. -/
lemma constantSection_constantSheafULiftIntIso_hom_comp_unitToGmSheaf {X : Scheme.{u}}
    (v : Γ(X, ⊤)ˣ) :
    Sheaf.constantSection terminalIsTerminal (X.constantSheafULiftIntIso.hom ≫ unitToGmSheaf v) =
      gmSection v := by
  rw [Sheaf.constantSection, Scheme.constantSheafULiftIntIso, Functor.mapIso_hom,
    Adjunction.homEquiv_naturality_left, unitToGmSheaf, Equiv.apply_symm_apply]
  exact (zmodToGmSections_natCast 0 v (pow_zero v) 1).trans (by rw [pow_one])

/-- Let `g : X ⟶ Y` be étale and `v` a unit of `X`. A global section `s` of `g_* 𝔾ₘ` whose
restriction to `X` (as an étale `Y`-scheme) is the image of `v` under `𝔾ₘ ⟶ g_* 𝔾ₘ`
corresponds to the global section `v` of `𝔾ₘ` on `X`. -/
lemma lowerStarCompSheafSectionsTerminalIso_hom_app_gmSheaf {X Y : Scheme.{u}} (g : X ⟶ Y)
    [Etale g] (v : Γ(X, ⊤)ˣ)
    (s : ((Etale.lowerStar AddCommGrpCat.{u + 1} g).obj X.gmSheaf).obj.obj
      (Opposite.op (⊤_ Y.Etale)))
    (hs : ((Etale.lowerStar AddCommGrpCat.{u + 1} g).obj X.gmSheaf).obj.map
        (terminalIsTerminal.from (Scheme.Etale.mk g)).op s =
      (gmSheafToLowerStarGmSheaf g).hom.app (Opposite.op (Scheme.Etale.mk g))
        ⟨Additive.ofMul v⟩) :
    (Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} g).hom.app X.gmSheaf s =
      gmSection v := by
  let a : ⊤_ X.Etale ⟶ g.Etale.obj (Scheme.Etale.mk g) :=
    MorphismProperty.Over.homMk (pullback.lift (⊤_ X.Etale).hom (⊤_ X.Etale).hom rfl)
      (pullback.lift_snd _ _ _)
  have ha : (PreservesTerminal.iso g.Etale).inv =
      a ≫ g.Etale.map (terminalIsTerminal.from (Scheme.Etale.mk g)) :=
    (terminalIsTerminal.ofIso (PreservesTerminal.iso g.Etale).symm).hom_ext _ _
  have hι : (Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} g).hom.app
      X.gmSheaf s = X.gmSheaf.obj.map (PreservesTerminal.iso g.Etale).inv.op s :=
    rfl
  rw [hι, ha, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  erw [hs]
  apply ULift.ext
  apply Additive.toMul.injective
  apply Units.ext
  refine (X.gmPresheaf_map_apply a _).trans ?_
  have h1 : ((Additive.toMul ((gmSheafToLowerStarGmSheaf g).hom.app
      (Opposite.op (Scheme.Etale.mk g)) ⟨Additive.ofMul v⟩).down : Γ(pullback g g, ⊤)ˣ) :
        Γ(pullback g g, ⊤)) = (pullback.fst g g).appTop (v : Γ(X, ⊤)) :=
    rfl
  have h2 : a.left ≫ pullback.fst g g = (⊤_ X.Etale).hom :=
    pullback.lift_fst _ _ _
  erw [h1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h2]
  rfl

variable (Λ : Type (u + 1)) [CommRing Λ]

section Principal

variable {T : Scheme.{u}} [HasInvertibleExponent Λ T] (f : Γ(T, ⊤))

/-- For `L ⟶ ℤ ⟶ i_* ℤ` short exact, the restriction of `L ⟶ ℤ` to the complement `T_f` of
`i : V(f) ⟶ T` is an isomorphism. -/
theorem isIso_upperStar_map_of_shortExact
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant T)
    (htq : t ≫ supportedIntegralUnit (T.zeroLocusSubschemeι {f}) = 0)
    (hT : (ShortComplex.mk t _ htq).ShortExact) :
    IsIso (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map t) := by
  have hS := hT.map_of_exact ((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}]
  have : Mono (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map t) := hS.mono_f
  have : Epi (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map t) :=
    hS.exact.epi_f ((isZero_upperStar_lowerStar_of_disjoint_range _ _ _
      (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
      _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- A lift of the open–closed inclusion `j_! j^* Λ ⟶ Λ ≅ Λ ⊗ ℤ` through `Λ ⊗ L ⟶ Λ ⊗ ℤ`, for
`L ⟶ ℤ ⟶ i_* ℤ` short exact. -/
theorem exists_openClosedShortComplex_f_lift
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant T)
    (htq : t ≫ supportedIntegralUnit (T.zeroLocusSubschemeι {f}) = 0)
    (hT : (ShortComplex.mk t _ htq).ShortExact) :
    ∃ ψ : (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
        (T.zeroLocusSubschemeι {f})
        (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
        (ordinaryFiniteConstant Λ T)).X₁ ⟶ (extendScalars Λ T).obj L,
      ψ ≫ (extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom) =
        (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f})
          (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
          (ordinaryFiniteConstant Λ T)).f ≫ (constantSheafIsoExtendScalarsInt Λ T).hom := by
  have : IsIso (((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ].map
      ((extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom))) := by
    refine (NatIso.isIso_map_iff (upperStarExtendScalarsIso Λ (T.basicOpen f).ι) _).2 ?_
    have := isIso_upperStar_map_of_shortExact f t htq hT
    rw [Functor.comp_map, Functor.map_comp]
    infer_instance
  refine ⟨((openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
    (T.basicOpen f).ι).homEquiv _ _).symm
      (((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ].map (constantSheafIsoExtendScalarsInt Λ T).hom ≫
        inv (((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ].map
          ((extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom)))), ?_⟩
  rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, Adjunction.homEquiv_counit, openClosedShortComplex_f]
  exact (openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
    (T.basicOpen f).ι).counit.naturality _

/-- Let `L ⟶ ℤ ⟶ i_* ℤ` be short exact, with `L` corepresenting the sections over `T_f` through
`η`, and `L ⟶ ℤ` corresponding to `1`. On `T_f`, identified with `ℤ` through `L ⟶ ℤ`, the
restriction of the morphism `L ⟶ 𝔾ₘ` given by the unit `f|_{T_f}` is the morphism `ℤ ⟶ 𝔾ₘ` of
this unit. -/
theorem upperStar_map_symm_comp_upperStarGmSheafToGmSheaf
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant T)
    (htq : t ≫ supportedIntegralUnit (T.zeroLocusSubschemeι {f}) = 0)
    (hT : (ShortComplex.mk t _ htq).ShortExact)
    (η : ∀ A : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1},
      (L ⟶ A) ≃+ A.obj.obj (Opposite.op (Scheme.Etale.mk (T.basicOpen f).ι)))
    (hη : ∀ {A B} (φ : A ⟶ B) (g : L ⟶ A),
      η B (g ≫ φ) = φ.hom.app (Opposite.op (Scheme.Etale.mk (T.basicOpen f).ι)) (η A g))
    (hηt : η (supportedIntegralConstant T) t = (toSheafify T.smallEtaleTopology
      ((Functor.const T.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app
        (Opposite.op (Scheme.Etale.mk (T.basicOpen f).ι)) ⟨1⟩)
    (ψU : (T.basicOpen f).toScheme.constantSheafInt ⟶
      ((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].obj L)
    (hψU : ψU ≫ ((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
        (t ≫ T.constantSheafULiftIntIso.hom) =
      (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).inv.app _) :
    ψU ≫ ((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
        ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) ≫
      upperStarGmSheafToGmSheaf (T.basicOpen f).ι = unitToGmSheaf (T.basicOpenUnit f) := by
  have := isIso_upperStar_map_of_shortExact f t htq hT
  have hψ : (T.basicOpen f).toScheme.constantSheafULiftIntIso.hom ≫ ψU =
      (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).inv.app
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ≫
        inv (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map t) := by
    rw [IsIso.eq_comp_inv, ← cancel_mono (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
      T.constantSheafULiftIntIso.hom), Category.assoc, Category.assoc, ← Functor.map_comp, hψU]
    simp only [Scheme.constantSheafULiftIntIso, Functor.mapIso_hom]
    exact (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).inv.naturality _
  obtain ⟨Wb, hWb⟩ : ∃ Wb, ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1}
      (T.basicOpen f).ι).homEquiv _ _).symm Wb =
        inv (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map t) ≫
          ((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
            ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) ≫
          upperStarGmSheafToGmSheaf (T.basicOpen f).ι :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have htW : t ≫ Wb = (η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩ ≫
      gmSheafToLowerStarGmSheaf (T.basicOpen f).ι := by
    apply ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1}
      (T.basicOpen f).ι).homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm, hWb, IsIso.hom_inv_id_assoc,
      upperStarGmSheafToGmSheaf, Adjunction.homEquiv_naturality_left_symm]
  rw [← cancel_epi (T.basicOpen f).toScheme.constantSheafULiftIntIso.hom, ← Category.assoc, hψ]
  apply Sheaf.constantSection_injective terminalIsTerminal
  rw [constantSection_constantSheafULiftIntIso_hom_comp_unitToGmSheaf, Category.assoc, ← hWb,
    Adjunction.homEquiv_counit, ← Category.assoc, Sheaf.constantSection_comp,
    upperStarConstantSheafIso]
  erw [Sheaf.constantSection_leftAdjointUniq_inv_app_comp]
  have key (x) : (((T.basicOpen f).ι)_*[AddCommGrpCat.{u + 1}] ⋙
      (sheafSections T.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (Opposite.op (⊤_ T.Etale))).map
      ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} (T.basicOpen f).ι).counit.app
        (T.basicOpen f).toScheme.gmSheaf)
      (((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} (T.basicOpen f).ι).unit.app
        (((T.basicOpen f).ι)_*[AddCommGrpCat.{u + 1}].obj
          (T.basicOpen f).toScheme.gmSheaf)).hom.app (Opposite.op (⊤_ T.Etale)) x) = x :=
    congrArg (fun k ↦ k.hom.app (Opposite.op (⊤_ T.Etale)) x)
      ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1}
        (T.basicOpen f).ι).right_triangle_components (T.basicOpen f).toScheme.gmSheaf)
  refine (NatTrans.naturality_apply
    (lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).hom
    ((upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} (T.basicOpen f).ι).counit.app
      (T.basicOpen f).toScheme.gmSheaf) _).symm.trans ?_
  rw [key]
  apply lowerStarCompSheafSectionsTerminalIso_hom_app_gmSheaf
  rw [Sheaf.map_constantSection, ← hηt, ← hη, htW, hη, AddEquiv.apply_symm_apply]

end Principal

end AlgebraicGeometry.Etale
