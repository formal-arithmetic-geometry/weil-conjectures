/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassPrincipal
public import WeilConjectures.AlgebraicGeometry.CartierPoleBoundaryPrincipal
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineSheafIso
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.ConstantSheafExtendScalarsInt
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IntegralGeneratorExtendScalars
public import WeilConjectures.AlgebraicGeometry.SupportedIntegralStalks
public import WeilConjectures.AlgebraicGeometry.ScalarUnitExt
public import WeilConjectures.AlgebraicGeometry.EtaleSupportedIntegralDerivedUnit
public import WeilConjectures.SixFunctors.Etale.UpperLowerStar.ExtendScalarsExact
import all WeilConjectures.AlgebraicGeometry.SupportedDerivedUnitForget

/-!
# The supported Kummer boundary of a principal divisor as an extension class

Let `i : V(f) ⟶ T` be cut out by a global function `f` with invertible ideal, with complement
`j : T_f ⟶ T`, and let `κ ∈ Ext²(i_* Λ, μₙ ⊗ Λ)` be its normalized supported Kummer boundary.
Then `κ` is minus the composite of the extension class of the open–closed sequence
`0 → j_! j^* Λ → Λ → i_* i^* Λ → 0` with the Kummer class of `f` on `j_! j^* Λ`
(`AlgebraicGeometry.Etale.principal_extClass_eq`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]

universe w w'

/-- If `c ↦ η ∘ U(c)` is injective on `Ext^n(P, Q)` and `e : P' ≅ P`, then
`c ↦ (η ≫ U(e⁻¹)) ∘ U(c)` is injective on `Ext^n(P', Q)`. -/
theorem _root_.CategoryTheory.Abelian.Ext.injective_mk₀_comp_mapExactFunctor_of_iso
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [HasExt.{w} C]
    [HasExt.{w'} D] (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] {F : D} {P P' Q : C} (η : F ⟶ U.obj P) (e : P' ≅ P) (n : ℕ)
    (h : Function.Injective (fun c : Abelian.Ext.{w} P Q n ↦
      (Abelian.Ext.mk₀ η).comp (c.mapExactFunctor.{w, w'} U) (zero_add n))) :
    Function.Injective (fun c : Abelian.Ext.{w} P' Q n ↦
      (Abelian.Ext.mk₀ (η ≫ U.map e.inv)).comp (c.mapExactFunctor.{w, w'} U) (zero_add n)) := by
  intro x y hxy
  have hx (z : Abelian.Ext.{w} P' Q n) :
      (Abelian.Ext.mk₀ (η ≫ U.map e.inv)).comp (z.mapExactFunctor.{w, w'} U) (zero_add n) =
        (Abelian.Ext.mk₀ η).comp
          (((Abelian.Ext.mk₀ e.inv).comp z (zero_add n)).mapExactFunctor.{w, w'} U)
          (zero_add n) := by
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
      Abelian.Ext.mk₀_comp_mk₀_assoc]
  have hxy' := h ((hx x).symm.trans (hxy.trans (hx y)))
  have hc := congrArg (fun z ↦ (Abelian.Ext.mk₀ e.hom).comp z (zero_add n)) hxy'
  simpa only [Abelian.Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Abelian.Ext.mk₀_id_comp] using hc

/-- An exact functor commutes with negation on `Ext`. -/
theorem _root_.CategoryTheory.Abelian.Ext.mapExactFunctor_neg
    {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [HasExt.{w} C]
    [HasExt.{w'} D] (U : C ⥤ D) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] {X Y : C} {n : ℕ} (e : Abelian.Ext.{w} X Y n) :
    (-e).mapExactFunctor.{w, w'} U = -e.mapExactFunctor.{w, w'} U := by
  rw [← Functor.mapExtAddHom_apply, map_neg, Functor.mapExtAddHom_apply]

omit [Finite Λ] [NeZero (ringChar Λ)] in
variable {Λ} in
/-- For a short exact sequence `S` of abelian sheaves which stays short exact after extending
scalars to `Λ`, the units `S.Xₖ ⟶ Λ ⊗ S.Xₖ` intertwine the extension classes of `S` and of
`Λ ⊗ S` (the latter viewed as a sequence of abelian sheaves). -/
theorem mk₀_unit_comp_mapExactFunctor_extClass {X : Scheme.{u}}
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})} (hS : S.ShortExact)
    (hS' : (S.map (extendScalars Λ X)).ShortExact) :
    (Abelian.Ext.mk₀ ((extendScalarsAdjunction Λ X).unit.app S.X₃)).comp
        (hS'.extClass.mapExactFunctor (moduleAbelianForget Λ X)) (zero_add 1) =
      hS.extClass.comp (Abelian.Ext.mk₀ ((extendScalarsAdjunction Λ X).unit.app S.X₁))
        (add_zero 1) := by
  let adj := extendScalarsAdjunction Λ X
  let m : S ⟶ (S.map (extendScalars Λ X)).map (moduleAbelianForget Λ X) :=
    { τ₁ := adj.unit.app S.X₁
      τ₂ := adj.unit.app S.X₂
      τ₃ := adj.unit.app S.X₃
      comm₁₂ := (adj.unit.naturality S.f).symm
      comm₂₃ := (adj.unit.naturality S.g).symm }
  rw [Abelian.Ext.mapExactFunctor_extClass]
  exact (hS.extClass_naturality _ m).symm

/-- The extension class of the pullback of a short exact sequence along `φ` is the composite of
`φ` with the extension class of the sequence. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.extClass_pullback {C : Type*} [Category C]
    [Abelian C] [HasExt C] {S : ShortComplex C} (hS : S.ShortExact) {Y : C} (φ : Y ⟶ S.X₃) :
    (hS.pullback φ).extClass = (Abelian.Ext.mk₀ φ).comp hS.extClass (zero_add 1) := by
  have hn := (hS.pullback φ).extClass_naturality hS (S.pullbackHom φ)
  exact (Abelian.Ext.comp_mk₀_id _).symm.trans hn

section Principal

variable {T : Scheme.{u}} [HasInvertibleExponent Λ T]

omit [Finite Λ] [NeZero (ringChar Λ)] [HasInvertibleExponent Λ T] in
/-- The unit `Λ_T ⟶ i_* i^* Λ_T` of the open–closed sequence, followed by `i_*` of
`i^* Λ_T ≅ Λ_Z`, is the supported constant unit. -/
theorem upperStarLowerStarAdjunction_unit_comp_eq_supportedConstantUnit {Z : Scheme.{u}}
    (i : Z ⟶ T) :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app (ordinaryFiniteConstant Λ T) =
      supportedConstantUnit Λ i ≫ (lowerStar (ModuleCat.{u + 1} Λ) i).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).inv.app (ModuleCat.of Λ Λ)) := by
  rw [supportedConstantUnit, Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp,
    Iso.app_hom, Iso.hom_inv_id_app]
  simp

omit [Finite Λ] [NeZero (ringChar Λ)] in
variable {Λ} in
/-- The integral sequence `0 → L → ℤ_T → i_* ℤ_Z → 0` maps to the underlying abelian sheaves
of the open–closed sequence `0 → j_! j^* Λ_T → Λ_T → i_* i^* Λ_T → 0`; reading the first term
through `ψ : j_! j^* Λ_T ⟶ Λ ⊗ L`, the comparison on the first term is the unit
`L ⟶ Λ ⊗ L`. -/
theorem mk₀_comp_mapExactFunctor_openClosed_extClass {U Z : Scheme.{u}} (j : U ⟶ T)
    (i : Z ⟶ T) [IsOpenImmersion j] [IsClosedImmersion i]
    (hji : Disjoint (Set.range j.base) (Set.range i.base))
    (hS : (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) j i hji
      (ordinaryFiniteConstant Λ T)).ShortExact)
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (t : L ⟶ supportedIntegralConstant T) (htq : t ≫ supportedIntegralUnit i = 0)
    (hT : (ShortComplex.mk t _ htq).ShortExact)
    (ψ : (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) j i hji
      (ordinaryFiniteConstant Λ T)).X₁ ⟶ (extendScalars Λ T).obj L)
    (hψ : ψ ≫ (extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom) =
      (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) j i hji
        (ordinaryFiniteConstant Λ T)).f ≫ (constantSheafIsoExtendScalarsInt Λ T).hom)
    (hmono : Mono ((extendScalars Λ T).map t)) :
    (Abelian.Ext.mk₀ (supportedIntegralGenerator Λ i ≫ (moduleAbelianForget Λ T).map
        ((lowerStar (ModuleCat.{u + 1} Λ) i).map
          ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).inv.app (ModuleCat.of Λ Λ))))).comp
      ((hS.extClass.mapExactFunctor (moduleAbelianForget Λ T)).comp
        (Abelian.Ext.mk₀ ((moduleAbelianForget Λ T).map ψ)) (add_zero 1)) (zero_add 1) =
    hT.extClass.comp (Abelian.Ext.mk₀ ((extendScalarsAdjunction Λ T).unit.app L))
      (add_zero 1) := by
  have hFS := hS.map_of_exact (moduleAbelianForget Λ T)
  have := hFS.mono_f
  have hsq : ordinaryFiniteIntegralGenerator Λ T ≫ (moduleAbelianForget Λ T).map
      ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app
        (ordinaryFiniteConstant Λ T)) =
      supportedIntegralUnit i ≫ supportedIntegralGenerator Λ i ≫ (moduleAbelianForget Λ T).map
        ((lowerStar (ModuleCat.{u + 1} Λ) i).map
          ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).inv.app (ModuleCat.of Λ Λ))) := by
    rw [upperStarLowerStarAdjunction_unit_comp_eq_supportedConstantUnit, Functor.map_comp,
      reassoc_of% (coefficient_unit Λ i)]
  let τ₁ := hFS.exact.lift (t ≫ ordinaryFiniteIntegralGenerator Λ T)
    (by
      rw [Category.assoc]
      erw [hsq]
      rw [reassoc_of% htq, zero_comp])
  have hτ₁ : τ₁ ≫ (moduleAbelianForget Λ T).map
      (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) j i hji
        (ordinaryFiniteConstant Λ T)).f = t ≫ ordinaryFiniteIntegralGenerator Λ T :=
    hFS.exact.lift_f _ _
  have hh := hT.extClass_naturality hFS
    (ShortComplex.homMk τ₁ (ordinaryFiniteIntegralGenerator Λ T) _ hτ₁ hsq)
  have hunit : τ₁ ≫ (moduleAbelianForget Λ T).map ψ =
      (extendScalarsAdjunction Λ T).unit.app L := by
    have : Mono ((extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom)) := by
      rw [Functor.map_comp]
      infer_instance
    rw [← cancel_mono ((moduleAbelianForget Λ T).map
      ((extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom))), Category.assoc,
      ← Functor.map_comp, hψ, Functor.map_comp, reassoc_of% hτ₁,
      ordinaryFiniteIntegralGenerator_comp_constantSheafIsoExtendScalarsInt_hom,
      unitIntToExtendScalars, (extendScalarsAdjunction Λ T).unit_naturality, Category.assoc]
    rfl
  rw [Abelian.Ext.mapExactFunctor_extClass, ← Abelian.Ext.comp_assoc _ _ _ (zero_add 1)
    (add_zero 1) (by omega)]
  erw [← hh]
  rw [Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (by omega),
    Abelian.Ext.mk₀_comp_mk₀]
  erw [hunit]

variable (f : Γ(T, ⊤))

theorem principal_extClass_eq
    (hI : (T.zeroLocusSubschemeι {f}).ker.IsInvertible)
    (κ : Abelian.Ext ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).obj
        (ordinaryFiniteConstant Λ (T.zeroLocusSubscheme {f})))
      (Scheme.finiteEtaleTateLine T (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2)
    (hκ : SupportedKummerBoundary Λ (ringChar Λ) ringChar.Nat.cast_ringChar
      (T.zeroLocusSubschemeι {f}) hI (isUnit_ringChar_of_hasInvertibleExponent T) κ)
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (t : L ⟶ supportedIntegralConstant T)
    (htq : t ≫ supportedIntegralUnit (T.zeroLocusSubschemeι {f}) = 0)
    (hT : (ShortComplex.mk t _ htq).ShortExact)
    (η : ∀ A : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1},
      (L ⟶ A) ≃+ A.obj.obj (Opposite.op (Scheme.Etale.mk (T.basicOpen f).ι)))
    (hη : ∀ {A B} (φ : A ⟶ B) (g : L ⟶ A),
      η B (g ≫ φ) = φ.hom.app (Opposite.op (Scheme.Etale.mk (T.basicOpen f).ι)) (η A g))
    (hηt : η (supportedIntegralConstant T) t = (toSheafify T.smallEtaleTopology
      ((Functor.const T.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).app
        (Opposite.op (Scheme.Etale.mk (T.basicOpen f).ι)) ⟨1⟩)
    (ψ : (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
        (T.zeroLocusSubschemeι {f})
        (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
        (ordinaryFiniteConstant Λ T)).X₁ ⟶ (extendScalars Λ T).obj L)
    (hψ : ψ ≫ (extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom) =
        (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f})
          (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
          (ordinaryFiniteConstant Λ T)).f ≫ (constantSheafIsoExtendScalarsInt Λ T).hom)
    (hC : ∀ x : T, Projective ((T.uliftPointSmallEtale x).sheafFiber.obj L)) :
    (Abelian.Ext.mk₀ ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).hom.app
          (ModuleCat.of Λ Λ)))).comp κ (zero_add 2) =
      -((Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f}) (ordinaryFiniteConstant Λ T)
          (range_zeroLocusSubschemeι_singleton f)).extClass.comp
        ((Abelian.Ext.mk₀ ψ).comp ((shortExact_kummerSequence_pullback_map_extendScalars Λ
          ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) hC).extClass.comp
            (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
            (add_zero 1)) (zero_add 1)) (rfl : 1 + 1 = 2)) := by
  have hn : 0 < ringChar Λ := Nat.pos_of_neZero _
  have hΦ := Abelian.Ext.injective_mk₀_comp_mapExactFunctor_of_iso (moduleAbelianForget Λ T)
    (supportedIntegralGenerator Λ (T.zeroLocusSubschemeι {f}))
    ((lowerStar (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).mapIso
      ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) (T.zeroLocusSubschemeι {f})).app
        (ModuleCat.of Λ Λ))) 2
    (CategoryTheory.Abelian.scalar_unit_ext_bijective (moduleAbelianForget Λ T)
      (Q := T.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar)
      (supportedIntegralGenerator Λ (T.zeroLocusSubschemeι {f}))
      (supported_integral_derived_unit T (ringChar Λ) hn Λ ringChar.Nat.cast_ringChar _) 2).1
  have hmono : Mono ((extendScalars Λ T).map t) :=
    (shortExact_map_extendScalars Λ hT
      (fun x ↦ projective_sheafFiber_lowerStar_supportedIntegralConstant _ x)).mono_f
  have hC' := mk₀_comp_mapExactFunctor_openClosed_extClass (T.basicOpen f).ι
    (T.zeroLocusSubschemeι {f}) _ (Etale.shortExact_openClosedShortComplex
      (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
      (ordinaryFiniteConstant Λ T) (range_zeroLocusSubschemeι_singleton f)) t htq hT ψ hψ hmono
  have hK := mk₀_unit_comp_mapExactFunctor_extClass
    ((T.kummerSequence_shortExact (ringChar Λ)
      (isUnit_ringChar_of_hasInvertibleExponent T)).pullback
        ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩))
    (shortExact_kummerSequence_pullback_map_extendScalars Λ
      ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) hC)
  rw [ShortComplex.ShortExact.extClass_pullback (T.kummerSequence_shortExact (ringChar Λ)
    (isUnit_ringChar_of_hasInvertibleExponent T))] at hK
  have hκ' := supportedKummerBoundary_principal Λ (ringChar Λ) ringChar.Nat.cast_ringChar T f hI
    (isUnit_ringChar_of_hasInvertibleExponent T) κ hκ t htq hT η hη hηt
  have hr := unit_comp_extendScalarsRootsOfUnityIsoFiniteEtaleTateLine_hom Λ T
  apply hΦ
  dsimp only
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mk₀_comp_mk₀_assoc]
  simp only [Functor.mapIso_inv, Iso.app_inv, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hκ']
  rw [Abelian.Ext.mapExactFunctor_neg, Abelian.Ext.comp_neg, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc_of_second_deg_zero,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (rfl : 1 + 1 = 2) (rfl : 0 + 1 + 1 = 2), hC',
    Abelian.Ext.comp_assoc_of_second_deg_zero, ← Abelian.Ext.comp_assoc_of_third_deg_zero]
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero]
  erw [hK]
  simp only [Abelian.Ext.mk₀_neg, Abelian.Ext.comp_neg, Abelian.Ext.neg_comp,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
  erw [hr]

end Principal

end AlgebraicGeometry.Etale
