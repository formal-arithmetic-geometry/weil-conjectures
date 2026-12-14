/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassPrincipal
public import WeilConjectures.AlgebraicGeometry.CartierPoleBoundaryPrincipal
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.ConstantSheafExtendScalarsInt
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.KummerDeltaPullback
public import WeilConjectures.SixFunctors.Etale.Derived.OpenClosedSingleTriangle
public import WeilConjectures.EtaleCohomology.Purity.Smooth.PrincipalOpenClosedIntegral

/-!
# The Kummer class of a principal divisor on the open–closed triangle

Let `i : V(f) ⟶ T` be cut out by a global function `f`, with complement `j : T_f ⟶ T`, and let
`0 → L → ℤ → i_* ℤ → 0` be a short exact sequence in which `L` corepresents the sections over
`T_f`, with `L ⟶ ℤ` corresponding to `1`. The function `f`, a unit on `T_f`, is a morphism
`φ : L ⟶ 𝔾ₘ`, and the Kummer sequence pulled back along `φ`, with coefficients extended to `Λ`,
gives a morphism `j_! j^* Λ_T ⟶ Λ_T(1)[1]`. It is compatible with the adjoint of the Kummer class
of `f|_{T_f}` (`AlgebraicGeometry.Etale.principalKummerMap_spec`).

## Implementation notes

The morphism `j_! j^* Λ_T ⟶ Λ_T(1)[1]` is written out as a composite rather than introduced as a
definition, and the identifications it is built from are restated with the objects they are
composed along (`AlgebraicGeometry.Etale.singleFunctorObjOrdinaryFiniteConstantIso`,
`AlgebraicGeometry.Etale.openClosedSingleIsoX₁`). This keeps the objects of consecutive factors
syntactically equal, so that the kernel does not have to unfold derived functors to identify them.
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

section UnitIso

variable (Λ : Type (u + 1)) [CommRing Λ] (T : Scheme.{u})

/-- The constant sheaf `Λ` placed in degree zero is the constant complex `Λ_T`: this is
`singleFunctorObjUnitIso`, stated with the constant sheaf `ordinaryFiniteConstant Λ T` so that it
composes with morphisms out of `Λ[0]` without unfolding the unit. -/
noncomputable def singleFunctorObjOrdinaryFiniteConstantIso :
    (DerivedCategory.singleFunctor _ 0).obj (ordinaryFiniteConstant Λ T) ≅ constantComplex Λ T :=
  singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T

/-- `singleFunctorObjOrdinaryFiniteConstantIso` is `singleFunctorObjUnitIso`. -/
theorem singleFunctorObjOrdinaryFiniteConstantIso_inv :
    (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv =
      (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).inv :=
  rfl

/-- The identification `Λ_T ≅ Λ ⊗ ℤ_T`, read from the constant sheaf in degree zero, is
`constantSheafIsoExtendScalarsInt` in degree zero. -/
theorem singleFunctorObjOrdinaryFiniteConstantIso_hom_comp_constantComplexIso_hom
    [HasInvertibleExponent Λ T] :
    (singleFunctorObjOrdinaryFiniteConstantIso Λ T).hom ≫
        (constantComplexIsoSingleFunctorExtendScalarsInt T Λ).hom =
      (DerivedCategory.singleFunctor _ 0).map (constantSheafIsoExtendScalarsInt Λ T).hom :=
  singleFunctorObjUnitIso_hom_comp_constantComplexIsoSingleFunctorExtendScalarsInt_hom Λ T

end UnitIso

section OpenClosed

variable (Λ : Type (u + 1)) [CommRing Λ] {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
  [IsOpenImmersion j] [IsClosedImmersion i] (hij : Set.range i.base = (Set.range j.base)ᶜ)
  (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))

/-- `openClosedSingleIso₁`, with target the first object of the open–closed short complex
placed in degree zero. -/
noncomputable def openClosedSingleIsoX₁ :
    (D((j)_!open[ModuleCat.{u + 1} Λ])).obj ((D((j)^*[ModuleCat.{u + 1} Λ])).obj
      ((DerivedCategory.singleFunctor _ 0).obj P)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ)
        j i (disjoint_range_of_range_eq_compl _ _ hij) P).X₁ :=
  openClosedSingleIso₁ Λ j P

/-- `openClosedSingleIso₃`, with target the third object of the open–closed short complex
placed in degree zero. -/
noncomputable def openClosedSingleIsoX₃ :
    (R((i)_*[ModuleCat.{u + 1} Λ])).obj ((D((i)^*[ModuleCat.{u + 1} Λ])).obj
      ((DerivedCategory.singleFunctor _ 0).obj P)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ)
        j i (disjoint_range_of_range_eq_compl _ _ hij) P).X₃ :=
  openClosedSingleIso₃ Λ i P

omit [IsClosedImmersion i] in
/-- The first morphism of the open–closed short complex placed in degree zero, read through
`openClosedSingleIsoX₁`, is the counit of `j_! ⊣ j^*`. -/
theorem openClosedSingleIsoX₁_hom_comp_singleFunctor_map_f :
    (openClosedSingleIsoX₁ Λ j i hij P).hom ≫ (DerivedCategory.singleFunctor _ 0).map
        (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) j i
          (disjoint_range_of_range_eq_compl _ _ hij) P).f =
      (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        ((DerivedCategory.singleFunctor _ 0).obj P) :=
  openClosedSingleIso₁_hom_comp_singleFunctor_map_counit Λ j P

end OpenClosed

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [NeZero (ringChar Λ)]

section Principal

variable {T : Scheme.{u}} [HasInvertibleExponent Λ T] (f : Γ(T, ⊤))

attribute [local instance] HasInvertibleExponent.opens

/-- Pasting three squares under a functor `L` commuting with shifts `T`, `T'` (through `c`): if
`L` maps the three factors `a`, `δ`, `e⁻¹⟦1⟧` of a composite compatibly with the factors `a'`,
`δ'`, `e'⁻¹⟦1⟧` of another one, then it maps the composites compatibly. -/
lemma _root_.CategoryTheory.Functor.map_comp_comp_map_inv_eq_of_squares {D D' : Type*}
    [Category D] [Category D'] (L : D ⥤ D') (T : D ⥤ D) (T' : D' ⥤ D') (c : T ⋙ L ⟶ L ⋙ T')
    {P Q R U : D} {P' Q' R' U' M N : D'} {a : P ⟶ Q} {δ : Q ⟶ T.obj R} {e : U ≅ R}
    {θ : L.obj U ⟶ U'} {γ : L.obj P ⟶ P'} {a' : P' ⟶ Q'} {δ' : Q' ⟶ T'.obj R'} {e' : U' ≅ R'}
    {m₁ : L.obj Q ⟶ M} {n₁ : M ⟶ Q'} {m₃ : L.obj R ⟶ N} {n₃ : N ⟶ R'}
    (hA : L.map a ≫ m₁ ≫ n₁ = γ ≫ a') (hB : L.map e.hom ≫ m₃ ≫ n₃ = θ ≫ e'.hom)
    (hδ : L.map δ ≫ c.app R ≫ T'.map (m₃ ≫ n₃) = m₁ ≫ n₁ ≫ δ') :
    L.map (a ≫ δ ≫ T.map e.inv) ≫ c.app U ≫ T'.map θ = γ ≫ a' ≫ δ' ≫ T'.map e'.inv := by
  have hB' : L.map e.inv ≫ θ = (m₃ ≫ n₃) ≫ e'.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← hB, ← L.map_comp_assoc, e.inv_hom_id, L.map_id,
      Category.id_comp]
  have hc := c.naturality e.inv
  simp only [Functor.comp_map] at hc
  simp only [L.map_comp, Category.assoc]
  rw [reassoc_of% hc, ← T'.map_comp, hB', T'.map_comp, reassoc_of% hδ, reassoc_of% hA]

/-- For `L ⟶ ℤ ⟶ i_* ℤ` short exact, the restriction `j^* L ⟶ j^* ℤ ≅ ℤ` to the complement `T_f`
is an isomorphism. -/
lemma isIso_upperStar_map_comp_upperStarConstantSheafIso
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant T)
    (htq : t ≫ supportedIntegralUnit (T.zeroLocusSubschemeι {f}) = 0)
    (hT : (ShortComplex.mk t _ htq).ShortExact) :
    IsIso (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
        (t ≫ T.constantSheafULiftIntIso.hom) ≫
      (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).hom.app _) := by
  have := isIso_upperStar_map_of_shortExact f t htq hT
  rw [Functor.map_comp]
  infer_instance

omit [Finite Λ] [NeZero (ringChar Λ)] in
/-- The connecting morphism of the Kummer sequence pulled back along `j^* L ⟶ j^* 𝔾ₘ ⟶ 𝔾ₘ` is the
connecting morphism of the Kummer sequence pulled back along `f|_{T_f} : ℤ ⟶ 𝔾ₘ`, read through
`j^* L ≅ ℤ`. -/
lemma singleFunctor_map_comp_kummerδ_principal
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
    (hC' : ∀ x : T.basicOpen f, Projective (((T.basicOpen f).toScheme.uliftPointSmallEtale
      x).sheafFiber.obj ((Etale.upperStar AddCommGrpCat.{u + 1} (T.basicOpen f).ι).obj L))) :
    (DerivedCategory.singleFunctor _ 0).map
        ((upperStarExtendScalarsIso Λ (T.basicOpen f).ι).hom.app L) ≫
      kummerδ Λ ((Etale.upperStar AddCommGrpCat.{u + 1} (T.basicOpen f).ι).map
        ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) ≫
          upperStarGmSheafToGmSheaf (T.basicOpen f).ι) hC' =
      (DerivedCategory.singleFunctor _ 0).map
          ((upperStarExtendScalarsIso Λ (T.basicOpen f).ι).hom.app L ≫
            (extendScalars Λ (T.basicOpen f)).map
              (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
                  (t ≫ T.constantSheafULiftIntIso.hom) ≫
                (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).hom.app _)) ≫
        kummerδ Λ (unitToGmSheaf (T.basicOpenUnit f))
          (fun x ↦ projective_sheafFiber_constantSheafInt
            ((T.basicOpen f).toScheme.uliftPointSmallEtale x)) := by
  have hiso := isIso_upperStar_map_comp_upperStarConstantSheafIso f t htq hT
  have hkey := upperStar_map_symm_comp_upperStarGmSheafToGmSheaf f t htq hT η hη hηt
    (inv (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
        (t ≫ T.constantSheafULiftIntIso.hom) ≫
      (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).hom.app _))
    (by simp)
  rw [IsIso.inv_comp_eq] at hkey
  rw [hkey, kummerδ_comp Λ (hC := fun x ↦ projective_sheafFiber_constantSheafInt
      ((T.basicOpen f).toScheme.uliftPointSmallEtale x)), ← Functor.map_comp_assoc]

omit [Finite Λ] [NeZero (ringChar Λ)] in
/-- The connecting morphism of the Kummer sequence pulled back along `φ : L ⟶ 𝔾ₘ`, pulled back to
`T_f`, is the connecting morphism of the Kummer sequence pulled back along `f|_{T_f} : ℤ ⟶ 𝔾ₘ`,
read through `j^* L ≅ ℤ`. -/
lemma leftDerivedUpperStar_map_kummerδ_principal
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
    (hC : ∀ x : T, Projective ((T.uliftPointSmallEtale x).sheafFiber.obj L)) :
    (L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
        (kummerδ Λ ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) hC) ≫
      ((L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).hom.app _ ≫
        ((singleFunctorCompLeftDerivedUpperStarIso _ (T.basicOpen f).ι).hom.app _ ≫
          (DerivedCategory.singleFunctor _ 0).map
            ((upperStarExtendScalarsIso Λ (T.basicOpen f).ι).hom.app
                (T.rootsOfUnitySheaf (ringChar Λ)) ≫
              (extendScalars Λ (T.basicOpen f)).map
                (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (ringChar Λ)
                  (T.basicOpen f).ι)))⟦(1 : ℤ)⟧' =
      (singleFunctorCompLeftDerivedUpperStarIso _ (T.basicOpen f).ι).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((upperStarExtendScalarsIso Λ (T.basicOpen f).ι).hom.app L ≫
            (extendScalars Λ (T.basicOpen f)).map
              (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
                  (t ≫ T.constantSheafULiftIntIso.hom) ≫
                (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).hom.app _)) ≫
        kummerδ Λ (unitToGmSheaf (T.basicOpenUnit f))
          (fun x ↦ projective_sheafFiber_constantSheafInt
            ((T.basicOpen f).toScheme.uliftPointSmallEtale x)) := by
  have hiso := isIso_upperStar_map_comp_upperStarConstantSheafIso f t htq hT
  have hC' (x : T.basicOpen f) : Projective (((T.basicOpen f).toScheme.uliftPointSmallEtale
      x).sheafFiber.obj (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].obj L)) :=
    Projective.of_iso (((T.basicOpen f).toScheme.uliftPointSmallEtale x).sheafFiber.mapIso
      (asIso (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
        (t ≫ T.constantSheafULiftIntIso.hom) ≫
      (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).hom.app _))).symm
      (projective_sheafFiber_constantSheafInt _)
  exact (leftDerivedUpperStar_map_kummerδ_of_hom Λ (T.basicOpen f).ι _ hC hC').trans
    (congrArg (fun x ↦ (singleFunctorCompLeftDerivedUpperStarIso _ (T.basicOpen f).ι).hom.app _ ≫ x)
      (singleFunctor_map_comp_kummerδ_principal Λ f t htq hT η hη hηt hC'))

omit [Finite Λ] [NeZero (ringChar Λ)] in
/-- The morphism `j_! j^* Λ ⟶ Λ ⊗ L` of `ψ`, followed by `Λ ⊗ L ⟶ Λ ⊗ ℤ`, is the counit of
`j_! ⊣ j^*` on the constant complex, read through `Λ ≅ Λ ⊗ ℤ`. -/
lemma map_comp_openClosedSingleIso₁_hom_comp_singleFunctor_map_eq
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant T)
    (ψ : (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
        (T.zeroLocusSubschemeι {f})
        (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
        (ordinaryFiniteConstant Λ T)).X₁ ⟶ (extendScalars Λ T).obj L)
    (hψ : ψ ≫ (extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom) =
        (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f})
          (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
          (ordinaryFiniteConstant Λ T)).f ≫ (constantSheafIsoExtendScalarsInt Λ T).hom) :
    (D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
        ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
          (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv) ≫
      (openClosedSingleIsoX₁ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map ψ ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom)) =
    (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.basicOpen f).ι).counit.app (constantComplex Λ T) ≫
      (constantComplexIsoSingleFunctorExtendScalarsInt T Λ).hom := by
  have hn := (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
    (T.basicOpen f).ι).counit_naturality (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv
  have hc := openClosedSingleIsoX₁_hom_comp_singleFunctor_map_f Λ (T.basicOpen f).ι
    (T.zeroLocusSubschemeι {f}) (range_zeroLocusSubschemeι_singleton f)
    (ordinaryFiniteConstant Λ T)
  rw [← Functor.map_comp, hψ, Functor.map_comp, reassoc_of% hc, reassoc_of% hn,
    ← singleFunctorObjOrdinaryFiniteConstantIso_hom_comp_constantComplexIso_hom,
    Iso.inv_hom_id_assoc]

omit [Finite Λ] [NeZero (ringChar Λ)] in
/-- The square `(hA)` of `leftDerivedUpperStar_map_principalKummerMap`: the derived pullback to
`T_f` of `j_! j^* Λ ⟶ Λ ⊗ L`, read through `j^* L ≅ ℤ`, is the pullback of the counit of
`j_! ⊣ j^*`, read through `Λ ≅ Λ ⊗ ℤ`. -/
lemma leftDerivedUpperStar_map_openClosedSingleIso₁_comp_singleFunctor_map
    {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : L ⟶ supportedIntegralConstant T)
    (ψ : (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
        (T.zeroLocusSubschemeι {f})
        (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
        (ordinaryFiniteConstant Λ T)).X₁ ⟶ (extendScalars Λ T).obj L)
    (hψ : ψ ≫ (extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom) =
        (Etale.openClosedShortComplex (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι
          (T.zeroLocusSubschemeι {f})
          (disjoint_range_of_range_eq_compl _ _ (range_zeroLocusSubschemeι_singleton f))
          (ordinaryFiniteConstant Λ T)).f ≫ (constantSheafIsoExtendScalarsInt Λ T).hom) :
    (L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
        ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
          ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv) ≫
        (openClosedSingleIsoX₁ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ψ) ≫
      (singleFunctorCompLeftDerivedUpperStarIso _ (T.basicOpen f).ι).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((upperStarExtendScalarsIso Λ (T.basicOpen f).ι).hom.app L ≫
            (extendScalars Λ (T.basicOpen f)).map
              (((T.basicOpen f).ι)^*[AddCommGrpCat.{u + 1}].map
                  (t ≫ T.constantSheafULiftIntIso.hom) ≫
                (upperStarConstantSheafIso AddCommGrpCat.{u + 1} (T.basicOpen f).ι).hom.app _)) =
    ((L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
          (T.basicOpen f).ι).counit.app (constantComplex Λ T)) ≫
      (leftDerivedUpperStarConstantComplexIso Λ (T.basicOpen f).ι).hom) ≫
        (constantComplexIsoSingleFunctorExtendScalarsInt (T.basicOpen f) Λ).hom := by
  have h₁ := (upperStarExtendScalarsIso Λ (T.basicOpen f).ι).hom.naturality
    (t ≫ T.constantSheafULiftIntIso.hom)
  have h₂ := (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ)
    (T.basicOpen f).ι).hom.naturality
      ((extendScalars Λ T).map (t ≫ T.constantSheafULiftIntIso.hom))
  simp only [Functor.comp_map] at h₁ h₂
  rw [(extendScalars Λ (T.basicOpen f)).map_comp,
    ← Category.assoc ((upperStarExtendScalarsIso Λ (T.basicOpen f).ι).hom.app L), ← h₁,
    (DerivedCategory.singleFunctor _ 0).map_comp, (DerivedCategory.singleFunctor _ 0).map_comp,
    Category.assoc, ← reassoc_of% h₂, ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  rw [map_comp_openClosedSingleIso₁_hom_comp_singleFunctor_map_eq Λ f t ψ hψ, Functor.map_comp,
    Category.assoc, ← (DerivedCategory.singleFunctor _ 0).map_comp,
    leftDerivedUpperStar_map_constantComplexIsoSingleFunctorExtendScalarsInt]

omit [Finite Λ] in
/-- The derived pullback of the morphism `j_! j^* Λ_T ⟶ Λ_T(1)[1]` of `f` to `T_f` is the
Kummer class of `f|_{T_f}`, precomposed with the pullback of the counit of `j_! ⊣ j^*`. -/
lemma leftDerivedUpperStar_map_principalKummerMap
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
    (L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
        ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
          ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv) ≫
        (openClosedSingleIsoX₁ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ψ ≫
        kummerδ Λ ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) hC ≫
        (tateTwistObjectOneIso T Λ).inv⟦(1 : ℤ)⟧')
 ≫
      ((L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).hom.app
        (tateObject Λ T 1) ≫
      (leftDerivedUpperStarTateObjectIso (T.basicOpen f).ι 1).hom⟦(1 : ℤ)⟧' =
    (L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
        ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
          (T.basicOpen f).ι).counit.app (constantComplex Λ T)) ≫
      (leftDerivedUpperStarConstantComplexIso Λ (T.basicOpen f).ι).hom ≫
        kummerClass Λ (T.basicOpenUnit f) := by
  have h := Functor.map_comp_comp_map_inv_eq_of_squares _ _ _
    ((L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).hom
    (leftDerivedUpperStar_map_openClosedSingleIso₁_comp_singleFunctor_map Λ f t ψ hψ)
    (leftDerivedUpperStar_map_tateTwistObjectOneIso Λ (T.basicOpen f).ι)
    (leftDerivedUpperStar_map_kummerδ_principal Λ f t htq hT η hη hηt hC)
  simp only [Category.assoc] at h
  exact h

omit [Finite Λ] in
/-- `kummerClassAdjoint` with the unit of `Lj^* ⊣ Rj_*` taken at the constant complex. -/
lemma kummerClassAdjoint_eq :
    kummerClassAdjoint Λ f =
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (T.basicOpen f).ι).unit.app
          (constantComplex Λ T) ≫
        (R(((T.basicOpen f).ι)_*[ModuleCat.{u + 1} Λ])).map
          ((leftDerivedUpperStarConstantComplexIso Λ (T.basicOpen f).ι).hom ≫
            kummerClass Λ (T.basicOpenUnit f) ≫
              (leftDerivedUpperStarTateObjectIso (T.basicOpen f).ι 1).inv⟦(1 : ℤ)⟧') ≫
        ((R(((T.basicOpen f).ι)_*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).hom.app _ :=
  rfl

omit [Finite Λ] in
theorem principalKummerMap_spec {L : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}}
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
    (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.basicOpen f).ι).counit.app (constantComplex Λ T) ≫ kummerClassAdjoint Λ f ≫
          (((L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])) ⋙
            R(((T.basicOpen f).ι)_*[ModuleCat.{u + 1} Λ])).commShiftIso (1 : ℤ)).inv.app
              (tateObject Λ T 1) =
      ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
          ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv) ≫
        (openClosedSingleIsoX₁ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ψ ≫
        kummerδ Λ ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) hC ≫
        (tateTwistObjectOneIso T Λ).inv⟦(1 : ℤ)⟧')
 ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
          (T.basicOpen f).ι).unit.app ((tateObject Λ T 1)⟦(1 : ℤ)⟧) := by
  have h := leftDerivedUpperStar_map_principalKummerMap Λ f t htq hT η hη hηt ψ hψ hC
  have hn₁ := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (T.basicOpen f).ι).unit.naturality
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ)
        (T.basicOpen f).ι).counit.app (constantComplex Λ T))
  have hn₂ := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
    (T.basicOpen f).ι).unit.naturality
      ((D(((T.basicOpen f).ι)_!open[ModuleCat.{u + 1} Λ])).map
          ((D(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).map
            (singleFunctorObjOrdinaryFiniteConstantIso Λ T).inv) ≫
        (openClosedSingleIsoX₁ Λ (T.basicOpen f).ι (T.zeroLocusSubschemeι {f})
          (range_zeroLocusSubschemeι_singleton f) (ordinaryFiniteConstant Λ T)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ψ ≫
        kummerδ Λ ((η T.gmSheaf).symm ⟨Additive.ofMul (T.basicOpenUnit f)⟩) hC ≫
        (tateTwistObjectOneIso T Λ).inv⟦(1 : ℤ)⟧')
  simp only [Functor.id_map, Functor.comp_map, Category.assoc] at hn₁ hn₂
  rw [kummerClassAdjoint_eq, Functor.commShiftIso_comp_inv_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  refine ((reassoc_of% hn₁) _).trans (Eq.trans ?_ hn₂.symm)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 2
  rw [← cancel_mono (((L(((T.basicOpen f).ι)^*[ModuleCat.{u + 1} Λ])).commShiftIso
    (1 : ℤ)).hom.app (tateObject Λ T 1) ≫
      (leftDerivedUpperStarTateObjectIso (T.basicOpen f).ι 1).hom⟦(1 : ℤ)⟧'), h]
  simp

end Principal

end AlgebraicGeometry.Etale
