/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionKummerClass
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass
public import WeilConjectures.WeilSheaf.SmoothPuritySingleFlatNaturality

/-!
# The reduction of coefficients carries Kummer classes to Kummer classes

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings of positive characteristics
`n = n' d` and `n'` with principal kernel, and `Ψ = - ⊗ᴸ_Λ Λ'` the derived extension of scalars,
left adjoint to the restriction of scalars `Res`. The Kummer class `κ(v) : Λ_X ⟶ Λ_X(1)[1]` of a
unit `v` (`AlgebraicGeometry.Etale.kummerClassOf`) is the connecting morphism of the Kummer
sequence pulled back along `v`, read through `Λ_X ≅ (Λ ⊗ ℤ)[0]` and `Λ_X(1) ≅ (μₙ ⊗ Λ)[0]`.

Through these identifications, the transposes under `Ψ ⊣ Res` of the changes of coefficients
`Λ ⊗ ℤ ⟶ Λ' ⊗ ℤ` and `μₙ ⊗ Λ ⟶ μ_{n'} ⊗ Λ'` (the `d`-th power map) are morphisms
`Ψ Λ_X ⟶ Λ'_X` (`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexKummerMap`) and
`Ψ Λ_X(1) ⟶ Λ'_X(1)` (`AlgebraicGeometry.Etale.derivedExtendScalarsTateTwistObjectOneKummerMap`),
and `Ψ` carries `κ(v)` over `Λ` to `κ(v)` over `Λ'` through them
(`AlgebraicGeometry.Etale.derivedExtendScalars_map_kummerClassOf`). This is the compatibility
of the reduction of coefficients with the Kummer classes needed for the frame classes.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {ρ : Λ →+* Λ'} {a : Λ}
  (hρ : Function.Surjective ρ) (ha : RingHom.ker ρ = Ideal.span {a}) (X : Scheme.{u})
  [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X] {d : ℕ} (hd : ringChar Λ = ringChar Λ' * d)

/-- The morphism `Ψ Λ_X ⟶ Λ'_X` of the Kummer classes: through `Λ_X ≅ (Λ ⊗ ℤ)[0]`
(`AlgebraicGeometry.Etale.constantComplexIsoSingleFunctorExtendScalarsInt`), the transpose under
`Ψ ⊣ Res` of the change of coefficients `Λ ⊗ ℤ ⟶ Λ' ⊗ ℤ`. -/
noncomputable def derivedExtendScalarsConstantComplexKummerMap :
    (derivedExtendScalars hρ ha X).obj (constantComplex Λ X) ⟶ constantComplex Λ' X :=
  (derivedExtendScalars hρ ha X).map (constantComplexIsoSingleFunctorExtendScalarsInt X Λ).hom ≫
    ShortComplex.ShortExact.singleTranspose (Sheaf.restrictScalars X.smallEtaleTopology ρ)
      (derivedExtendScalarsAdjunction hρ ha X)
      ((extendScalarsToRestrictScalars ρ X).app X.constantSheafInt) ≫
    (constantComplexIsoSingleFunctorExtendScalarsInt X Λ').inv

/-- The morphism `Ψ Λ_X(1) ⟶ Λ'_X(1)` of the Kummer classes: through `Λ_X(1) ≅ (μₙ ⊗ Λ)[0]`
(`AlgebraicGeometry.Etale.tateTwistObjectOneIso`), the transpose under `Ψ ⊣ Res` of the change of
coefficients `μₙ ⊗ Λ ⟶ μ_{n'} ⊗ Λ'` induced by the `d`-th power map `μₙ ⟶ μ_{n'}`. -/
noncomputable def derivedExtendScalarsTateTwistObjectOneKummerMap :
    (derivedExtendScalars hρ ha X).obj (tateTwistObject Λ X 1) ⟶ tateTwistObject Λ' X 1 :=
  (derivedExtendScalars hρ ha X).map (tateTwistObjectOneIso X Λ).hom ≫
    ShortComplex.ShortExact.singleTranspose (Sheaf.restrictScalars X.smallEtaleTopology ρ)
      (derivedExtendScalarsAdjunction hρ ha X)
      ((extendScalars Λ X).map (rootsOfUnityPow _ d _ hd) ≫
        (extendScalarsToRestrictScalars ρ X).app _) ≫
    (tateTwistObjectOneIso X Λ').inv

/-- Pasting three squares in an arbitrary category: if a functor `L` commuting with shifts `T`,
`T'` (through `c`) carries a composite `a ≫ δ ≫ T e⁻¹` to a composite `γ ≫ δ' ≫ T' e'⁻¹`, one square
for each factor, then it carries the composites to each other. -/
private lemma map_comp_comp_shift_map_inv_eq' {D D' : Type*} [Category* D] [Category* D']
    (L : D ⥤ D') (T : D ⥤ D) (T' : D' ⥤ D') (c : T ⋙ L ⟶ L ⋙ T') {P Q R U : D}
    {P' Q' R' U' : D'} {a : P ≅ Q} {δ : Q ⟶ T.obj R} {e : U ≅ R}
    {a' : P' ≅ Q'} {δ' : Q' ⟶ T'.obj R'} {e' : U' ≅ R'} {m₁ : L.obj Q ⟶ Q'} {m₃ : L.obj R ⟶ R'}
    (hδ : L.map δ ≫ c.app R ≫ T'.map m₃ = m₁ ≫ δ') :
    L.map (a.hom ≫ δ ≫ T.map e.inv) ≫ c.app U ≫
        T'.map (L.map e.hom ≫ m₃ ≫ e'.inv) =
      (L.map a.hom ≫ m₁ ≫ a'.inv) ≫ a'.hom ≫ δ' ≫ T'.map e'.inv := by
  have hc := c.naturality e.inv
  simp only [Functor.comp_map] at hc
  simp only [L.map_comp, T'.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hc, ← T'.map_comp_assoc, ← L.map_comp, e.inv_hom_id, L.map_id, T'.map_id,
    Category.id_comp, reassoc_of% hδ]

/-- **The reduction of coefficients carries Kummer classes to Kummer classes.** For a unit `v` of
`X`, the image under `Ψ` of the Kummer class `κ(v) : Λ_X ⟶ Λ_X(1)[1]`, read in `Λ'_X(1)[1]`
through `Ψ(Λ_X(1)[1]) ≅ (Ψ Λ_X(1))[1]` and the transpose of the `d`-th power map
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateTwistObjectOneKummerMap`), is the transpose of
the change of coefficients of `Λ_X`
(`AlgebraicGeometry.Etale.derivedExtendScalarsConstantComplexKummerMap`) followed by the Kummer
class `κ(v)` over `Λ'`. -/
theorem derivedExtendScalars_map_kummerClassOf (v : Γ(X, ⊤)ˣ) :
    letI := derivedExtendScalarsCommShift hρ ha X
    (derivedExtendScalars hρ ha X).map (kummerClassOf X Λ v) ≫
        ((derivedExtendScalars hρ ha X).commShiftIso (1 : ℤ)).hom.app _ ≫
        (derivedExtendScalarsTateTwistObjectOneKummerMap hρ ha X hd)⟦(1 : ℤ)⟧' =
      derivedExtendScalarsConstantComplexKummerMap hρ ha X ≫ kummerClassOf X Λ' v := by
  let := derivedExtendScalarsCommShift hρ ha X
  have h := derivedExtendScalars_map_kummerδ (unitToGmSheaf v) hd hρ ha
    (fun x ↦ projective_sheafFiber_constantSheafInt (X.uliftPointSmallEtale x))
  simp only [kummerSequenceReductionMap, ShortComplex.comp_τ₁, ShortComplex.comp_τ₃,
    Functor.mapShortComplex_map_τ₁, Functor.mapShortComplex_map_τ₃,
    ShortComplex.pullbackMapOfHom_τ₁, ShortComplex.pullbackMapOfHom_τ₃,
    ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃, kummerSequencePowMap_τ₁] at h
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [kummerClassOf_def, kummerClassOf_def, derivedExtendScalarsTateTwistObjectOneKummerMap,
    derivedExtendScalarsConstantComplexKummerMap]
  exact map_comp_comp_shift_map_inv_eq' _ _ _ _ h


omit [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X] in
/-- The characteristic of `Λ'` divides that of `Λ`, for a ring morphism `Λ →+* Λ'`. -/
lemma ringChar_eq_mul_div_of_ringHom (ρ : Λ →+* Λ') :
    ringChar Λ = ringChar Λ' * (ringChar Λ / ringChar Λ') :=
  (Nat.mul_div_cancel' ((ringChar.spec Λ' (ringChar Λ)).1
    (by rw [← map_natCast ρ, ringChar.Nat.cast_ringChar, map_zero]))).symm

section TateTwistOne

omit [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X] in
/-- The power map `μ_c ⟶ μ_a`, `u ↦ u^b`, does not depend on the presentation `c = a b`. -/
lemma eqToHom_comp_rootsOfUnityPow {a b b' c c' : ℕ} (ha : a ≠ 0) (h : c = a * b)
    (h' : c' = a * b') (hc : c = c') :
    eqToHom (congrArg X.rootsOfUnitySheaf hc) ≫ rootsOfUnityPow (X := X) a b' c' h' =
      rootsOfUnityPow a b c h := by
  subst hc
  obtain rfl : b = b' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) (h.symm.trans h')
  simp


/-- **At `m = 1`, the extension of scalars of the Tate twist is induced by the power map**:
`Λ' ⊗_Λ Λ_X(1) ≅ Λ'_X(1)` (`AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso`) is,
through `Λ_X(1) ≅ μₙ ⊗ Λ` and `Λ'_X(1) ≅ μ_{n'} ⊗ Λ'`
(`AlgebraicGeometry.Etale.tateTwistSheafOneIso`), the transitivity
`Λ' ⊗_Λ (μₙ ⊗ Λ) ≅ μₙ ⊗ Λ'` followed by the `d`-th power map `μₙ ⟶ μ_{n'}`. -/
lemma sheafExtendScalarsTateTwistSheafIso_one_hom :
    (sheafExtendScalarsTateTwistSheafIso ρ X 1).hom =
      (Sheaf.extendScalars X.smallEtaleTopology ρ).map (tateTwistSheafOneIso X Λ).hom ≫
        (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app _ ≫
          (extendScalars Λ' X).map (rootsOfUnityPow _ d _ hd) ≫
            (tateTwistSheafOneIso X Λ').inv := by
  have hc : ringChar Λ = ringChar Λ' * (ringChar Λ / ringChar Λ') :=
    (Nat.mul_div_cancel' ((ringChar.spec Λ' (ringChar Λ)).1
      (by rw [← map_natCast ρ, ringChar.Nat.cast_ringChar, map_zero]))).symm
  have hpow := eqToHom_comp_rootsOfUnityPow X (NeZero.ne (ringChar Λ')) hd rfl hc
  have hs (Γ : Type (u + 1)) [CommRing Γ] [NeZero (ringChar Γ)] [HasInvertibleExponent Γ X] :
      tateTwistSheafOneIso X Γ =
        (toInvertibleExponentBase (Λ := Γ) X)^*[ModuleCat.{u + 1} Γ].mapIso (ρ_ _) ≪≫
          upperStarTateSheafIso Γ X :=
    Iso.ext rfl
  rw [sheafExtendScalarsTateTwistSheafIso]
  dsimp only
  rw [TensorInverse.zpowMapIso_one, TensorInverse.zpowMapIso_one]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [sheafExtendScalarsUpperStarTateSheafIso, sheafExtendScalarsTateSheafIso,
    extendScalarsRootsOfUnityIsoTateTwistSheaf]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, asIso_hom,
    eqToIso.hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [hs Λ, hs Λ']
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.map_comp, Category.assoc, Iso.symm_inv, Iso.refl_inv, Category.id_comp,
    Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc (extendScalars Λ' X), hpow]
  rfl

omit [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X] in
/-- The transpose under `Λ' ⊗_Λ - ⊣ Res` of the change of coefficients `Λ ⊗ F ⟶ Λ' ⊗ F` is the
transitivity `Λ' ⊗_Λ (Λ ⊗ F) ≅ Λ' ⊗ F`. -/
lemma extendScalarsAdjunction_homEquiv_symm_extendScalarsToRestrictScalars_app
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (g : F₁ ⟶ F₂) :
    ((Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).homEquiv _ _).symm
        ((extendScalars Λ X).map g ≫ (extendScalarsToRestrictScalars ρ X).app F₂) =
      (Sheaf.extendScalars X.smallEtaleTopology ρ).map ((extendScalars Λ X).map g) ≫
        (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app F₂ := by
  rw [Adjunction.homEquiv_naturality_left_symm]
  congr 1
  simp only [extendScalarsToRestrictScalars, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.rightUnitor_inv_app, Functor.associator_inv_app,
    Category.id_comp]
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv_unit]

/-- A diagram chase in arbitrary categories: if `Ψ b ≫ i_P = i_Q ≫ S g` and `g ≫ c ≫ d = k`, then
`Ψ(t ≫ b) ≫ (i_P ≫ S c) ≫ (S d ≫ t') = Ψ t ≫ i_Q ≫ S k ≫ t'`. -/
private lemma map_comp_comp_comp_eq_of_naturality {𝒟 𝒟' 𝒮 : Type*} [Category* 𝒟]
    [Category* 𝒟'] [Category* 𝒮] (Ψ : 𝒟 ⥤ 𝒟') (S : 𝒮 ⥤ 𝒟')
    {A B C : 𝒟} {P Q R U : 𝒮} {V : 𝒟'} {t : A ⟶ B} {b : B ⟶ C}
    {iP : Ψ.obj C ⟶ S.obj P} {iQ : Ψ.obj B ⟶ S.obj Q} {g : Q ⟶ P} {c : P ⟶ R} {d : R ⟶ U}
    {k : Q ⟶ U} {t' : S.obj U ⟶ V} (hn : Ψ.map b ≫ iP = iQ ≫ S.map g)
    (key : g ≫ c ≫ d = k) :
    Ψ.map (t ≫ b) ≫ (iP ≫ S.map c) ≫ (S.map d ≫ t') = Ψ.map t ≫ iQ ≫ S.map k ≫ t' := by
  subst key
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hn]

-- The unfolding lemmas below are stated, not obtained by unfolding, so that their terms carry the
-- same proofs as the other statements: this keeps the kernel from unfolding the single functor.
omit [NeZero (ringChar Λ)] [HasInvertibleExponent Λ X] in
private lemma tateTwistObjectOneIso_eq_trans (Γ : Type (u + 1)) [CommRing Γ]
    [NeZero (ringChar Γ)] [HasInvertibleExponent Γ X] :
    tateTwistObjectOneIso X Γ = tateTwistObjectIsoSingleFunctor Γ X 1 ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (tateTwistSheafOneIso X Γ) :=
  rfl

private lemma derivedExtendScalarsTateTwistObjectOneKummerMap_eq_comp :
    derivedExtendScalarsTateTwistObjectOneKummerMap hρ ha X hd =
      (derivedExtendScalars hρ ha X).map (tateTwistObjectOneIso X Λ).hom ≫
        ShortComplex.ShortExact.singleTranspose (Sheaf.restrictScalars X.smallEtaleTopology ρ)
          (derivedExtendScalarsAdjunction hρ ha X)
          ((extendScalars Λ X).map (rootsOfUnityPow _ d _ hd) ≫
            (extendScalarsToRestrictScalars ρ X).app _) ≫
        (tateTwistObjectOneIso X Λ').inv :=
  rfl

private lemma derivedExtendScalarsTateObjectIso_eq_trans (m : ℤ) :
    derivedExtendScalarsTateObjectIso hρ ha X m =
      haveI := preservesKFlatQuasiIso_extendScalars hρ ha X
      (derivedExtendScalars hρ ha X).mapIso (tateTwistObjectIsoSingleFunctor Λ X m) ≪≫
        Functor.leftDerivedFunctorSingleFunctorIsoOfFlat _ (flat_tateTwistSheaf Λ X m) ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso (sheafExtendScalarsTateTwistSheafIso ρ X m) ≪≫
        (tateTwistObjectIsoSingleFunctor Λ' X m).symm :=
  rfl

/-- **The transpose of the power map is the derived extension of scalars of the Tate twist**:
the morphism `Ψ Λ_X(1) ⟶ Λ'_X(1)` of the Kummer classes
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateTwistObjectOneKummerMap`) is the identification
`Ψ Λ_X(1) ≅ Λ'_X(1)` of the Tate twists
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`). -/
theorem derivedExtendScalarsTateTwistObjectOneKummerMap_eq :
    derivedExtendScalarsTateTwistObjectOneKummerMap hρ ha X hd =
      (derivedExtendScalarsTateObjectIso hρ ha X 1).hom := by
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  have hn : (derivedExtendScalars hρ ha X).map ((DerivedCategory.singleFunctor _ 0).map
        (tateTwistSheafOneIso X Λ).hom) ≫
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
        (ObjectProperty.prop_of_iso _ (tateTwistSheafOneIso X Λ) (flat_tateTwistSheaf Λ X 1))).hom =
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).leftDerivedFunctorSingleFunctorIsoOfFlat
        (flat_tateTwistSheaf Λ X 1)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((Sheaf.extendScalars X.smallEtaleTopology ρ).map (tateTwistSheafOneIso X Λ).hom) :=
    Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_naturality
      (Sheaf.extendScalars X.smallEtaleTopology ρ) (flat_tateTwistSheaf Λ X 1)
      (ObjectProperty.prop_of_iso _ (tateTwistSheafOneIso X Λ) (flat_tateTwistSheaf Λ X 1))
      (tateTwistSheafOneIso X Λ).hom
  have hν := (extendScalarsCompSheafExtendScalarsIso ρ X).hom.naturality
    (rootsOfUnityPow (X := X) _ d _ hd)
  have key : (Sheaf.extendScalars X.smallEtaleTopology ρ).map (tateTwistSheafOneIso X Λ).hom ≫
      ((Sheaf.extendScalars X.smallEtaleTopology ρ).map
        ((extendScalars Λ X).map (rootsOfUnityPow _ d _ hd)) ≫
        (extendScalarsCompSheafExtendScalarsIso ρ X).hom.app _) ≫
        (tateTwistSheafOneIso X Λ').inv = (sheafExtendScalarsTateTwistSheafIso ρ X 1).hom := by
    rw [sheafExtendScalarsTateTwistSheafIso_one_hom X hd]
    erw [hν]
    simp only [Category.assoc]
  rw [derivedExtendScalarsTateTwistObjectOneKummerMap_eq_comp, derivedExtendScalarsAdjunction_eq,
    Adjunction.singleTranspose_derivedAdjunctionMapDerivedCategory _
      (ObjectProperty.prop_of_iso _ (tateTwistSheafOneIso X Λ) (flat_tateTwistSheaf Λ X 1)),
    extendScalarsAdjunction_homEquiv_symm_extendScalarsToRestrictScalars_app,
    derivedExtendScalarsTateObjectIso_eq_trans, tateTwistObjectOneIso_eq_trans,
    tateTwistObjectOneIso_eq_trans]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv]
  exact map_comp_comp_comp_eq_of_naturality _ _ hn key

end TateTwistOne

end AlgebraicGeometry.Etale
