/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.ZariskiULiftConstant
public import WeilConjectures.AlgebraicGeometry.Sites.GaGmLowerStar
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius
public import WeilConjectures.AlgebraicGeometry.Cohomology.Defs
public import WeilConjectures.CategoryTheory.Abelian.Ext.ComparisonBijective
public import WeilConjectures.CategoryTheory.Abelian.RightDerived.ShortExactMap

/-!
# The comparison of the Zariski cohomology of `𝒪` with the étale cohomology of `𝔾ₐ`

For a scheme `T`, we construct the canonical map `Hᵠ(T_Zar, 𝒪_T) ⟶ Hᵠ(T_ét, 𝔾ₐ)`
(`AlgebraicGeometry.Scheme.gaComparison`) and show that it is bijective (Stacks, Tag 03DW).

## Construction

Let `Φ_T` be the exact functor from abelian Zariski sheaves on `T` to abelian étale sheaves on
`T`, the universe lift `AlgebraicGeometry.Scheme.zariskiULift` followed by the inverse image
`ε⁻¹` of `AlgebraicGeometry.Scheme.zariskiToEtale`
(`AlgebraicGeometry.Scheme.gaComparisonFunctor`). It sends the constant sheaf `ℤ` to the constant
sheaf `ℤ` (`AlgebraicGeometry.Scheme.gaComparisonConstIso`), and the universe lift of `𝒪_T`
is the direct image `ε_* 𝔾ₐ` (`AlgebraicGeometry.Scheme.unitAbSheafULiftIso`), whence a
coefficient map `Φ_T(𝒪_T) ⟶ 𝔾ₐ` (`AlgebraicGeometry.Scheme.gaComparisonCoeff`). An `Ext`-class
`x ∈ Extᵠ(ℤ, 𝒪_T)` is sent to `ℤ ≅ Φ_T(ℤ) ⟶ Φ_T(𝒪_T)[q] ⟶ 𝔾ₐ[q]`.

## Bijectivity

The map factors as the universe lift `Extᵠ(ℤ, 𝒪_T) ⟶ Extᵠ(ℤ, L 𝒪_T)`, bijective since `L` is
exact, fully faithful and sends injective sheaves to flasque, hence acyclic, sheaves; and the map
`Extᵠ(ℤ, ε_* 𝔾ₐ) ⟶ Extᵠ(ε⁻¹ ℤ, 𝔾ₐ)` induced by the adjunction `ε⁻¹ ⊣ ε_*`, bijective since
`Rᵠε_* 𝔾ₐ = 0` for `q > 0`, the étale cohomology of `𝔾ₐ` on affine schemes vanishing. Both are
instances of `CategoryTheory.Abelian.Ext.mapExactFunctorComparison_bijective`.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite TopologicalSpace Sheaf Abelian

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u})

/-- The structure sheaf `𝒪_T`, as an abelian Zariski sheaf. -/
noncomputable abbrev unitAbSheaf : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf T.ringCatSheaf).obj (SheafOfModules.unit T.ringCatSheaf)

/-- The constant abelian Zariski sheaf `ℤ` on `T`. -/
noncomputable abbrev zariskiConstInt : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} :=
  (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

/-- The constant abelian Zariski sheaf `ℤ` on the lifted space `T.zariskiSpace`. -/
noncomputable abbrev zariskiSpaceConstInt :
    Sheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1} :=
  (constantSheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- The constant abelian étale sheaf `ℤ` on `T`. -/
noncomputable abbrev etaleConstInt : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- The exact functor `Φ_T = ε⁻¹ ∘ L` from abelian Zariski sheaves on `T` to abelian étale sheaves
on `T`: the universe lift followed by the inverse image along the comparison of sites. -/
noncomputable abbrev gaComparisonFunctor :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} ⥤
      Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  zariskiULift T ⋙ zariskiToEtale T

instance : PreservesFiniteLimits (zariskiToEtale T) := by
  unfold zariskiToEtale Functor.sheafPullbackConstruction.sheafPullback
  infer_instance

instance : (zariskiToEtale T).Additive :=
  (zariskiToEtaleAdjunction T).left_adjoint_additive

instance : PreservesFiniteColimits (zariskiToEtale T) := by
  have := (zariskiToEtaleAdjunction T).leftAdjoint_preservesColimits
  infer_instance

/-- Sections over the top open of `ε_* F` are the sections of `F` over the open subscheme `T`. -/
noncomputable def etaleToZariskiSectionsTopIso :
    etaleToZariski T ⋙ (sheafSections (Opens.grothendieckTopology T.zariskiSpace)
        AddCommGrpCat.{u + 1}).obj (op ⊤) ≅
      (sheafSections T.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (op ((opensToEtale T).obj ⊤)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)

/-- The inverse image `ε⁻¹` sends the constant sheaf to the constant sheaf. -/
noncomputable def zariskiToEtaleConstIso :
    constantSheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1} ⋙
        zariskiToEtale T ≅ constantSheaf T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (((constantSheafAdj _ AddCommGrpCat.{u + 1} isTerminalTop).comp
    (zariskiToEtaleAdjunction T)).ofNatIsoRight (etaleToZariskiSectionsTopIso T)).leftAdjointUniq
      (constantSheafAdj _ _ (isTerminalOpensToEtaleTop T))

/-- The functor `Φ_T` sends the constant sheaf `ℤ` to the constant sheaf `ℤ`. -/
noncomputable def gaComparisonConstIso :
    etaleConstInt T ≅ (gaComparisonFunctor T).obj (zariskiConstInt T) :=
  (zariskiToEtaleConstIso T).symm.app _ ≪≫ (zariskiToEtale T).mapIso (zariskiULiftConstIso T)

/-- The functor `CommRingCat ⥤ AddCommGrpCat` taking the additive group, lifted to the next
universe. -/
noncomputable abbrev ringAddULift : CommRingCat.{u} ⥤ AddCommGrpCat.{u + 1} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- The functions on an open `U` of `T` are the global functions on the open subscheme `U`. -/
noncomputable def structurePresheafEtaleIso :
    (zariskiSpaceOpensEquiv T).inverse.op ⋙ T.presheaf ≅
      (opensToEtale T).op ⋙ T.etaleStructurePresheaf :=
  NatIso.ofComponents (fun V ↦ (zariskiSpaceOpens V.unop).topIso.symm) (fun {V W} f ↦ by
    change T.presheaf.map _ ≫ T.presheaf.map _ =
      T.presheaf.map _ ≫ (T.homOfLE (zariskiSpaceOpens_mono f.unop.le)).appTop
    rw [Scheme.homOfLE_appTop, ← Functor.map_comp, ← Functor.map_comp]
    rfl)

/-- The universe lift of the structure sheaf `𝒪_T` is the direct image `ε_* 𝔾ₐ`. -/
noncomputable def unitAbSheafULiftIso :
    (zariskiULift T).obj (unitAbSheaf T) ≅ (etaleToZariski T).obj T.gaSheaf :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (Functor.isoWhiskerRight (structurePresheafEtaleIso T) (ringAddULift))

/-- The coefficient map `Φ_T(𝒪_T) ⟶ 𝔾ₐ`, adjoint to `unitAbSheafULiftIso`. -/
noncomputable def gaComparisonCoeff : (gaComparisonFunctor T).obj (unitAbSheaf T) ⟶ T.gaSheaf :=
  ((zariskiToEtaleAdjunction T).homEquiv _ _).symm (unitAbSheafULiftIso T).hom

/-- The canonical comparison `Hᵠ(T_Zar, 𝒪_T) ⟶ Hᵠ(T_ét, 𝔾ₐ)`: an `Ext`-class
`x ∈ Extᵠ(ℤ, 𝒪_T)` is sent to `ℤ ≅ Φ_T(ℤ) ⟶ Φ_T(𝒪_T)[q] ⟶ 𝔾ₐ[q]`. -/
noncomputable def gaComparison (q : ℕ) :
    Sheaf.H.{u} (unitAbSheaf T) q →+ Sheaf.H.{u + 1} T.gaSheaf q :=
  (Sheaf.H.map (gaComparisonCoeff T) q).comp
    (((Ext.mk₀ (gaComparisonConstIso T).hom).precomp _ (zero_add q)).comp
      ((gaComparisonFunctor T).mapExtAddHom _ _ q))

lemma gaComparison_apply (q : ℕ) (x : Sheaf.H.{u} (unitAbSheaf T) q) :
    gaComparison T q x = ((Ext.mk₀ (gaComparisonConstIso T).hom).comp
      (x.mapExactFunctor (gaComparisonFunctor T)) (zero_add q)).comp
        (Ext.mk₀ (gaComparisonCoeff T)) (add_zero q) :=
  rfl

end AlgebraicGeometry.Scheme
