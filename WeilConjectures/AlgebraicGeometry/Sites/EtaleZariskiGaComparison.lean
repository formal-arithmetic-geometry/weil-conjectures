/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Sites.ZariskiULift
public import WeilConjectures.AlgebraicGeometry.Sites.GaFrobenius
public import WeilConjectures.AlgebraicGeometry.Cohomology.Defs
public import WeilConjectures.CategoryTheory.Sites.ConstantSheafLeftAdjoint

/-!
# The direct image of `𝔾ₐ` to the Zariski site

For a scheme `T`, the direct image `ε_* 𝔾ₐ` of the étale sheaf `𝔾ₐ` to the (lifted) Zariski
site is the universe lift of the structure sheaf `𝒪_T`
(`AlgebraicGeometry.Scheme.zariskiULiftStructureSheafIso`), and `𝔾ₐ` is `ε_*`-acyclic, since it
has no higher cohomology on affine schemes (`AlgebraicGeometry.Scheme.rightAcyclic_gaSheaf`).
Hence the edge map `Hᵠ(T_Zar, ε_* 𝔾ₐ) ⟶ Hᵠ(T_ét, 𝔾ₐ)` is bijective
(`AlgebraicGeometry.Scheme.zariskiToEtale_mapExtCounit_gaSheaf_bijective`).

We also record that the inverse image `ε⁻¹` is exact and sends the constant sheaf `ℤ` to the
constant sheaf `ℤ` (`AlgebraicGeometry.Scheme.zariskiToEtaleConstantIso`).
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u})

instance : (zariskiToEtale T).Additive :=
  (zariskiToEtaleAdjunction T).left_adjoint_additive

instance : PreservesFiniteLimits (zariskiToEtale T) :=
  inferInstance

instance : PreservesFiniteColimits (zariskiToEtale T) :=
  have := (zariskiToEtaleAdjunction T).leftAdjoint_preservesColimits
  inferInstance

/-- The inverse image `ε⁻¹` sends constant sheaves to constant sheaves. -/
noncomputable def zariskiToEtaleConstantIso :
    constantSheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1} ⋙
      zariskiToEtale T ≅ constantSheaf T.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (zariskiToEtaleAdjunction T).constantSheafCompIso isTerminalTop (isTerminalOpensToEtaleTop T)
    ((opensToEtale T).sheafPushforwardContinuousCompSheafSectionsObjIso _ _ _ (op ⊤))

/-- The sections of `𝒪_T` over an open `U` are the global sections of the open subscheme `U`. -/
noncomputable def structureSheafSectionsAddEquiv (U : T.Opens) :
    ((SheafOfModules.toSheaf T.ringCatSheaf).obj
      (SheafOfModules.unit T.ringCatSheaf)).obj.obj (op U) ≃+ Γ(U.toScheme, ⊤) :=
  U.topIso.symm.commRingCatIsoToRingEquiv.toAddEquiv

/-- Two composites of restriction maps of a presheaf of commutative rings on the opens of a
scheme with the same source and target agree. -/
lemma presheaf_map_map_eq {A B B' C : T.Opensᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) (f' : A ⟶ B')
    (g' : B' ⟶ C) (x : T.presheaf.obj A) :
    T.presheaf.map g (T.presheaf.map f x) = T.presheaf.map g' (T.presheaf.map f' x) := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, Subsingleton.elim (f ≫ g) (f' ≫ g')]

lemma structureSheafSectionsAddEquiv_naturality {U U' : T.Opens} (h : U' ≤ U)
    (x : ((SheafOfModules.toSheaf T.ringCatSheaf).obj
      (SheafOfModules.unit T.ringCatSheaf)).obj.obj (op U)) :
    structureSheafSectionsAddEquiv T U' (((SheafOfModules.toSheaf T.ringCatSheaf).obj
      (SheafOfModules.unit T.ringCatSheaf)).obj.map (homOfLE h).op x) =
      (T.homOfLE h).appTop (structureSheafSectionsAddEquiv T U x) := by
  rw [Scheme.homOfLE_appTop]
  exact presheaf_map_map_eq T _ _ _ _ x

/-- The universe lift of the structure sheaf `𝒪_T` is the direct image `ε_* 𝔾ₐ`. -/
noncomputable def zariskiULiftStructureSheafIso :
    (zariskiULift T).obj ((SheafOfModules.toSheaf T.ringCatSheaf).obj
      (SheafOfModules.unit T.ringCatSheaf)) ≅ (etaleToZariski T).obj T.gaSheaf :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun V ↦ AddEquiv.toAddCommGrpIso
    (AddEquiv.ulift.trans ((structureSheafSectionsAddEquiv T (zariskiSpaceOpens V.unop)).trans
      AddEquiv.ulift.symm))) (fun {V W} i ↦ by
        ext x
        apply ULift.ext
        exact structureSheafSectionsAddEquiv_naturality T _ (ULift.down x)))

lemma zariskiULiftStructureSheafIso_hom_hom_app_apply (V : TopologicalSpace.Opens T.zariskiSpace)
    (x : ((zariskiULift T).obj ((SheafOfModules.toSheaf T.ringCatSheaf).obj
      (SheafOfModules.unit T.ringCatSheaf))).obj.obj (op V)) :
    (zariskiULiftStructureSheafIso T).hom.hom.app (op V) x =
      ULift.up (structureSheafSectionsAddEquiv T (zariskiSpaceOpens V) (ULift.down x)) :=
  rfl

/-- The identification `L 𝒪_T ≅ ε_* 𝔾ₐ` intertwines multiplication by a global function. -/
@[reassoc]
lemma zariskiULift_map_smulHom_comp_structureSheafIso_hom (a : Γ(T, ⊤)) :
    (zariskiULift T).map ((SheafOfModules.toSheaf T.ringCatSheaf).map
        (Modules.smulHom (SheafOfModules.unit T.ringCatSheaf) a)) ≫
          (zariskiULiftStructureSheafIso T).hom =
      (zariskiULiftStructureSheafIso T).hom ≫ (etaleToZariski T).map (gaMul a) := by
  ext V x
  apply ULift.ext
  change (zariskiSpaceOpens V.unop).topIso.inv
      (T.presheaf.map (homOfLE le_top).op a *
        (ULift.down x : Γ(T, zariskiSpaceOpens V.unop))) =
    (zariskiSpaceOpens V.unop).ι.appTop a *
      (zariskiSpaceOpens V.unop).topIso.inv (ULift.down x : Γ(T, zariskiSpaceOpens V.unop))
  rw [map_mul, Scheme.Opens.ι_appTop]
  congr 1
  rw [Scheme.Opens.topIso_inv, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The étale sheaf `𝔾ₐ` is acyclic for the direct image `ε_*` to the Zariski site: its
cohomology on affine opens vanishes in positive degrees. -/
lemma rightAcyclic_gaSheaf : (etaleToZariski T).rightAcyclic T.gaSheaf := fun q ↦
  isZero_rightDerived_etaleToZariski_of_subsingleton_H _ (q + 1) fun U hU ↦ by
    have : IsAffine U := hU
    have := subsingleton_sheafH_gaSheaf_of_isAffine U q
    refine Function.Injective.subsingleton (f := Sheaf.H.map (upperStarGaSheafToGaSheaf U.ι) _)
      fun x y hxy ↦ ?_
    have h := congrArg (Sheaf.H.map (inv (upperStarGaSheafToGaSheaf U.ι)) (q + 1)) hxy
    rwa [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, IsIso.hom_inv_id,
      Sheaf.H.map_id_apply, Sheaf.H.map_id_apply] at h

/-- **The étale edge map for `𝔾ₐ`**: the map `Ext(A, ε_* 𝔾ₐ) ⟶ Ext(ε⁻¹ A, 𝔾ₐ)` is bijective,
since `𝔾ₐ` is `ε_*`-acyclic. -/
theorem zariskiToEtale_mapExtCounit_gaSheaf_bijective
    (A : Sheaf (Opens.grothendieckTopology T.zariskiSpace) AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective ((zariskiToEtaleAdjunction T).mapExtCounit A T.gaSheaf n) :=
  (zariskiToEtaleAdjunction T).mapExtCounit_bijective_of_rightAcyclic A n _
    (rightAcyclic_gaSheaf T)

/-- The comparison `ℤ ⟶ Ψ(ℤ)` of constant sheaves along the functor `Ψ = L ⋙ ε⁻¹`
(universe lift followed by inverse image to the étale site). -/
noncomputable def gaComparisonConstant (T : Scheme.{u}) :
    (constantSheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
      (zariskiULift T ⋙ zariskiToEtale T).obj ((constantSheaf (Opens.grothendieckTopology T)
        AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) :=
  ((zariskiToEtaleConstantIso T).app (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv ≫
    (zariskiToEtale T).map (zariskiULiftConstant T)

/-- The comparison `Ψ(𝒪_T) ⟶ 𝔾ₐ` along the functor `Ψ = L ⋙ ε⁻¹`, adjoint to
`L 𝒪_T ≅ ε_* 𝔾ₐ`. -/
noncomputable def gaComparisonCoeff (T : Scheme.{u}) :
    (zariskiULift T ⋙ zariskiToEtale T).obj ((SheafOfModules.toSheaf T.ringCatSheaf).obj
      (SheafOfModules.unit T.ringCatSheaf)) ⟶ T.gaSheaf :=
  (zariskiToEtale T).map (zariskiULiftStructureSheafIso T).hom ≫
    (zariskiToEtaleAdjunction T).counit.app T.gaSheaf

/-- The comparison `Ψ(𝒪_T) ⟶ 𝔾ₐ` intertwines multiplication by a global function. -/
lemma map_smulHom_comp_gaComparisonCoeff (T : Scheme.{u}) (a : Γ(T, ⊤)) :
    (zariskiULift T ⋙ zariskiToEtale T).map ((SheafOfModules.toSheaf T.ringCatSheaf).map
        (Modules.smulHom (SheafOfModules.unit T.ringCatSheaf) a)) ≫ gaComparisonCoeff T =
      gaComparisonCoeff T ≫ gaMul a := by
  rw [gaComparisonCoeff, Functor.comp_map, ← Functor.map_comp_assoc,
    zariskiULift_map_smulHom_comp_structureSheafIso_hom, Functor.map_comp, Category.assoc,
    Adjunction.counit_naturality, Category.assoc]

end AlgebraicGeometry.Scheme
