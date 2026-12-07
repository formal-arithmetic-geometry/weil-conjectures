/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Mate calculus for the open level square

Abstract diagram chases used for `Systems.levelOpenComparison_realization`.

## Main statements

* `OpenSquare.cube_iff`: a cube of squares of left adjoints commutes if and only if the cube of
  their mates commutes.
* `OpenSquare.ordinary_chase`: the ordinary open square, reduced to the cube of direct images.
* `OpenSquare.underlying_chase`: the cube of direct images underlying a cube of inverse images.
* `OpenSquare.derived_chase`: the derived open square on cochain representatives, reduced to the
  ordinary open square.
-/

@[expose] public section

open CategoryTheory

namespace WeilConjectures.ExceptionalIntegralReconstruction.OpenSquare

section Cube

/-- The mate of a square whiskered at the top. -/
theorem mateEquiv_whiskerTop_app {C D E F : Type*} [Category C] [Category D] [Category E]
    [Category F] {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {G G' : C ⥤ E} {H : D ⥤ F}
    (α : TwoSquare G' L₁ L₂ H) (γ : G ⟶ G') (K : D) :
    (mateEquiv adj₁ adj₂ (α.whiskerTop γ)).app K =
      γ.app (R₁.obj K) ≫ (mateEquiv adj₁ adj₂ α).app K := by
  simp [mateEquiv, TwoSquare.whiskerTop]

/-- The mate of a square whiskered at the bottom. -/
theorem mateEquiv_whiskerBottom_app {C D E F : Type*} [Category C] [Category D] [Category E]
    [Category F] {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {G : C ⥤ E} {H H' : D ⥤ F}
    (α : TwoSquare G L₁ L₂ H) (δ : H ⟶ H') (K : D) :
    (mateEquiv adj₁ adj₂ (α.whiskerBottom δ)).app K =
      (mateEquiv adj₁ adj₂ α).app K ≫ R₂.map (δ.app K) := by
  simp [mateEquiv, TwoSquare.whiskerBottom, ← Functor.map_comp, δ.naturality]

variable {A B C D A' B' C' D' : Type*}
  [Category A] [Category B] [Category C] [Category D]
  [Category A'] [Category B'] [Category C'] [Category D']
  {L : A ⥤ B} {R : B ⥤ A} {M : C ⥤ D} {N : D ⥤ C}
  {l : A' ⥤ B'} {r : B' ⥤ A'} {m : C' ⥤ D'} {n : D' ⥤ C'}
  (a : L ⊣ R) (b : M ⊣ N) (a' : l ⊣ r) (b' : m ⊣ n)
  {G : A ⥤ C} {H : B ⥤ D} {g : A' ⥤ C'} {h : B' ⥤ D'}
  {EA : A ⥤ A'} {EB : B ⥤ B'} {EC : C ⥤ C'} {ED : D ⥤ D'}

/-- A cube of squares of left adjoints commutes if and only if the cube of their mates
commutes. -/
theorem cube_iff (γ : G ⋙ EC ≅ EA ⋙ g) (η : H ⋙ ED ≅ EB ⋙ h)
    (e : L ⋙ EB ≅ EA ⋙ l) (e' : M ⋙ ED ≅ EC ⋙ m)
    (α : TwoSquare G L M H) (α' : TwoSquare g l m h) :
    (∀ K : A, e'.inv.app (G.obj K) ≫ ED.map (α.app K) ≫ η.hom.app (L.obj K) =
      m.map (γ.hom.app K) ≫ α'.app (EA.obj K) ≫ h.map (e.inv.app K)) ↔
    ∀ K : B,
      EC.map ((mateEquiv a b α).app K) ≫
        (mateEquiv b b' (.mk _ _ _ _ e'.inv)).app (H.obj K) ≫
        n.map (η.hom.app K) =
      γ.hom.app (R.obj K) ≫
        g.map ((mateEquiv a a' (.mk _ _ _ _ e.inv)).app K) ≫
        (mateEquiv a' b' α').app (EB.obj K) := by
  let s := (α.hComp (.mk _ _ _ _ e'.inv)).whiskerBottom η.hom
  let t := ((TwoSquare.mk _ _ _ _ e.inv).hComp α').whiskerTop γ.hom
  have hs (K : A) :
      s.app K = e'.inv.app (G.obj K) ≫ ED.map (α.app K) ≫ η.hom.app (L.obj K) := by
    simp [s, TwoSquare.whiskerBottom, TwoSquare.hComp]
  have ht (K : A) :
      t.app K = m.map (γ.hom.app K) ≫ α'.app (EA.obj K) ≫ h.map (e.inv.app K) := by
    simp [t, TwoSquare.whiskerTop, TwoSquare.hComp]
  have hms (K : B) : (mateEquiv a b' s).app K = EC.map ((mateEquiv a b α).app K) ≫
      (mateEquiv b b' (.mk _ _ _ _ e'.inv)).app (H.obj K) ≫ n.map (η.hom.app K) := by
    rw [mateEquiv_whiskerBottom_app, mateEquiv_vcomp a b b']
    simp
  have hmt (K : B) : (mateEquiv a b' t).app K = γ.hom.app (R.obj K) ≫
      g.map ((mateEquiv a a' (.mk _ _ _ _ e.inv)).app K) ≫
      (mateEquiv a' b' α').app (EB.obj K) := by
    rw [mateEquiv_whiskerTop_app, mateEquiv_vcomp a a' b']
    simp
  constructor
  · intro H K
    have : s = t := by
      ext K
      exact (hs K).trans ((H K).trans (ht K).symm)
    rw [← hms, ← hmt, this]
  · intro H K
    have : s = t := by
      apply (mateEquiv a b').injective
      ext K
      exact (hms K).trans ((H K).trans (hmt K).symm)
    rw [← hs, ← ht, this]

end Cube

section Ordinary

variable {EX EZ PX PZ SX SZ TX TZ : Type*}
  [Category EX] [Category EZ] [Category PX] [Category PZ]
  [Category SX] [Category SZ] [Category TX] [Category TZ]
  {je : EX ⥤ EZ} {ie : EZ ⥤ EX} {ie' : EX ⥤ EZ}
  {jp : PX ⥤ PZ} {ip : PZ ⥤ PX} {ip' : PX ⥤ PZ}
  {CX : EX ⥤ PX} {CX' : PX ⥤ EX} {CZ : EZ ⥤ PZ} {CZ' : PZ ⥤ EZ}
  {ρeX : EX ⥤ SX} {ρeZ : EZ ⥤ SZ} {ρpX : PX ⥤ TX} {ρpZ : PZ ⥤ TZ}
  {Ie : SX ⥤ SZ} {re : SZ ⥤ SX} {Le : SX ⥤ SZ}
  {Ip : TX ⥤ TZ} {rp : TZ ⥤ TX} {Lp : TX ⥤ TZ}
  {νX : SX ⥤ TX} {νX' : TX ⥤ SX} {νZ : SZ ⥤ TZ} {νZ' : TZ ⥤ SZ}

/-- The ordinary open square, reduced to the cube of direct images: the open comparison `τ`
(the mate of the inverse-image square `level`), the realizations `op`, `oe` and the site
comparisons `sX`, `sZ` are compatible with the extension-by-zero comparison `x`, provided that
the direct-image realizations, the conjugate of `level` and the conjugate of `x` are compatible.
-/
theorem ordinary_chase
    (le : je ⊣ ie) (lp : jp ⊣ ip) (ae : ie ⊣ ie') (ap : ip ⊣ ip')
    (aCX : CX ⊣ CX') (aCZ : CZ ⊣ CZ') (Ae : Ie ⊣ re) (Ap : Ip ⊣ rp)
    (Be : re ⊣ Le) (Bp : rp ⊣ Lp) (cX : νX ⊣ νX') (cZ : νZ ⊣ νZ')
    (level : CZ ⋙ ip ≅ ie ⋙ CX) (sX : CX ⋙ ρpX ≅ ρeX ⋙ νX) (sZ : CZ ⋙ ρpZ ≅ ρeZ ⋙ νZ)
    (EI : ie ⋙ ρeX ≅ ρeZ ⋙ re) (PI : ρpZ ⋙ rp ≅ ip ⋙ ρpX)
    (oe : je ⋙ ρeZ ≅ ρeX ⋙ Ie) (op : ρpX ⋙ Ip ≅ jp ⋙ ρpZ) (x : Ie ⋙ νZ ≅ νX ⋙ Ip)
    (RX : CX' ⋙ ρeX ≅ ρpX ⋙ νX') (RZ : CZ' ⋙ ρeZ ≅ ρpZ ⋙ νZ')
    (ER : ie' ⋙ ρeZ ≅ ρeX ⋙ Le) (PR : ip' ⋙ ρpZ ≅ ρpX ⋙ Lp)
    (hoe : ∀ M, ρeX.map (le.unit.app M) ≫ EI.hom.app (je.obj M) =
      Ae.unit.app (ρeX.obj M) ≫ re.map (oe.inv.app M))
    (hop : ∀ K, ρpX.map (lp.unit.app K) ≫ PI.inv.app (jp.obj K) =
      Ap.unit.app (ρpX.obj K) ≫ rp.map (op.hom.app K))
    (hsX : mateEquiv aCX cX (.mk _ _ _ _ sX.inv) = RX.hom)
    (hsZ : mateEquiv aCZ cZ (.mk _ _ _ _ sZ.inv) = RZ.hom)
    (hEI : mateEquiv ae Be (.mk _ _ _ _ EI.inv) = ER.hom)
    (hPI : mateEquiv ap Bp (.mk _ _ _ _ PI.hom) = PR.hom)
    (hcube : ∀ K : PX,
      ρeZ.map ((mateEquiv ap ae (mateEquiv aCZ aCX (.mk _ _ _ _ level.inv))).app K) ≫
        ER.hom.app (CX'.obj K) ≫ Le.map (RX.hom.app K) =
      RZ.hom.app (ip'.obj K) ≫ νZ'.map (PR.hom.app K) ≫
        (mateEquiv Bp Be (mateEquiv cZ cX (mateEquiv Ae Ap (.mk _ _ _ _ x.inv)))).app
          (ρpX.obj K))
    (M : EX) :
    op.inv.app (CX.obj M) ≫ Ip.map (sX.hom.app M) =
      ρpZ.map (((mateEquiv le lp).symm (.mk _ _ _ _ level.inv)).app M) ≫
        sZ.hom.app (je.obj M) ≫ νZ.map (oe.hom.app M) ≫ x.hom.app (ρeX.obj M) := by
  let br := mateEquiv Ae Ap (.mk _ _ _ _ x.inv)
  have h2 := (cube_iff ap ae Bp Be RZ RX PI.symm EI
    (mateEquiv aCZ aCX (.mk _ _ _ _ level.inv)) (mateEquiv cZ cX br)).2 (by
      intro K
      simp only [Iso.symm_inv]
      rw [hEI, hPI]
      exact hcube K)
  have h1 := (cube_iff aCZ aCX cZ cX EI PI.symm sZ sX (.mk _ _ _ _ level.inv) br).2 (by
      intro K
      rw [hsX, hsZ]
      have h := h2 K
      simp only [Iso.symm_hom, Iso.symm_inv] at h ⊢
      rw [← cancel_mono (νX'.map (PI.hom.app K))]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
      rw [← h, Iso.hom_inv_id_app_assoc]
      erw [CategoryTheory.Functor.map_id, Category.comp_id])
  simp only [Iso.symm_hom] at h1
  rw [← cancel_epi (op.hom.app (CX.obj M)), Iso.hom_inv_id_app_assoc]
  apply (Ap.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  have hu : Ap.unit.app (ρpX.obj (CX.obj M)) ≫ rp.map (Ip.map (sX.hom.app M)) =
      sX.hom.app M ≫ Ap.unit.app (νX.obj (ρeX.obj M)) := (Ap.unit.naturality (sX.hom.app M)).symm
  rw [hu, ← reassoc_of% hop (CX.obj M)]
  let τ := (mateEquiv le lp).symm (.mk _ _ _ _ level.inv)
  have hn : PI.inv.app (jp.obj (CX.obj M)) ≫ rp.map (ρpZ.map (τ.app M)) =
      ρpX.map (ip.map (τ.app M)) ≫ PI.inv.app (CZ.obj (je.obj M)) :=
    (PI.inv.naturality (τ.app M)).symm
  have hτ : ρpX.map (lp.unit.app (CX.obj M)) ≫ ρpX.map (ip.map (τ.app M)) =
      ρpX.map (CX.map (le.unit.app M)) ≫ ρpX.map (level.inv.app (je.obj M)) := by
    rw [← ρpX.map_comp, ← ρpX.map_comp]
    exact congrArg ρpX.map (unit_mateEquiv_symm le lp (.mk _ _ _ _ level.inv) M).symm
  have h1' : ρpX.map (level.inv.app (je.obj M)) ≫ PI.inv.app (CZ.obj (je.obj M)) =
      sX.hom.app (ie.obj (je.obj M)) ≫ νX.map (EI.hom.app (je.obj M)) ≫
        br.app (ρeZ.obj (je.obj M)) ≫ rp.map (sZ.inv.app (je.obj M)) := by
    rw [← h1, Iso.hom_inv_id_app_assoc]
  have hs : ρpX.map (CX.map (le.unit.app M)) ≫ sX.hom.app (ie.obj (je.obj M)) =
      sX.hom.app M ≫ νX.map (ρeX.map (le.unit.app M)) := sX.hom.naturality _
  have hb : br.app (ρeZ.obj (je.obj M)) ≫ rp.map (νZ.map (oe.hom.app M)) =
      νX.map (re.map (oe.hom.app M)) ≫ br.app (Ie.obj (ρeX.obj M)) := (br.naturality _).symm
  have ho : νX.map (ρeX.map (le.unit.app M)) ≫ νX.map (EI.hom.app (je.obj M)) ≫
      νX.map (re.map (oe.hom.app M)) = νX.map (Ae.unit.app (ρeX.obj M)) := by
    rw [← νX.map_comp, ← νX.map_comp]
    erw [reassoc_of% hoe]
    rw [← re.map_comp]
    erw [Iso.inv_hom_id_app, re.map_id, Category.comp_id]
    rfl
  have hx := unit_mateEquiv Ae Ap (.mk _ _ _ _ x.inv) (ρeX.obj M)
  rw [reassoc_of% hn, reassoc_of% hτ, reassoc_of% h1', ← rp.map_comp_assoc, Iso.inv_hom_id_app]
  erw [rp.map_id, Category.id_comp]
  rw [reassoc_of% hs, reassoc_of% hb, reassoc_of% ho]
  erw [reassoc_of% hx]
  rw [← rp.map_comp, Iso.inv_hom_id_app]
  erw [rp.map_id, Category.comp_id]

end Ordinary

section Transpose

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']

/-- A square whose Hom-transposes are given by a square of right adjoints has this square as
its mate. -/
theorem mateEquiv_eq_of_transpose {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
    {F : C ⥤ C'} {G : D ⥤ D'} (a : L ⊣ R) (b : L' ⊣ R') (α : TwoSquare F L L' G)
    (β : TwoSquare R G F R')
    (h : ∀ M N (f : L.obj M ⟶ N),
      b.homEquiv _ _ (α.app M ≫ G.map f) = F.map (a.homEquiv _ _ f) ≫ β.app N) :
    mateEquiv a b α = β := by
  apply mateEquiv_eq_of_unit
  intro M
  have hM := h M (L.obj M) (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, Adjunction.homEquiv_unit] at hM
  simpa using hM.symm

/-- Mates along two left adjoints of the same functor differ by the canonical isomorphism
between them. -/
theorem mateEquiv_leftAdjointUniq {M : C ⥤ D} {N : D ⥤ C} {l₁ l₂ : C' ⥤ D'} {r : D' ⥤ C'}
    {E : C ⥤ C'} {E' : D ⥤ D'} (a : M ⊣ N) (b₁ : l₁ ⊣ r) (b₂ : l₂ ⊣ r)
    (α : TwoSquare E M l₁ E') :
    mateEquiv a b₂ (Functor.whiskerLeft E (b₁.leftAdjointUniq b₂).inv ≫ α) =
      mateEquiv a b₁ α := by
  apply mateEquiv_eq_of_unit
  intro K
  rw [unit_mateEquiv]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.map_comp]
  rw [← Category.assoc]
  congr 1
  rw [← Adjunction.unit_leftAdjointUniq_hom_app b₁ b₂, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rfl

end Transpose

/-- The unit of an adjunction transported along an isomorphism of right adjoints. -/
theorem ofNatIsoRight_unit_app {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G H : D ⥤ C} (adj : F ⊣ G) (iso : G ≅ H) (X : C) :
    (adj.ofNatIsoRight iso).unit.app X = adj.unit.app X ≫ iso.hom.app (F.obj X) := by
  simp

section Underlying

/-- Rotating an equation of two composites of three isomorphisms. -/
theorem iso_rotate {C : Type*} [Category C] {X Y Z W Y' Z' : C} (a : X ≅ Y) (b : Y ≅ Z)
    (c : Z ≅ W) (d : X ≅ Y') (e : Y' ≅ Z') (f : Z' ≅ W)
    (h : a.hom ≫ b.hom ≫ c.hom = d.hom ≫ e.hom ≫ f.hom) :
    b.inv ≫ a.inv ≫ d.hom = c.hom ≫ f.inv ≫ e.inv := by
  rw [← cancel_mono e.hom, ← cancel_mono f.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h]
  simp

/-- Moving the outer isomorphisms of an equation of composites to the other side. -/
theorem iso_rotate' {C : Type*} [Category C] {X Y Z W X' Z' : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (c : Z ≅ W) (d : X ≅ X') (e : X' ⟶ Z') (f : Z' ⟶ W)
    (h : a ≫ b ≫ c.hom = d.hom ≫ e ≫ f) :
    d.inv ≫ a ≫ b = e ≫ f ≫ c.inv := by
  rw [← cancel_mono c.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  simp

variable {EX EZ PX PZ QX QZ RX RZ : Type*}
  [Category EX] [Category EZ] [Category PX] [Category PZ]
  [Category QX] [Category QZ] [Category RX] [Category RZ]
  {ie : EZ ⥤ EX} {ie' : EX ⥤ EZ} {ip : PZ ⥤ PX} {ip' : PX ⥤ PZ}
  {CX : EX ⥤ PX} {CX' : PX ⥤ EX} {CZ : EZ ⥤ PZ} {CZ' : PZ ⥤ EZ}
  {UEX : EX ⥤ QX} {UEZ : EZ ⥤ QZ} {UPX : PX ⥤ RX} {UPZ : PZ ⥤ RZ}
  {ies : QZ ⥤ QX} {Ve : QX ⥤ QZ} {ips : RZ ⥤ RX} {Vp : RX ⥤ RZ}
  {νX : QX ⥤ RX} {VX : RX ⥤ QX} {νZ : QZ ⥤ RZ} {VZ : RZ ⥤ QZ}

/-- The cube of direct images underlying a square of inverse images: if the inverse images of
the module categories `level` lift the inverse images `cmp` of the underlying categories, then
the conjugate of `level` lifts the conjugate of `cmp`. -/
theorem underlying_chase (ae : ie ⊣ ie') (ap : ip ⊣ ip') (aCX : CX ⊣ CX') (aCZ : CZ ⊣ CZ')
    (sS : ies ⊣ Ve) (sP : ips ⊣ Vp) (sX : νX ⊣ VX) (sZ : νZ ⊣ VZ)
    (level : CZ ⋙ ip ≅ ie ⋙ CX) (mie : ie ⋙ UEX ≅ UEZ ⋙ ies) (mip : ip ⋙ UPX ≅ UPZ ⋙ ips)
    (mCX : CX ⋙ UPX ≅ UEX ⋙ νX) (mCZ : CZ ⋙ UPZ ≅ UEZ ⋙ νZ) (cmp : ies ⋙ νX ≅ νZ ⋙ ips)
    (rie : ie' ⋙ UEZ ≅ UEX ⋙ Ve) (rip : ip' ⋙ UPZ ≅ UPX ⋙ Vp)
    (rCX : CX' ⋙ UEX ≅ UPX ⋙ VX) (rCZ : CZ' ⋙ UEZ ≅ UPZ ⋙ VZ)
    (hund : ∀ K, UPX.map (level.hom.app K) ≫ mCX.hom.app (ie.obj K) ≫ νX.map (mie.hom.app K) =
      mip.hom.app (CZ.obj K) ≫ ips.map (mCZ.hom.app K) ≫ cmp.inv.app (UEZ.obj K))
    (hie : mateEquiv ae sS (.mk _ _ _ _ mie.inv) = rie.hom)
    (hip : mateEquiv ap sP (.mk _ _ _ _ mip.inv) = rip.hom)
    (hCX : mateEquiv aCX sX (.mk _ _ _ _ mCX.inv) = rCX.hom)
    (hCZ : mateEquiv aCZ sZ (.mk _ _ _ _ mCZ.inv) = rCZ.hom) (K : PX) :
    UEZ.map ((mateEquiv ap ae (mateEquiv aCZ aCX (.mk _ _ _ _ level.inv))).app K) ≫
        rie.hom.app (CX'.obj K) ≫ Ve.map (rCX.hom.app K) =
      rCZ.hom.app (ip'.obj K) ≫ VZ.map (rip.hom.app K) ≫
        (conjugateEquiv (sZ.comp sP) (sS.comp sX) cmp.hom).app (UPX.obj K) := by
  have h1 := (cube_iff aCZ aCX sZ sX mie mip mCZ mCX (.mk _ _ _ _ level.inv)
    (.mk _ _ _ _ cmp.hom)).1 (by
      intro K
      simpa using iso_rotate (UPX.mapIso (level.app K)) (mCX.app (ie.obj K))
        (νX.mapIso (mie.app K)) (mip.app (CZ.obj K)) (ips.mapIso (mCZ.app K))
        (cmp.symm.app (UEZ.obj K)) (hund K))
  have h2 := (cube_iff ap ae sP sS rCZ rCX mip mie
    (mateEquiv aCZ aCX (.mk _ _ _ _ level.inv)) (mateEquiv sZ sX (.mk _ _ _ _ cmp.hom))).1 (by
      intro K
      have h := h1 K
      rw [hCX, hCZ] at h
      exact iso_rotate' _ _ (VX.mapIso (mip.app K)) (mie.app (CZ'.obj K)) _ _ h)
  have h := h2 K
  rw [hie, hip, iterated_mateEquiv_conjugateEquiv sZ sX sS sP] at h
  exact h

end Underlying

/-- The diagram chase reducing `Systems.levelOpenComparison_realization` on the image of a
cochain complex to the ordinary open square, in an arbitrary category. -/
theorem derived_chase {C : Type*} [Category C]
    {a₀ a₁ a₂ a₃ b₁ b₂ c₁ c₂ d₁ d₂ q e₁ e₂ g₁ h₁ i₁ i₂ i₃ j₁ j₂ j₃ v₁ x₁ x₂ z₁ z₂ : C}
    {Ltop : a₀ ⟶ a₁} {Lplo : a₁ ⟶ a₂} {LsX : a₂ ⟶ a₃} {RsZ : a₀ ⟶ b₁} {Roe : b₁ ⟶ b₂}
    {r₁ : b₂ ⟶ c₁} {r₂ : c₁ ⟶ c₂} {r₃ : c₂ ⟶ a₃} (Ψ₁ : a₃ ⟶ d₁) (Ψ₂ : d₁ ⟶ d₂) (Ψ₃ : d₂ ⟶ q)
    [IsIso Ψ₁] [IsIso Ψ₂] [IsIso Ψ₃]
    {m₁ : a₂ ⟶ e₁} {m₂ : e₁ ⟶ e₂} {m₃ : e₂ ⟶ d₂} {k₁ : e₂ ⟶ g₁} {k₂ : g₁ ⟶ q}
    {n₁ : a₁ ⟶ h₁} {n₂ : h₁ ⟶ e₁} {p₁ : h₁ ⟶ i₁} {p₂ : i₁ ⟶ i₂} {p₃ : i₂ ⟶ g₁}
    {o₁ : i₂ ⟶ j₁} {o₂ : j₁ ⟶ j₂} {o₃ : j₂ ⟶ j₃} {o₄ : j₃ ⟶ q} {t₁ : i₁ ⟶ i₃} {t₂ : i₃ ⟶ j₁}
    {u₁ : a₀ ⟶ v₁} {u₂ : v₁ ⟶ i₃} {w₁ : v₁ ⟶ x₁} {w₂ : x₁ ⟶ x₂} {w₃ : x₂ ⟶ j₂} {y₁ : b₁ ⟶ x₁}
    {s₁ : b₂ ⟶ z₁} {s₂ : z₁ ⟶ z₂} {s₃ : x₂ ⟶ z₂} {s₄ : z₂ ⟶ j₃}
    (h3 : LsX ≫ Ψ₁ ≫ Ψ₂ = m₁ ≫ m₂ ≫ m₃) (hIp : m₃ ≫ Ψ₃ = k₁ ≫ k₂)
    (hPLO : Lplo ≫ m₁ = n₁ ≫ n₂) (h2 : n₂ ≫ m₂ ≫ k₁ = p₁ ≫ p₂ ≫ p₃)
    (hO : p₃ ≫ k₂ = o₁ ≫ o₂ ≫ o₃ ≫ o₄) (hρ : p₂ ≫ o₁ = t₁ ≫ t₂)
    (h1 : Ltop ≫ n₁ ≫ p₁ ≫ t₁ = u₁ ≫ u₂) (h4 : u₂ ≫ t₂ ≫ o₂ = w₁ ≫ w₂ ≫ w₃)
    (hsZ : u₁ ≫ w₁ = RsZ ≫ y₁) (h5 : Roe ≫ s₁ ≫ s₂ = y₁ ≫ w₂ ≫ s₃)
    (hνZ : s₃ ≫ s₄ = w₃ ≫ o₃) (h6 : r₁ ≫ r₂ ≫ r₃ ≫ Ψ₁ ≫ Ψ₂ ≫ Ψ₃ = s₁ ≫ s₂ ≫ s₄ ≫ o₄) :
    Ltop ≫ Lplo ≫ LsX = RsZ ≫ Roe ≫ r₁ ≫ r₂ ≫ r₃ := by
  rw [← cancel_mono (Ψ₁ ≫ Ψ₂ ≫ Ψ₃)]
  simp only [Category.assoc]
  rw [reassoc_of% h3, hIp, reassoc_of% hPLO, reassoc_of% h2, hO, reassoc_of% hρ,
    reassoc_of% h1, reassoc_of% h4, reassoc_of% hsZ, ← reassoc_of% hνZ, ← reassoc_of% h5, h6]

end WeilConjectures.ExceptionalIntegralReconstruction.OpenSquare
