/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ConjugateComp

/-!
# Dual base change and the counits of the exceptional adjunctions

Consider a square of left adjoints `Sq : ι_! ⋙ c_! ≅ d_! ⋙ Δ_!` (the composition law of the lower
shriek in a cartesian square `ι ≫ c = d ≫ Δ`), identifications `ι_! ≅ ι_*`, `Δ_! ≅ Δ_*`, the base
change `Ex : c_! ⋙ Δ^* ⟶ ι^* ⋙ d_!` which is the mate of `Sq`, and its conjugate, the dual base
change `d^! ⋙ ι_* ⟶ Δ_* ⋙ c^!`. This file proves that the dual base change followed by the counit
of `Δ_! ⊣ Δ^!` is the conjugate `Δ^! ⋙ d^! ⟶ c^! ⋙ ι^!` of `Sq` followed by the counit of
`ι_! ⊣ ι^!` (`CategoryTheory.Adjunction.conjugateEquiv_baseChange_app_comp_counit`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

section OfNatIsoRight

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ R₁' : B ⥤ A} {L₂ : C ⥤ D} {R₂ R₂' : D ⥤ C}

/-- The mate along adjunctions transported along isomorphisms of the right adjoints. -/
lemma mateEquiv_ofNatIsoRight (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e₁ : R₁ ≅ R₁') (e₂ : R₂ ≅ R₂')
    (α : G ⋙ L₂ ⟶ L₁ ⋙ H) :
    mateEquiv (adj₁.ofNatIsoRight e₁) (adj₂.ofNatIsoRight e₂) α =
      Functor.whiskerRight e₁.inv G ≫ mateEquiv adj₁ adj₂ α ≫ Functor.whiskerLeft H e₂.hom := by
  ext X
  have h₁ := α.naturality (e₁.inv.app X)
  have h₂ := e₂.hom.naturality (L₂.map (G.map (e₁.inv.app X)))
  have h₃ := adj₂.unit.naturality (G.map (e₁.inv.app X))
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at h₁ h₂ h₃
  simp only [Functor.comp_obj, mateEquiv_apply, ofNatIsoRight_unit, Functor.whiskerLeft_comp,
    Functor.whiskerLeft_twice, ofNatIsoRight_counit, Functor.whiskerRight_comp,
    Functor.whiskerRight_twice, Category.assoc, Iso.inv_hom_id_assoc, NatTrans.comp_app,
    Functor.id_obj, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
    Functor.comp_map, Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp,
    NatTrans.naturality, NatTrans.naturality_assoc]
  rw [← R₂'.map_comp_assoc, ← h₁, R₂'.map_comp_assoc, ← reassoc_of% h₂, ← reassoc_of% h₃]

end OfNatIsoRight

variable {CC CF CX CP : Type*} [Category CC] [Category CF] [Category CX] [Category CP]
  {ιs : CC ⥤ CF} {Lι Sι : CF ⥤ CC} (Bι : ιs ⊣ Sι) (σι : Lι ≅ Sι)
  {Δs : CP ⥤ CX} {LΔ SΔ : CX ⥤ CP} (BΔ : Δs ⊣ SΔ) (σΔ : LΔ ≅ SΔ)
  {Lc : CC ⥤ CP} {Rc : CP ⥤ CC} (Ac : Lc ⊣ Rc) {Ld : CF ⥤ CX} {Rd : CX ⥤ CF} (Ad : Ld ⊣ Rd)
  {Rι : CC ⥤ CF} (Aι : Lι ⊣ Rι) {RΔ : CP ⥤ CX} (AΔ : LΔ ⊣ RΔ)
  (Sq : Lι ⋙ Lc ≅ Ld ⋙ LΔ)

/-- **Dual base change and the exceptional counits**: let `Ex : c_! ⋙ Δ^* ⟶ ι^* ⋙ d_!` be the mate
of a square isomorphism `Sq : ι_! ⋙ c_! ≅ d_! ⋙ Δ_!` (through `ι_! ≅ ι_*` and `Δ_! ≅ Δ_*`) and
`Θ : Δ^! ⋙ d^! ⟶ c^! ⋙ ι^!` the conjugate of `Sq`. Then
```
ι_* d^! Δ^! M --conj(Ex)--> c^! Δ_* Δ^! M ≅ c^! Δ_! Δ^! M --c^! ε_Δ--> c^! M
```
is `ι_* Θ` followed by `ι_* ≅ ι_!` and the counit `ι_! ι^! c^! M ⟶ c^! M`. -/
lemma conjugateEquiv_baseChange_app_comp_counit (Ex : Lc ⋙ Δs ⟶ ιs ⋙ Ld) [IsIso Ex]
    (hEx : mateEquiv Bι BΔ Ex =
      Functor.whiskerRight σι.inv Lc ≫ Sq.hom ≫ Functor.whiskerLeft Ld σΔ.hom)
    (Θ : RΔ ⋙ Rd ⟶ Rc ⋙ Rι) (hΘ : Θ = conjugateEquiv (Ad.comp AΔ) (Aι.comp Ac) Sq.hom)
    (M : CP) :
    (conjugateEquiv (Bι.comp Ad) (Ac.comp BΔ) Ex).app (RΔ.obj M) ≫
        Rc.map (σΔ.inv.app (RΔ.obj M) ≫ AΔ.counit.app M) =
      Sι.map (Θ.app M) ≫ σι.inv.app (Rι.obj (Rc.obj M)) ≫ Aι.counit.app (Rc.obj M) := by
  have hEx' :
      Ex = (mateEquiv (Bι.ofNatIsoRight σι.symm) (BΔ.ofNatIsoRight σΔ.symm)).symm Sq.hom := by
    rw [Equiv.eq_symm_apply, mateEquiv_ofNatIsoRight, hEx]
    ext X
    simp
  apply (Ac.homEquiv _ _).symm.injective
  have h₁ := homEquiv_symm_conjugateIsoEquiv_inv_app Bι σι BΔ σΔ Ac Ad Sq Ex hEx' (RΔ.obj M)
  rw [conjugateIsoEquiv_apply_inv, Iso.symm_inv, asIso_hom] at h₁
  have h₂ := conjugateEquiv_counit (Ad.comp AΔ) (Aι.comp Ac) Sq.hom M
  rw [← hΘ] at h₂
  simp only [Functor.comp_obj, Functor.comp_map, comp_counit_app] at h₂
  have h₃ := σι.inv.naturality (Θ.app M)
  simp only [Functor.comp_obj] at h₃
  rw [homEquiv_naturality_right_symm, h₁, homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc, Functor.id_obj]
  rw [← h₂, ← Lc.map_comp_assoc, ← h₃, Lc.map_comp_assoc]

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

section Square

variable {𝓢 𝓕 𝓒 𝓧 𝓟 : Type*} [Category 𝓢] [Category 𝓕] [Category 𝓒] [Category 𝓧] [Category 𝓟]
  {Lι : 𝓕 ⥤ 𝓒} {Rι : 𝓒 ⥤ 𝓕} (Aι : Lι ⊣ Rι) {Lc : 𝓒 ⥤ 𝓟} {Rc : 𝓟 ⥤ 𝓒} (Ac : Lc ⊣ Rc)
  {Ld : 𝓕 ⥤ 𝓧} {Rd : 𝓧 ⥤ 𝓕} (Ad : Ld ⊣ Rd) {LΔ : 𝓧 ⥤ 𝓟} {RΔ : 𝓟 ⥤ 𝓧} (AΔ : LΔ ⊣ RΔ)
  {Lp : 𝓟 ⥤ 𝓢} {Rp : 𝓢 ⥤ 𝓟} (Ap : Lp ⊣ Rp) {La : 𝓧 ⥤ 𝓢} {Ra : 𝓢 ⥤ 𝓧} (Aa : La ⊣ Ra)
  {La' : 𝓧 ⥤ 𝓢} {Ra' : 𝓢 ⥤ 𝓧} (Aa' : La' ⊣ Ra') {Lk : 𝓒 ⥤ 𝓢} {Rk : 𝓢 ⥤ 𝓒} (Ak : Lk ⊣ Rk)
  {Lb : 𝓕 ⥤ 𝓢} {Rb : 𝓢 ⥤ 𝓕} (Ab : Lb ⊣ Rb) {Lb' : 𝓕 ⥤ 𝓢} {Rb' : 𝓢 ⥤ 𝓕} (Ab' : Lb' ⊣ Rb')

/-- **Coherence of conjugate composition isomorphisms around a square over a base**: in a
commutative square `ι ≫ c = d ≫ Δ` over a base through `p`, `a`, `k = c ≫ p`, `b = d ≫ a`, with
composition isomorphisms `φ` of the left adjoints (`a' = Δ ≫ p` and `b' = ι ≫ k` the other
composites, identified with `a` and `b` by `e_a`, `e_b`), the conjugates satisfy
`d^!(e_a ≫ c_{Δ,p}) ≫ Θ ≫ ι^! c_{c,p} = c_{d,a} ≫ e_b ≫ c_{ι,k}` on `a^! x`, as soon as the
`φ`, `e_a`, `e_b` and the square `Sq` are coherent. -/
lemma conjugateEquiv_square_app (Sq : Lι ⋙ Lc ≅ Ld ⋙ LΔ) (φcp : Lk ≅ Lc ⋙ Lp)
    (φΔp : La' ≅ LΔ ⋙ Lp) (φda : Lb ≅ Ld ⋙ La) (φιk : Lb' ≅ Lι ⋙ Lk) (ea : La' ≅ La)
    (eb : Lb ≅ Lb')
    (hcoh : ∀ K, φcp.hom.app (Lι.obj K) ≫ Lp.map (Sq.hom.app K) ≫ φΔp.inv.app (Ld.obj K) ≫
      ea.hom.app (Ld.obj K) = φιk.inv.app K ≫ eb.inv.app K ≫ φda.hom.app K) (x : 𝓢) :
    Rd.map ((conjugateEquiv Aa Aa' ea.hom).app x ≫
        (conjugateEquiv Aa' (AΔ.comp Ap) φΔp.inv).app x) ≫
      (conjugateEquiv (Ad.comp AΔ) (Aι.comp Ac) Sq.hom).app (Rp.obj x) ≫
      Rι.map ((conjugateEquiv (Ac.comp Ap) Ak φcp.hom).app x) =
    (conjugateEquiv (Ad.comp Aa) Ab φda.hom).app x ≫ (conjugateEquiv Ab Ab' eb.inv).app x ≫
      (conjugateEquiv Ab' (Aι.comp Ak) φιk.inv).app x := by
  apply ((Aι.comp Ak).homEquiv _ _).symm.injective
  have r1 := conjugateEquiv_counit Ab' (Aι.comp Ak) φιk.inv x
  have r2 := conjugateEquiv_counit Ab Ab' eb.inv x
  have r3 := conjugateEquiv_counit (Ad.comp Aa) Ab φda.hom x
  have l1 := conjugateEquiv_counit (Ac.comp Ap) Ak φcp.hom x
  have l2 := conjugateEquiv_counit (Ad.comp AΔ) (Aι.comp Ac) Sq.hom (Rp.obj x)
  have l3 := conjugateEquiv_counit Aa' (AΔ.comp Ap) φΔp.inv x
  have l4 := conjugateEquiv_counit Aa Aa' ea.hom x
  simp only [Functor.comp_obj, Functor.comp_map, comp_counit_app] at r1 r2 r3 l1 l2 l3 l4
  rw [homEquiv_counit, homEquiv_counit]
  simp only [Functor.comp_obj, Functor.comp_map, comp_counit_app, Functor.map_comp, Category.assoc]
  have hR : ∀ (f : Rd.obj (Ra.obj x) ⟶ Rb'.obj x),
      Lk.map (Lι.map f) ≫ φιk.inv.app (Rb'.obj x) = φιk.inv.app _ ≫ Lb'.map f :=
    fun f ↦ (φιk.inv.naturality f)
  have hR2 := eb.inv.naturality (((conjugateEquiv (Ad.comp Aa) Ab) φda.hom).app x)
  have hRHS : Lk.map (Lι.map (((conjugateEquiv (Ad.comp Aa) Ab) φda.hom).app x)) ≫
      Lk.map (Lι.map (((conjugateEquiv Ab Ab') eb.inv).app x)) ≫
        Lk.map (Lι.map (((conjugateEquiv Ab' (Aι.comp Ak)) φιk.inv).app x)) ≫
          Lk.map (Aι.counit.app (Rk.obj x)) ≫ Ak.counit.app x =
      φιk.inv.app _ ≫ eb.inv.app _ ≫ φda.hom.app (Rd.obj (Ra.obj x)) ≫
        La.map (Ad.counit.app (Ra.obj x)) ≫ Aa.counit.app x := by
    rw [r1, ← Lk.map_comp_assoc, ← Lι.map_comp, reassoc_of% (hR _), Lb'.map_comp_assoc, r2]
    rw [reassoc_of% hR2, r3]
  rw [hRHS, ← reassoc_of% (hcoh (Rd.obj (Ra.obj x)))]
  have hC := Aι.counit.naturality ((conjugateEquiv (Ac.comp Ap) Ak φcp.hom).app x)
  simp only [Functor.comp_map, Functor.id_map] at hC
  rw [← Lk.map_comp_assoc (Lι.map (Rι.map _)), hC, Lk.map_comp_assoc, l1]
  simp only [← Category.assoc, ← Functor.map_comp]
  simp only [Functor.comp_obj]
  erw [φcp.hom.naturality]
  have l2' := congrArg Lp.map l2
  have hS₁ := Sq.hom.naturality (Rd.map ((conjugateEquiv Aa Aa' ea.hom).app x))
  have hS₂ := Sq.hom.naturality (Rd.map ((conjugateEquiv Aa' (AΔ.comp Ap) φΔp.inv).app x))
  have hd₁ := Ad.counit.naturality ((conjugateEquiv Aa Aa' ea.hom).app x)
  have hd₂ := Ad.counit.naturality ((conjugateEquiv Aa' (AΔ.comp Ap) φΔp.inv).app x)
  have hΔ := φΔp.inv.naturality (Ad.counit.app (Ra.obj x) ≫ (conjugateEquiv Aa Aa' ea.hom).app x)
  have he := ea.hom.naturality (Ad.counit.app (Ra.obj x))
  simp only [Functor.comp_map, Functor.map_comp] at l2' hS₁ hS₂
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, Category.assoc] at hd₁ hd₂ hΔ he
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  have hS₁' := congrArg Lp.map hS₁
  have hS₂' := congrArg Lp.map hS₂
  have hd₁' := congrArg (fun f ↦ Lp.map (LΔ.map f)) hd₁
  have hd₂' := congrArg (fun f ↦ Lp.map (LΔ.map f)) hd₂
  simp only [Functor.map_comp] at hS₁' hS₂' hd₁' hd₂'
  rw [reassoc_of% l2', reassoc_of% hS₂', reassoc_of% hS₁', reassoc_of% hd₂',
    reassoc_of% hd₁', l3, reassoc_of% hΔ, l4, reassoc_of% he]

end Square

end CategoryTheory.Adjunction
