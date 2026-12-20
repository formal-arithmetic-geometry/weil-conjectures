/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedCompCoherence

/-!
# Comparisons of squares of composition isomorphisms

If a functor `C` is compatible (`CategoryTheory.CompCoherence`) with composition isomorphisms
`(aq)^* ≅ q^* ⋙ a^*` and `(bq)^* ≅ q^* ⋙ b^*` on both sides, and with transports
`(aq)^* ≅ (bq)^*`, then it carries the square `q^* ⋙ a^* ≅ q^* ⋙ b^*` to the corresponding square
(`CategoryTheory.CompCoherence.map_squareIso_hom_app`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory

variable {Cs Cp Cw Ps Pp Pw : Type*} [Category* Cs] [Category* Cp] [Category* Cw] [Category* Ps]
  [Category* Pp] [Category* Pw] {CS : Cs ⥤ Ps} {CP : Cp ⥤ Pp} {CW : Cw ⥤ Pw}
  {lq : Cs ⥤ Cp} {la lb : Cp ⥤ Cw} {lA lB : Cs ⥤ Cw}
  {pq : Ps ⥤ Pp} {pa pb : Pp ⥤ Pw} {pA pB : Ps ⥤ Pw}

/-- Let `C` be compatible with composition isomorphisms `(aq)^* ≅ q^* ⋙ a^*` and
`(bq)^* ≅ q^* ⋙ b^*` on both sides, and with transports `(aq)^* ≅ (bq)^*`. Then `C` carries the
square `q^* ⋙ a^* ≅ (aq)^* ≅ (bq)^* ≅ q^* ⋙ b^*` to the corresponding square. -/
theorem CompCoherence.map_squareIso_hom_app {eA : lA ≅ lq ⋙ la} {eB : lB ≅ lq ⋙ lb}
    {cA : pq ⋙ pa ≅ pA} {cB : pq ⋙ pb ≅ pB} {φq : lq ⋙ CP ≅ CS ⋙ pq} {φa : la ⋙ CW ≅ CP ⋙ pa}
    {φb : lb ⋙ CW ≅ CP ⋙ pb} {φA : lA ⋙ CW ≅ CS ⋙ pA} {φB : lB ⋙ CW ≅ CS ⋙ pB}
    (tE : lA ≅ lB) (tP : pA ≅ pB)
    (hA : CompCoherence eA cA.symm φq φa φA) (hB : CompCoherence eB cB.symm φq φb φB)
    (ht : ∀ V, φA.hom.app V ≫ tP.hom.app (CS.obj V) = CW.map (tE.hom.app V) ≫ φB.hom.app V)
    (V : Cs) :
    pa.map (φq.inv.app V) ≫ φa.inv.app (lq.obj V) ≫
        CW.map ((eA.symm ≪≫ tE ≪≫ eB).hom.app V) =
      (cA ≪≫ tP ≪≫ cB.symm).hom.app (CS.obj V) ≫ pb.map (φq.inv.app V) ≫
        φb.inv.app (lq.obj V) := by
  have e₁ := hA V
  have e₂ := hB V
  dsimp at e₁ e₂
  have e₁' : pa.map (φq.inv.app V) ≫ φa.inv.app (lq.obj V) ≫ CW.map (eA.inv.app V) =
      cA.hom.app (CS.obj V) ≫ φA.inv.app V := by
    rw [← cancel_mono (φA.hom.app V ≫ cA.inv.app (CS.obj V))]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [e₁, ← CW.map_comp_assoc, Iso.inv_hom_id_app]
    simp [← pa.map_comp]
  have e₂' : φB.inv.app V ≫ CW.map (eB.hom.app V) = cB.inv.app (CS.obj V) ≫
      pb.map (φq.inv.app V) ≫ φb.inv.app (lq.obj V) := by
    rw [← cancel_epi (φB.hom.app V), Iso.hom_inv_id_app_assoc, reassoc_of% e₂]
    simp
  have ht' : φA.inv.app V ≫ CW.map (tE.hom.app V) =
      tP.hom.app (CS.obj V) ≫ φB.inv.app V := by
    rw [← cancel_epi (φA.hom.app V), Iso.hom_inv_id_app_assoc, reassoc_of% (ht V),
      Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp]
  rw [reassoc_of% e₁', reassoc_of% ht', e₂']
  simp only [Category.assoc]

end CategoryTheory
