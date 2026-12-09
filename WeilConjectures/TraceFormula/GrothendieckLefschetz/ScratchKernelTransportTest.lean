module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KunnethAdjointPushforward
import WeilConjectures.Tactic.TransportExact
import WeilConjectures.Tactic.ExactModProofs

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

/-- abstract B -/
lemma CategoryTheory.MonoidalCategory.pairing_whiskerLeft_eq {𝒜 𝒞 : Type*} [Category* 𝒜]
    [Category* 𝒞] [MonoidalCategory 𝒜] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    (P : 𝒜 ⥤ 𝒞) [P.LaxMonoidal] {Z : 𝒞} (a : 𝒞) {K E E' ω ω' : 𝒜} (χ : E ⟶ E')
    (ev : K ⊗ E' ⟶ ω') (φ : K ⊗ E ⟶ ω) (τ : ω ⟶ ω') (h : K ◁ χ ≫ ev = φ ≫ τ)
    (b : Z ⟶ P.obj K ⊗ (a ⊗ P.obj E)) (y : a ⊗ P.obj E ⟶ a ⊗ P.obj E') (hy : y = a ◁ P.map χ) :
    b ≫ P.obj K ◁ y ≫ (α_ _ _ _).inv ≫ (β_ (P.obj K) a).hom ▷ P.obj E' ≫
        (α_ _ _ _).hom ≫ a ◁ μ P K E' ≫ a ◁ P.map ev =
      (b ≫ (α_ _ _ _).inv ≫ (β_ (P.obj K) a).hom ▷ P.obj E ≫ (α_ _ _ _).hom ≫
        a ◁ μ P K E ≫ a ◁ P.map φ) ≫ a ◁ P.map τ := by
  subst hy
  simp only [Category.assoc]
  congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, μ_natural_right,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, Category.assoc, ← P.map_comp, h,
    P.map_comp]


namespace CategoryTheory

variable {𝒜 ℬ 𝒞 𝒞' : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Category* 𝒞']
  [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒞] [MonoidalCategory 𝒞']

/-- A cup product compatibility. -/
lemma Functor.map_μ_comp_map_cup_comp_baseChange (P₂ : 𝒜 ⥤ 𝒞) [P₂.Monoidal] (Q : 𝒞 ⥤ 𝒞')
    [Q.Monoidal] (Lc : 𝒜 ⥤ 𝒞') [Lc.Monoidal] (Lf : 𝒜 ⥤ ℬ) [Lf.Monoidal] (P₂' : ℬ ⥤ 𝒞')
    [P₂'.Monoidal] {R : ℬ ⥤ 𝒜} (adj : Lf ⊣ R) (c₁ : Lc ≅ P₂ ⋙ Q) (c₂ : Lc ≅ Lf ⋙ P₂')
    (hc₁ : ∀ X Y : 𝒜, δ Lc X Y ≫ (c₁.hom.app X ⊗ₘ c₁.hom.app Y) =
      c₁.hom.app (X ⊗ Y) ≫ Q.map (δ P₂ X Y) ≫ δ Q _ _)
    (hc₂ : ∀ X Y : 𝒜, δ Lc X Y ≫ (c₂.hom.app X ⊗ₘ c₂.hom.app Y) =
      c₂.hom.app (X ⊗ Y) ≫ P₂'.map (δ Lf X Y) ≫ δ P₂' _ _)
    {N N' : ℬ} (cup : R.obj N ⊗ R.obj N' ⟶ R.obj (N ⊗ N'))
    (hcup : Lf.map cup ≫ adj.counit.app (N ⊗ N') =
      δ Lf _ _ ≫ adj.counit.app N ▷ Lf.obj (R.obj N') ≫ N ◁ adj.counit.app N') :
    Q.map (μ P₂ (R.obj N) (R.obj N') ≫ P₂.map cup) ≫ c₁.inv.app (R.obj (N ⊗ N')) ≫
        c₂.hom.app (R.obj (N ⊗ N')) ≫ P₂'.map (adj.counit.app (N ⊗ N')) =
      δ Q _ _ ≫ ((c₁.inv.app (R.obj N) ≫ c₂.hom.app (R.obj N) ≫ P₂'.map (adj.counit.app N)) ⊗ₘ
        (c₁.inv.app (R.obj N') ≫ c₂.hom.app (R.obj N') ≫ P₂'.map (adj.counit.app N'))) ≫
        μ P₂' N N' := by
  have h₁ : Q.map (μ P₂ (R.obj N) (R.obj N')) ≫ c₁.inv.app _ =
      δ Q _ _ ≫ (c₁.inv.app _ ⊗ₘ c₁.inv.app _) ≫ μ Lc _ _ := by
    rw [← cancel_epi (c₁.hom.app (R.obj N ⊗ R.obj N') ≫ Q.map (δ P₂ _ _)), Category.assoc,
      ← Q.map_comp_assoc, Functor.Monoidal.δ_μ, Q.map_id, Category.id_comp, Iso.hom_inv_id_app,
      Category.assoc, reassoc_of% (hc₁ _ _).symm]
    simp
  have h₂ : μ Lc (R.obj N) (R.obj N') ≫ c₂.hom.app _ =
      (c₂.hom.app _ ⊗ₘ c₂.hom.app _) ≫ μ P₂' _ _ ≫ P₂'.map (μ Lf _ _) := by
    rw [← cancel_epi (δ Lc _ _), Functor.Monoidal.δ_μ_assoc, reassoc_of% (hc₂ _ _)]
    simp [← P₂'.map_comp]
  have n₁ := c₁.inv.naturality cup
  have n₂ := c₂.hom.naturality cup
  simp only [Functor.comp_map] at n₁ n₂
  rw [Q.map_comp, Category.assoc, reassoc_of% n₁, reassoc_of% n₂, ← P₂'.map_comp, hcup,
    reassoc_of% h₁, reassoc_of% h₂]
  simp only [← P₂'.map_comp, Functor.Monoidal.μ_δ_assoc]
  rw [show adj.counit.app N ▷ Lf.obj (R.obj N') ≫ N ◁ adj.counit.app N' =
    adj.counit.app N ⊗ₘ adj.counit.app N' from (MonoidalCategory.tensorHom_def _ _).symm, ← μ_natural]
  simp only [tensorHom_comp_tensorHom_assoc]
  rfl


section Braided

variable [BraidedCategory 𝒞] [BraidedCategory 𝒞']

/-- coherence for an oplax braided functor -/
lemma Functor.map_pairingBraid_comp_δ (Q : 𝒞 ⥤ 𝒞') [Q.OplaxMonoidal]
    (hβ : ∀ X Y : 𝒞, Q.map (β_ X Y).hom ≫ δ Q Y X = δ Q X Y ≫ (β_ _ _).hom) (a e k : 𝒞) :
    Q.map ((β_ (a ⊗ e) k).hom ≫ (α_ k a e).inv ≫ (β_ k a).hom ▷ e ≫ (α_ a k e).hom) ≫
        δ Q a (k ⊗ e) ≫ Q.obj a ◁ δ Q k e =
      δ Q (a ⊗ e) k ≫ δ Q a e ▷ Q.obj k ≫ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫
        (β_ _ _).hom ▷ _ ≫ (α_ _ _ _).hom := by
  simp only [Q.map_comp, Category.assoc]
  rw [← OplaxMonoidal.associativity, ← δ_natural_left_assoc, ← comp_whiskerRight_assoc, hβ,
    comp_whiskerRight_assoc, ← OplaxMonoidal.associativity_inv_assoc, reassoc_of% (hβ _ _),
    ← BraidedCategory.braiding_naturality_left_assoc]

omit [BraidedCategory 𝒞] in
/-- naturality of the pairing braid -/
lemma pairingBraid_naturality {X Y Z X' Y' Z' : 𝒞'} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (β_ (X' ⊗ Y') Z').hom ≫ (α_ Z' X' Y').inv ≫ (β_ Z' X').hom ▷ Y' ≫
        (α_ X' Z' Y').hom =
      (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv ≫ (β_ Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫
        (f ⊗ₘ (h ⊗ₘ g)) := by
  rw [BraidedCategory.braiding_naturality_assoc, associator_inv_naturality_assoc,
    reassoc_of% (show ((h ⊗ₘ f) ⊗ₘ g) ≫ (β_ Z' X').hom ▷ Y' = (β_ Z X).hom ▷ Y ≫ ((f ⊗ₘ h) ⊗ₘ g) by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]),
    associator_naturality]

/-- the evaluation part, abstractly -/
lemma Adjunction.evaluation_comp_kunneth (Q : 𝒞 ⥤ 𝒞') [Q.Monoidal] {G : 𝒞' ⥤ 𝒞}
    (adj : Q ⊣ G) (P₂ : 𝒜 ⥤ 𝒞) [P₂.Monoidal] (P₂' : ℬ ⥤ 𝒞') [P₂'.Monoidal] (R : ℬ ⥤ 𝒜)
    (hβ : ∀ X Y : 𝒞, Q.map (β_ X Y).hom ≫ δ Q Y X = δ Q X Y ≫ (β_ _ _).hom)
    {M D ω : ℬ} (ev : M ⊗ D ⟶ ω) (a : 𝒞) (a' : 𝒞') (t₁ : Q.obj a ⟶ a')
    (t₂ : ∀ N : ℬ, Q.obj (P₂.obj (R.obj N)) ⟶ P₂'.obj N)
    (ht₂ : Q.map (P₂.map (R.map ev)) ≫ t₂ ω = t₂ (M ⊗ D) ≫ P₂'.map ev)
    (cup : R.obj M ⊗ R.obj D ⟶ R.obj (M ⊗ D))
    (hcup : Q.map (μ P₂ _ _ ≫ P₂.map cup) ≫ t₂ (M ⊗ D) =
      δ Q _ _ ≫ (t₂ M ⊗ₘ t₂ D) ≫ μ P₂' M D)
    (Pk : a ⊗ P₂.obj (R.obj D) ⟶ G.obj (a' ⊗ P₂'.obj D))
    (hPk : (adj.homEquiv _ _).symm Pk = δ Q _ _ ≫ t₁ ▷ _ ≫ a' ◁ t₂ D)
    (Pkω : a ⊗ P₂.obj (R.obj ω) ⟶ G.obj (a' ⊗ P₂'.obj ω))
    (hPkω : (adj.homEquiv _ _).symm Pkω = δ Q _ _ ≫ t₁ ▷ _ ≫ a' ◁ t₂ ω)
    (pm : G.obj (a' ⊗ P₂'.obj D) ⊗ P₂.obj (R.obj M) ⟶
      G.obj ((a' ⊗ P₂'.obj D) ⊗ Q.obj (P₂.obj (R.obj M))))
    (hpm : (adj.homEquiv _ _).symm pm = δ Q _ _ ≫ adj.counit.app _ ▷ _)
    (b : (a ⊗ P₂.obj (R.obj D)) ⊗ P₂.obj (R.obj M) ⟶
      P₂.obj (R.obj M) ⊗ (a ⊗ P₂.obj (R.obj D))) (hb : b = (β_ _ _).hom)
    (b' : (a' ⊗ P₂'.obj D) ⊗ P₂'.obj M ⟶ P₂'.obj M ⊗ (a' ⊗ P₂'.obj D))
    (hb' : b' = (β_ _ _).hom) (y : a' ⊗ P₂'.obj D ⟶ a' ⊗ P₂'.obj D) (hy : y = 𝟙 _) :
    (b ≫ (α_ _ _ _).inv ≫ (β_ _ a).hom ▷ _ ≫ (α_ _ _ _).hom ≫ a ◁ μ P₂ _ _ ≫
        a ◁ P₂.map (cup ≫ R.map ev)) ≫ Pkω =
      Pk ▷ _ ≫ pm ≫ G.map ((a' ⊗ P₂'.obj D) ◁ t₂ M ≫ (b' ≫ P₂'.obj M ◁ y ≫
        (α_ _ _ _).inv ≫ (β_ _ a').hom ▷ _ ≫ (α_ _ _ _).hom ≫ a' ◁ μ P₂' M D ≫
        a' ◁ P₂'.map ev)) := by
  subst hb hb' hy
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_right_symm, hPkω, hpm]
  have hPk' : Q.map Pk ≫ adj.counit.app _ = δ Q _ _ ≫ t₁ ▷ _ ≫ a' ◁ t₂ D := by
    rw [← hPk, Adjunction.homEquiv_counit]
  have key : Q.map (μ P₂ _ _ ≫ P₂.map (cup ≫ R.map ev)) ≫ t₂ ω =
      δ Q _ _ ≫ (t₂ M ⊗ₘ t₂ D) ≫ μ P₂' M D ≫ P₂'.map ev := by
    rw [P₂.map_comp, ← Category.assoc (μ P₂ _ _), Q.map_comp, Category.assoc, ht₂,
      reassoc_of% hcup]
  have nat := pairingBraid_naturality t₁ (t₂ D) (t₂ M)
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc] at nat
  rw [← whiskerLeft_comp,
    show ∀ {W : 𝒞} (g : P₂.obj (R.obj M) ⊗ P₂.obj (R.obj D) ⟶ W),
      (β_ (a ⊗ P₂.obj (R.obj D)) (P₂.obj (R.obj M))).hom ≫ (α_ _ _ _).inv ≫
        (β_ _ a).hom ▷ _ ≫ (α_ _ _ _).hom ≫ a ◁ g =
      ((β_ (a ⊗ P₂.obj (R.obj D)) (P₂.obj (R.obj M))).hom ≫ (α_ _ _ _).inv ≫
        (β_ _ a).hom ▷ _ ≫ (α_ _ _ _).hom) ≫ a ◁ g from fun _ ↦ by simp only [Category.assoc],
    Q.map_comp, Category.assoc, ← δ_natural_right_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp, key, whiskerLeft_comp, ← whisker_exchange_assoc,
    reassoc_of% (Functor.map_pairingBraid_comp_δ Q hβ)]
  simp only [Category.assoc]
  rw [← δ_natural_left_assoc, ← comp_whiskerRight_assoc, hPk']
  simp only [whiskerLeft_id, Category.id_comp, comp_whiskerRight, Category.assoc, MonoidalCategory.tensorHom_def,
    whiskerLeft_comp]
  rw [reassoc_of% nat]
  simp only [whiskerLeft_comp, Category.assoc]

end Braided

/-- the assembly, abstractly -/
lemma Functor.map_pairing_comp_eq_transport {CQ CP CX CT : Type*} [Category* CQ] [Category* CP]
    [Category* CX] [Category* CT] (P : CP ⥤ CX) (H Hs : CQ ⥤ CP) (G : CQ ⥤ CT) (F : CT ⥤ CX)
    (sq : H ⋙ P ⟶ G ⋙ F) (ι : H ≅ Hs) (TP : CP ⥤ CP ⥤ CP) (TQ : CQ ⥤ CQ ⥤ CQ) (L : CP)
    {L' L'' : CQ} (c : L' ⟶ L'')
    (PF : ∀ W, (TP.obj (H.obj W)).obj L ⟶ H.obj ((TQ.obj W).obj L'))
    (hPF : ∀ {W W' : CQ} (z : W' ⟶ W),
      (TP.map (H.map z)).app L ≫ PF W = PF W' ≫ H.map ((TQ.map z).app L'))
    {V W : CQ} (y : W ⟶ V)
    (pm : (TP.obj (Hs.obj V)).obj L ⟶ Hs.obj ((TQ.obj V).obj L'))
    (hpm : PF V ≫ ι.hom.app _ = (TP.map (ι.hom.app V)).app L ≫ pm)
    {B B' E E₀ : CP} {K : CX} (Pk : B ⟶ Hs.obj V) [IsIso Pk] (χ : B ⟶ B')
    (kP : ∀ {Z : CP}, (Z ⟶ B') → ((TP.obj Z).obj L ⟶ E))
    (hkP : ∀ {Z Z' : CP} (z : Z' ⟶ Z) (x : Z ⟶ B'), kP (z ≫ x) = (TP.map z).app L ≫ kP x)
    (kPE : (TP.obj B).obj L ⟶ E₀) (τ : E₀ ⟶ E) (hB : kP χ = kPE ≫ τ)
    (kA : P.obj E ⟶ K) {Vω : CQ} {M : CT} (Pkω : E₀ ⟶ Hs.obj Vω) (kAT : G.obj Vω ⟶ M)
    (e : F.obj M ⟶ K)
    (kPT : ∀ {Z : CQ}, (Z ⟶ V) → ((TQ.obj Z).obj L'' ⟶ Vω))
    (hkPT : ∀ {Z Z' : CQ} (z : Z' ⟶ Z) (x : Z ⟶ V), kPT (z ≫ x) = (TQ.map z).app L'' ≫ kPT x)
    (hC : P.map τ ≫ kA = P.map (Pkω ≫ ι.inv.app Vω) ≫ sq.app Vω ≫ F.map kAT ≫ e)
    (hD : kPE ≫ Pkω = (TP.map Pk).app L ≫ pm ≫ Hs.map ((TQ.obj V).map c ≫ kPT (𝟙 V))) :
    P.map (kP (Hs.map y ≫ CategoryTheory.inv Pk ≫ χ)) ≫ kA =
      P.map ((TP.map (ι.inv.app W)).app L ≫ PF W) ≫ sq.app _ ≫
        F.map (G.map ((TQ.obj W).map c) ≫ G.map (kPT y) ≫ kAT) ≫ e := by
  have h₁ : kP (Hs.map y ≫ CategoryTheory.inv Pk ≫ χ) =
      (TP.map (Hs.map y ≫ CategoryTheory.inv Pk)).app L ≫ kPE ≫ τ := by
    rw [← Category.assoc, hkP, hB]
  have hpm' : pm = (TP.map (ι.inv.app V)).app L ≫ PF V ≫ ι.hom.app _ := by
    rw [hpm, ← NatTrans.comp_app_assoc, ← TP.map_comp, Iso.inv_hom_id_app, TP.map_id,
      NatTrans.id_app, Category.id_comp]
  have hX : (TP.map (Hs.map y ≫ CategoryTheory.inv Pk)).app L ≫ (TP.map Pk).app L ≫ pm =
      (TP.map (ι.inv.app W)).app L ≫ PF W ≫ H.map ((TQ.map y).app L') ≫ ι.hom.app _ := by
    rw [hpm', ← NatTrans.comp_app_assoc, ← TP.map_comp, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, ← NatTrans.comp_app_assoc, ← TP.map_comp, ι.inv.naturality, TP.map_comp,
      NatTrans.comp_app, Category.assoc, reassoc_of% (hPF y)]
  have hg : H.map ((TQ.map y).app L') ≫ ι.hom.app _ ≫
      Hs.map ((TQ.obj V).map c ≫ kPT (𝟙 V)) ≫ ι.inv.app Vω =
        H.map ((TQ.obj W).map c ≫ kPT y) := by
    rw [← ι.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id, ← H.map_comp,
      ← Category.assoc, ← (TQ.map y).naturality, Category.assoc, ← hkPT, Category.comp_id]
  have hs := sq.naturality ((TQ.obj W).map c ≫ kPT y)
  simp only [Functor.comp_map] at hs
  calc P.map (kP (Hs.map y ≫ CategoryTheory.inv Pk ≫ χ)) ≫ kA
      = P.map ((TP.map (Hs.map y ≫ CategoryTheory.inv Pk)).app L ≫ kPE ≫ Pkω ≫ ι.inv.app Vω) ≫
          sq.app Vω ≫ F.map kAT ≫ e := by
        rw [h₁]
        simp only [P.map_comp, Category.assoc]
        rw [hC]
        simp only [P.map_comp, Category.assoc]
    _ = P.map (((TP.map (ι.inv.app W)).app L ≫ PF W) ≫ H.map ((TQ.obj W).map c ≫ kPT y)) ≫
          sq.app Vω ≫ F.map kAT ≫ e := by
        rw [reassoc_of% hD, reassoc_of% hX, hg, Category.assoc]
    _ = _ := by
        rw [P.map_comp, Category.assoc, reassoc_of% hs]
        simp only [F.map_comp, G.map_comp, Category.assoc]

end CategoryTheory
open Lean Meta Elab Tactic in
/-- debug: print non-proof differences between the type of `h` and the goal. -/
meta partial def dbgDiffs (a b : Expr) (path : List Name)
    (acc : IO.Ref (Array (Expr × Expr × List Name))) : MetaM Unit := do
  if a == b then return
  if !a.hasLooseBVars && !b.hasLooseBVars then
    if (← isProof a) then return
  match a, b with
  | .app _ _, .app _ _ =>
    let fa := a.getAppFn; let fb := b.getAppFn
    if fa == fb && a.getAppNumArgs == b.getAppNumArgs then
      let p := if let .const n _ := fa then n :: path else path
      let saved ← acc.get
      for x in a.getAppArgs, y in b.getAppArgs do dbgDiffs x y p acc
      let new := (← acc.get).extract saved.size (← acc.get).size
      let ok ← new.allM fun (x, y, _) => do
        if x.hasLooseBVars || y.hasLooseBVars then return true
        try isDefEq x y catch _ => return false
      unless ok do acc.set (saved.push (a, b, path))
    else acc.modify (·.push (a, b, path))
  | .lam _ t1 b1 _, .lam _ t2 b2 _ => dbgDiffs t1 t2 path acc; dbgDiffs b1 b2 path acc
  | .mdata _ x, _ => dbgDiffs x b path acc
  | _, .mdata _ y => dbgDiffs a y path acc
  | _, _ => acc.modify (·.push (a, b, path))

open Lean Meta Elab Tactic in
elab "dbg_diffs " h:term : tactic => withMainContext do
  let v ← elabTerm h none
  let H ← instantiateMVars (← inferType v)
  let G ← instantiateMVars (← (← getMainGoal).getType)
  let acc ← IO.mkRef #[]
  dbgDiffs H G [] acc
  for (x, y, p) in ← acc.get do
    logInfo m!"{x}\n=====\n{y}\n@@ {p.take 8}"
  logInfo m!"ndiffs {(← acc.get).size}"
namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

attribute [-instance] ModuleCat.MonoidalCategory.instBraidedCategory



variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))]

namespace CohomologicalCorrespondence


omit [Finite Λ] [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The comonoidal structure of a derived pullback is compatible with the braidings. -/
lemma leftDerivedUpperStar_map_braiding_hom_δ' {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (A B : DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((g)^*[ModuleCat.{u + 1} Λ])).map (β_ A B).hom ≫ δ (L((g)^*[ModuleCat.{u + 1} Λ])) B A =
      δ (L((g)^*[ModuleCat.{u + 1} Λ])) A B ≫ (β_ _ _).hom :=
  leftDerivedUpperStar_map_braiding_hom_δ _ _ A B
section Pairing

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsSeparated a] [LocallyOfFiniteType a]
  [QuasiCompact a] {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The pairing of a composite. -/
lemma kernelPairing_comp
    {Z Z' : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (z : Z' ⟶ Z)
    (y : Z ⟶ externalProduct (ModuleCat.{u + 1} Λ) a a K ((verdierDual Λ a).obj (op K))) :
    kernelPairing a K (z ≫ y) =
      ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map z).app _ ≫ kernelPairing a K y := by
  rw [kernelPairing, kernelPairing, derivedTensorBraidingIso_hom_naturality_left_assoc]
  congr 1
  exact (whiskerLeft_comp_assoc _ _ _ _).trans rfl

end Pairing

section Pushforward

variable {X T : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} {aT : T ⟶ Spec (.of Ω)} [IsSeparated a]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsSeparated aT] [LocallyOfFiniteType aT]
  [QuasiCompact aT] {f : T ⟶ X} [IsProper f] (hf : f ≫ a = aT)
  (M : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)))

/-- The pairing part of the kernel pushforward before the trace:
`(K ⊠ Rf_* 𝔻_T M) ⊗ Lp₂^* K ⟶ Lp₁^* K ⊗ Lp₂^*(K ⊗ Rf_* 𝔻_T M) ⟶ Lp₁^* K ⊗ Lp₂^* Rf_* ω_T`, the
symmetries, the multiplication of `Lp₂^*`, the cup product of `f` and `Rf_*` of the evaluation. -/
noncomputable def kernelPushforwardEvaluation :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj
        (externalProduct (ModuleCat.{u + 1} Λ) a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))))).obj
        ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) ⟶
      (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ⊗
        (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ aT)) :=
  (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) _ _).hom ≫
    (α_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))))).inv ≫
    (β_ ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))).hom ▷
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))) ≫
    (α_ ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))))).hom ≫
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
      μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((verdierDual Λ aT).obj (op M))) ≫
    (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
      (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map
        (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M
            ((verdierDual Λ aT).obj (op M)) ≫
          (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M))

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The evaluation of `Rf_* M` precomposed with `χ_f` is the cup product, the evaluation of `M`
and the trace. -/
lemma whiskerLeft_verdierDualPushforwardMap_comp_verdierDualEvaluation :
    (R((f)_*[ModuleCat.{u + 1} Λ])).obj M ◁ verdierDualPushforwardMap hf M ≫
        verdierDualEvaluation Λ a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) =
      (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)) ≫
        (R((f)_*[ModuleCat.{u + 1} Λ])).map (verdierDualEvaluation Λ aT M)) ≫
        dualizingComplexTrace Λ f a hf :=
  ((derivedTensorHomAdjunction (ModuleCat.{u + 1} Λ) _).homEquiv_counit _ _ _).symm.trans
    ((Equiv.symm_apply_apply _ _).trans (Category.assoc _ _ _).symm)

/-- The pairing of `1 ⊠ χ_f` is the pairing part of the kernel pushforward followed by the
trace `τ_f`. -/
theorem kernelPairing_verdierDualPushforwardMap :
    kernelPairing a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
          ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M))) =
      kernelPushforwardEvaluation (a := a) M ≫
        (L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M) ◁
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexTrace Λ f a hf) :=
    by
  have h := pairing_whiskerLeft_eq (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ]))
    ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (verdierDualPushforwardMap hf M) _ _ _
    (whiskerLeft_verdierDualPushforwardMap_comp_verdierDualEvaluation hf M)
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) _ _).hom
    (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M))) rfl
  unfold kernelPairing kernelEvaluation kernelPushforwardEvaluation
  exact_mod_proofs h


omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- Naturality of `Lh^* Lf'^* Rg_* N ⟶ Le^* N` in `N`. -/
@[reassoc]
lemma tensorBaseChangeCounitApp_naturality {X' S' T' Y' : Scheme.{u}} (h : Y' ⟶ X')
    (e : Y' ⟶ T') (f' : X' ⟶ S') (g : T' ⟶ S') (w : h ≫ f' = e ≫ g)
    {N N' : DerivedCategory (Sheaf T'.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (φ : N ⟶ N') :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map ((L((f')^*[ModuleCat.{u + 1} Λ])).map
        ((R((g)_*[ModuleCat.{u + 1} Λ])).map φ)) ≫
        tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h e f' g w N' =
      tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) h e f' g w N ≫
        (L((e)^*[ModuleCat.{u + 1} Λ])).map φ := by
  have h₁ := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) h f').inv.naturality
    ((R((g)_*[ModuleCat.{u + 1} Λ])).map φ)
  have h₂ := (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) e g (h ≫ f') w).hom.naturality
    ((R((g)_*[ModuleCat.{u + 1} Λ])).map φ)
  have h₃ := (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g).counit.naturality φ
  simp only [Functor.comp_map, Functor.id_map] at h₁ h₂ h₃
  rw [tensorBaseChangeCounitApp, tensorBaseChangeCounitApp, reassoc_of% h₁, reassoc_of% h₂,
    ← Functor.map_comp, h₃, Functor.map_comp]
  simp only [Category.assoc]

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
/-- The base change morphism of the second factor is compatible with the cup product of `f`. -/
lemma map_μ_comp_map_cupProduct_comp_tensorBaseChangeCounitApp
    (N N' : DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (L((prodMap a aT hf)^*[ModuleCat.{u + 1} Λ])).map
        (μ (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])) ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N)
          ((R((f)_*[ModuleCat.{u + 1} Λ])).obj N') ≫
          (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map
            (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f N N')) ≫
        tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
          (pullback.snd a a) f (prodMap_snd hf) (N ⊗ N') =
      δ (L((prodMap a aT hf)^*[ModuleCat.{u + 1} Λ])) _ _ ≫
        (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
          (pullback.snd a a) f (prodMap_snd hf) N ⊗ₘ
          tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
            (pullback.snd a a) f (prodMap_snd hf) N') ≫
        μ (L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])) N N' :=
  Functor.map_μ_comp_map_cup_comp_baseChange _ _ _ _ _
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f)
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd a a))
    (leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.snd aT aT) f _ (prodMap_snd hf))
    (fun X Y ↦ leftDerivedUpperStarTensorComparison_comp (ModuleCat.{u + 1} Λ) _ _ _ rfl X Y)
    (fun X Y ↦ leftDerivedUpperStarTensorComparison_comp (ModuleCat.{u + 1} Λ) _ _ _
      (prodMap_snd hf) X Y) _
    (Adjunction.map_rightAdjointCupProduct_comp_counit _ _ N N')

/-- **The evaluation part**: the pairing part of the kernel pushforward followed by the Künneth
map `Π_f` is `Π_f ⊗ 1`, the projection map of `Rq_*` and `Rq_*` of the base change morphism and
the pairing of `M`. -/
theorem kernelPushforwardEvaluation_comp_prodMapKunnethMap :
    kernelPushforwardEvaluation (a := a) M ≫ prodMapKunnethMap hf M (dualizingComplex Λ aT) =
      ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
          (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M)))).app _ ≫
        ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app
          _).app _ ≫
        (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map
          (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).obj _).map
              (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf)
                (pullback.snd aT aT) (pullback.snd a a) f (prodMap_snd hf) M) ≫
            kernelPairing aT M (𝟙 _)) := by
  have h := Adjunction.evaluation_comp_kunneth (L((prodMap a aT hf)^*[ModuleCat.{u + 1} Λ]))
    (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) (prodMap a aT hf))
    (L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ]))
    (L((pullback.snd aT aT)^*[ModuleCat.{u + 1} Λ])) (R((f)_*[ModuleCat.{u + 1} Λ]))
    (leftDerivedUpperStar_map_braiding_hom_δ' (prodMap a aT hf))
    (verdierDualEvaluation Λ aT M)
    ((L((pullback.fst a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    ((L((pullback.fst aT aT)^*[ModuleCat.{u + 1} Λ])).obj M)
    (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.fst aT aT)
      (pullback.fst a a) f (prodMap_fst hf) M)
    (fun N ↦ tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf)
      (pullback.snd aT aT) (pullback.snd a a) f (prodMap_snd hf) N)
    (tensorBaseChangeCounitApp_naturality _ _ _ _ _ _)
    (rightDerivedLowerStarCupProduct (ModuleCat.{u + 1} Λ) f M ((verdierDual Λ aT).obj (op M)))
    (map_μ_comp_map_cupProduct_comp_tensorBaseChangeCounitApp hf M _)
    (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M)))
    (homEquiv_symm_kunnethMapOfSquares _ _ _ _ _ _ _ _ _ _ _ _)
    (prodMapKunnethMap hf M (dualizingComplex Λ aT))
    (homEquiv_symm_kunnethMapOfSquares _ _ _ _ _ _ _ _ _ _ _ _)
    (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app _).app _)
    (homEquiv_symm_rightDerivedLowerStarProjectionMap _ _ _ _)
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback a a) _ _).hom rfl
    (derivedTensorBraidingIso (ModuleCat.{u + 1} Λ) (pullback aT aT) _ _).hom rfl
    (𝟙 (externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M)))) rfl
  unfold kernelPushforwardEvaluation kernelPairing kernelEvaluation
  sorry



omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
lemma testO1 (V : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (derivedTensorRightDerivedLowerShriek (ModuleCat.{u + 1} Λ) (HasCompactification.compactification (prodMap a aT hf))).obj V =
      (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj ((R(prodMap a aT hf)_![ModuleCat.{u + 1} Λ]).obj V) := rfl

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
lemma testO2 (V : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (L : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((rightDerivedLowerShriekDerivedTensorLeftDerivedUpperStar (ModuleCat.{u + 1} Λ)
          (HasCompactification.compactification (prodMap a aT hf))).obj V).obj L =
      (R(prodMap a aT hf)_![ModuleCat.{u + 1} Λ]).obj (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).obj V).obj ((L((prodMap a aT hf)^*[ModuleCat.{u + 1} Λ])).obj L)) := rfl

omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
lemma testL2 (V : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (L : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (projectionIsoApp Λ (prodMap a aT hf) V L).hom ≫
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
        (prodMap a aT hf)).hom.app _ =
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
      ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ)
        (prodMap a aT hf)).hom.app V)).app L ≫
      ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app V).app L :=
  by
  rw [projectionIsoApp_hom]
  cast_proofs
    projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (prodMap a aT hf) V L
omit [HasInvertibleExponent Λ (Spec (.of Ω))] in
lemma testPF {V V' : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (z : V' ⟶ V)
    (L : DerivedCategory (Sheaf (pullback a a).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).map
        ((R(prodMap a aT hf)_![ModuleCat.{u + 1} Λ]).map z)).app L ≫
      (projectionIsoApp Λ (prodMap a aT hf) V L).hom =
    (projectionIsoApp Λ (prodMap a aT hf) V' L).hom ≫
      (R(prodMap a aT hf)_![ModuleCat.{u + 1} Λ]).map
        (((-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ]).map z).app
          ((L((prodMap a aT hf)^*[ModuleCat.{u + 1} Λ])).obj L)) := by
  rw [projectionIsoApp_hom, projectionIsoApp_hom]
  cast_proofs (NatTrans.naturality_app (projectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)) L z)

variable [HasCompactification (pullback.fst aT aT ≫ f)] [QuasiCompact (pullback.fst aT aT ≫ f)]

/-- **The test map of the kernel pushforward**. -/
theorem kernelTest_map_comp_kernelPushforward'
    {W : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : W ⟶ externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M))) :
    kernelTest a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        ((R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map y ≫ kernelPushforward hf M) =
      kernelTransport hf M (kernelTest aT M y) := by
  have h := Functor.map_pairing_comp_eq_transport (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ])
    (R(prodMap a aT hf)_![ModuleCat.{u + 1} Λ]) (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ]))
    (R(pullback.fst aT aT)_![ModuleCat.{u + 1} Λ]) (R(f)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekSquareIso Λ (prodMap_fst hf)).hom
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (prodMap a aT hf))
    (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ])
    ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
      (pullback.snd a a) f (prodMap_snd hf) M)
    (fun W ↦ (projectionIsoApp Λ (prodMap a aT hf) W _).hom)
    (fun z ↦ testPF hf z _) y
    (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app _).app _)
    (testL2 hf _ _)
    (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M)))
    (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M)))
    (kernelPairing a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) (fun z x ↦ kernelPairing_comp z x)
    (kernelPushforwardEvaluation M) _ (kernelPairing_verdierDualPushforwardMap hf M)
    (kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (prodMapKunnethMap hf M (dualizingComplex Λ aT))
    (kunnethAdjoint aT aT M)
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M)
    (kernelPairing aT M) (fun z x ↦ kernelPairing_comp z x) (map_trace_comp_kunnethAdjoint hf M)
    (kernelPushforwardEvaluation_comp_prodMapKunnethMap hf M)
  rw [kernelTest_eq_kernelPairing, kernelTest_eq_kernelPairing]
  unfold kernelTransport kernelPushforward
  sorry
/-- **The test map of the kernel pushforward**. -/
theorem kmain5
    {W : DerivedCategory (Sheaf (pullback aT aT).smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (y : W ⟶ externalProduct (ModuleCat.{u + 1} Λ) aT aT M ((verdierDual Λ aT).obj (op M))) :
    kernelTest a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)
        ((R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ])).map y ≫ kernelPushforward hf M) =
      kernelTransport hf M (kernelTest aT M y) := by
  have h := Functor.map_pairing_comp_eq_transport (R(pullback.fst a a)_![ModuleCat.{u + 1} Λ])
    (R(prodMap a aT hf)_![ModuleCat.{u + 1} Λ]) (R((prodMap a aT hf)_*[ModuleCat.{u + 1} Λ]))
    (R(pullback.fst aT aT)_![ModuleCat.{u + 1} Λ]) (R(f)_![ModuleCat.{u + 1} Λ])
    (rightDerivedLowerShriekSquareIso Λ (prodMap_fst hf)).hom
    (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) (prodMap a aT hf))
    (-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]) (-⊗ᴸ-(pullback aT aT)[ModuleCat.{u + 1} Λ])
    ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).obj ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (tensorBaseChangeCounitApp (ModuleCat.{u + 1} Λ) (prodMap a aT hf) (pullback.snd aT aT)
      (pullback.snd a a) f (prodMap_snd hf) M)
    (fun W ↦ (projectionIsoApp Λ (prodMap a aT hf) W _).hom)
    (fun z ↦ testPF hf z _) y
    (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) (prodMap a aT hf)).app _).app _)
    (testL2 hf _ _)
    (prodMapKunnethMap hf M ((verdierDual Λ aT).obj (op M)))
    (((-⊗ᴸ-(pullback a a)[ModuleCat.{u + 1} Λ]).obj _).map
      ((L((pullback.snd a a)^*[ModuleCat.{u + 1} Λ])).map (verdierDualPushforwardMap hf M)))
    (kernelPairing a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M)) (fun z x ↦ kernelPairing_comp z x)
    (kernelPushforwardEvaluation M) _ (kernelPairing_verdierDualPushforwardMap hf M)
    (kunnethAdjoint a a ((R((f)_*[ModuleCat.{u + 1} Λ])).obj M))
    (prodMapKunnethMap hf M (dualizingComplex Λ aT))
    (kunnethAdjoint aT aT M)
    ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f).hom.app M)
    (kernelPairing aT M) (fun z x ↦ kernelPairing_comp z x) (map_trace_comp_kunnethAdjoint hf M)
    (kernelPushforwardEvaluation_comp_prodMapKunnethMap hf M)
  rw [kernelTest_eq_kernelPairing, kernelTest_eq_kernelPairing]
  unfold kernelTransport kernelPushforward
  sorry
end Pushforward

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
