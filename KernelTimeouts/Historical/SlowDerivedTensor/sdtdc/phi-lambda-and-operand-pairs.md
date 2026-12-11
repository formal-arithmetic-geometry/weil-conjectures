# Phi exact lambda and map operands

Evidence: direct Tensor-root calls 894923–1174654 and lossless `exact/pair-894923.txt.zst`, `exact/pair-894930.txt.zst`. Side-indexed aliases are defined in the context, G and J ledgers.

The enclosing lift takes `α_i = (KX_i.as ⟶ KY_i.as)` in the prequotient category C_i, relation `HomRel.CompClosure r_i`, and codomain β_i. Its exact φ argument is a lambda, not the K morphism `Kf`:

```lean
φ_i := fun (f_i : KX_i.as ⟶ KY_i.as) =>
  @Functor.map C_i catC_i (K_i ⥤ K_i) catFunctorKK_i
    G_i KX_i.as KY_i.as f_i
  : (KX_i.as ⟶ KY_i.as) → β_i
```

The raw lambda hashes are 2138485525/3184413570. Its binder-domain pair at 894924 costs 1 call; the opened body at 894925 costs 279730. The `G.map f_i` surface body expands through `Quotient.natTransLift` and `Functor.whiskerRight` to the selected `Functor.map` pair at 894930:

```lean
@Functor.map C_L catC_L (C_L ⥤ C_L) catFunctorCC_L
  J_L KX_L.as KY_L.as f_L
@Functor.map C_R catC_R (C_R ⥤ C_R) catFunctorCC_R
  J_R KX_R.as KY_R.as f_R
```

The result types of this inner pair are `J_i.obj KX_i.as ⟶ J_i.obj KY_i.as` in `C_i ⥤ C_i`; the outer G.map then quotients the components to a NatTrans in `K_i ⥤ K_i`. The raw inner map hashes are 3921652017/953441587. All eight actual arguments, including the exact J Expr at argument 4, are in `exact/pair-894930.txt.zst`; `catFunctorCC_i` is its raw argument 3. The endpoint arguments are the same `KX.as`, `KY.as` wrappers as β/h, and f_i is a separately opened local. This `Functor.whiskerRight` path is distinct from the K-side `MonoidalCategoryStruct.whiskerRight` field that surrounds the original A root.

At call 894930 the first WHNF leaves both `Functor.map` operands intact; projection WHNF turns their `Functor.proj` operands into `NatTrans.mk` (raw hashes 525802104/16727850), followed by same-head application comparison. Its dominant children are component function 56095 calls and naturality proof proposition 223574 calls. The latter uses proof irrelevance; the proof terms themselves are not compared. Exact costs are in `phi-cost-frontier.tsv`.
