# h exact propositions and operands

Evidence: direct Tensor-root calls 1174655–1734060 and lossless `exact/pair-1174655.txt.zst`, `exact/pair-1174656.txt.zst`, `exact/pair-1174671.txt.zst`, `exact/pair-1454366.txt.zst`. Side-indexed category, G, β and endpoint aliases are defined in the preceding ledgers. `H_i := HomRel.CompClosure r_i`, a relation on `C_i` morphisms.

The `h_i` proof at call 1174655 has the following full instantiated proposition type, hashes 4134698186/169517211:

```lean
P_i := ∀ (a_i b_i : KX_i.as ⟶ KY_i.as),
  H_i a_i b_i →
  (@Functor.map C_i catC_i (K_i ⥤ K_i) catFunctorKK_i
      G_i KX_i.as KY_i.as a_i) =
    (@Functor.map C_i catC_i (K_i ⥤ K_i) catFunctorKK_i
      G_i KX_i.as KY_i.as b_i)
```

The equality carrier is exactly the side's β Expr at call 45, hashes 4192850232/1577699198. Its comparison at call 1174670 costs one call because β has already been compared in the Tensor root; the h proof bodies are skipped by proof irrelevance, while their proposition types are compared. `a_i` and `b_i` are the two independently opened C morphisms in the relation premise. They are not the original K morphism `Kf` nor the φ binder `f_i`.

The two displayed `Functor.map` applications are the exact mathematical operands at calls 1174671 and 1454366, with raw hashes 216801848/2873031702 and 4049489180/343334802. Each has result type `G_i.obj KX_i.as ⟶ G_i.obj KY_i.as` in `K_i ⥤ K_i`, namely the β_i NatTrans carrier. Both applications include raw source category C_i, category instance, target functor category, instance, G_i and the same endpoint objects, then `a_i` or `b_i`. Their raw instances/providers differ by side as recorded in `instance-lineage.tsv`.

Disjoint proposition partition: binder domains 1+1 calls, relation premise 9, Eq body 559393; inside Eq, carrier 1 and the two map operands 279695 each, with one own/head call. The first map reduces to an inner map and then a `NatTrans.mk`: component function 56095 calls, naturality proof proposition 223574; the second is the same structural field pattern with distinct morphism argument and separately measured time. Exact costs and charges are in `h-cost-frontier.tsv`.
