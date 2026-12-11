# Exact J pair

Evidence: direct Tensor-root raw Expr capture at call 894930 and pinned declaration signature/source. Each side has this **21-argument** raw application, hashes 3843517785/547181672:

```lean
J_i := @Functor.map₂HomologicalComplex
  S_i S_i S_i catS_i catS_i catS_i zeroS_i zeroS_i preaddS_i
  (curriedTensor S_i) preserveOuter_i preserveInner_i
  Int Int Int c_i c_i c_i decEqInt totalShape_i hasMap_i
  : C_i ⥤ C_i ⥤ C_i
```

Every token in the application is defined by the raw argument position below, with the source declaration giving its dependent type. This is a lossless alias ledger: the complete serialized arguments and type are in `exact/pair-894930.txt.zst`, at argument 4 of the captured `Functor.map` pair.

| Raw indices | Meaning and observed L/R |
|---|---|
| 0–2 | `S_i`, all `Sheaf`, structurally equal across sides, hash 1409185744 |
| 3–5 | `catS_i`, `FullSubcategory.category`, structurally equal, hash 2726639634 |
| 6–7 | `zeroS_i`, `Preadditive.preadditiveHasZeroMorphisms`, equal, hash 2082588331 |
| 8 | `preaddS_i`, `Abelian.toPreadditive`, equal, hash 716401970 |
| 9 | `curriedTensor S_i : S_i ⥤ S_i ⥤ S_i`, equal, hash 1893679791 |
| 10 | `preserveOuter_i : (curriedTensor S_i).PreservesZeroMorphisms`, generated `bifunctorMapHomotopyCategory._proof_3`, hashes 338853285/375410590 |
| 11 | `preserveInner_i : ∀ X, ((curriedTensor S_i).obj X).PreservesZeroMorphisms`, generated `_proof_4`, hashes 493180060/581664817 |
| 12–14 | `Int`, equal, hash 630578061 |
| 15–17 | `c_i = ComplexShape.up Int`, hashes 3559701744/4235961585 |
| 18 | `Int.instDecidableEq`, equal, hash 3528004410 |
| 19 | `totalShape_i : TotalComplexShape c_i c_i c_i`, `ComplexShape.instTotalComplexShape`, hashes 3420457899/2164613098 |
| 20 | `hasMap_i : ∀ K₁ K₂ : C_i, K₁.HasMapBifunctor K₂ (curriedTensor S_i) c_i`, L raw lambda / R shortcut `_proof_12`, hashes 4104279734/3816396681 |

The actual source definition sends `K₁ : C_i` to the functor sending `K₂ : C_i` to `mapBifunctor K₁ K₂ (curriedTensor S_i) c_i`, and sends `f : K₁ ⟶ K₁'` to the natural transformation with component `mapBifunctorMap f (𝟙 K₂) ...`. Thus J is the induced bifunctor on homological complexes **before** quotient; the curried sheaf Tensor is its input. The G construction uses `q_i` to postcompose J and then lifts both C arguments through homotopy quotients. This is exact construction ancestry and direct raw subexpression containment, not raw G=J identity.

At call 894930, the full operands are `J_L.map f_L` and `J_R.map f_R`, with object endpoints `KX_L.as, KY_L.as` and `KX_R.as, KY_R.as`. The opened `f_i : KX_i.as ⟶ KY_i.as` is the lambda binder, not the original K morphism.
