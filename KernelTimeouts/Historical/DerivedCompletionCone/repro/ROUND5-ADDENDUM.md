# Round 5 addendum: the direct `(transform U).obj` edge and the P1/P3 matrix

The main report left two items open. Both are closed by [`round5/Connected.lean`](round5/Connected.lean), which is `Smallest.lean` with two changes. It imports only `Init`, stock Lean 4.33.1 accepts it, and it has no `sorry` or custom axiom. Its declarations depend on the standard axioms `Quot.sound` and `Classical.choice`.

## Change 1: `transform` does not compute

In `Smallest.lean`, `transform U` unfolds to a constructor. The kernel can then project `.obj` out of it and never compares the two `U`s as a whole, so the report needed the helper `selectObj`. In the DCC case the corresponding `Functor.totalLeftDerived` is a right Kan extension, defined as the `.left` of a chosen terminal object, so its `.obj` projection is stuck. The model now does the same and drops `selectObj`:

```lean
noncomputable def transform [ZM] [TS] (v : UF) : UF :=
  Classical.choice ⟨v⟩
```

Final-conversion probes of `slow` with only this part varied (one natural proof difference, no tensor). HB are inclusive, fresh checker, stock kernel:

| `transform` | slow | fast |
| --- | ---: | ---: |
| rebuilds the record from `v.obj` and `v.map` | 542 | 81 |
| `selectObj` inside (main report) | 2,357 | 81 |
| `Classical.choice` | 2,384 | 81 |

## Change 2: a tensor that keeps its own proof

The endpoints are now `K.X i ⊗ L.X i`, with `⊗` coming from an instance `TS` that depends on a second class `Good2`. `tensor` is opaque through `Classical.choice`, so its proof argument is not erased. The value-side abstraction produces both differences: `slow._proof_1 : Good …` in the instance behind `CH.X`, and `slow._proof_2 : Good2 …` in the tensor.

Aligning means replacing the auxiliary theorem in the inferred type by its own value, which is the proof term kept in the declared type. The two sides are then compared again:

| Aligned proofs | slow (`abbrev` head) | fast (`def` head) |
| --- | ---: | ---: |
| none | 2,612 | 95 |
| P1 only | 2,302 | 69 |
| P3 only | 2,587 | 82 |
| both | 11 | 11 |

With both aligned the two types are structurally equal. The first probe in a process can read about 70 HB higher than a later one. The probe is [`harness/ProbeConnected.lean`](harness/ProbeConnected.lean).

## Route

Declaration check of `slow` in the observer build, inclusive observer HB (a different unit from the stock probes above):

```text
Tag                       1249
 leftAP                   1221   abbrev, unfolded on both sides
  MC.tensorObj            1196
   UF.obj                 1154
    UF.proj               1101   projection of transform, stuck
     U                    1085   the whole input functor
      InnerF.map           978
       Frag.mk             935
        G.zero             688
         PA.proj           659
          G.mk             633   group structure on Hom (K.X 0 ⊗ L.X 0) (K.X 1 ⊗ L.X 1)
           law statements
```

For `fast`, the kernel compares the arguments of `leftDP` and stops at `slow._proof_1 | instGood` and `slow._proof_2 | instGood2`. So the fast version contains the same two proof differences.

## Limits

- This shows that the mechanism can occur in a small self-contained file. It does not prove anything further about the original DCC declaration.
- The absolute cost is small: about 2,600 HB, well under a millisecond. The group has only two laws, and there is one level of nesting.
- The quotient step (`Quot.lift`), a warm-cache control, and a transported second group level inside this connected example were not tested.

## Commands

From the `repro` directory:

```sh
(cd round5 && LEAN_NUM_THREADS=1 elan run leanprover/lean4:v4.33.1 lean -o Connected.olean Connected.lean)
(cd harness && LEAN_PATH=../round5 LEAN_NUM_THREADS=1 elan run leanprover/lean4:v4.33.1 lean ProbeConnected.lean)
```
