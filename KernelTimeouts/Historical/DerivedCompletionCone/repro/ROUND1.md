# Round 1: isolated homGroup comparison

## Scope and trust

`round1/Round1.lean` imports only `Init`. The stock Lean 4.33.1 kernel accepts every definition with `LEAN_NUM_THREADS=1` and `maxHeartbeats=0`. There are no `sorry`, custom axioms, unchecked declarations or shortcut instances. `#print axioms` reports only Lean's standard `Quot.sound`, used by function extensionality. The separate `harness/Probe1.lean` imports `Lean` for diagnostic calls and is not part of the demonstration.

Build and probe from the `repro` directory:

```sh
LEAN_NUM_THREADS=1 timeout 3600 elan run leanprover/lean4:v4.33.1 lean -o round1/Round1.olean round1/Round1.lean
LEAN_PATH=round1 LEAN_NUM_THREADS=1 timeout 3600 elan run leanprover/lean4:v4.33.1 lean harness/Probe1.lean
```

The readable pair in cell C is

```lean
PA.homGroup paEval (endpointAltA proofA natSH) natSH
PA.homGroup paEval (endpointAltB proofB natSH) natSH
```

The receiver `paEval` and target `natSH` are identical. The two source endpoints are structurally different and definitionally equal. This is a deliberately constructed discrepancy, not proof abstraction. Both operands and their types are accepted by the kernel. `G` has zero, add, left identity and associativity; `Hom` wraps a function. The first direct variant used the same `endpoint` head with distinct proof applications. The second uses different `endpointAltA/B` heads. This latter variant is the small separation.

## Stock kernel probe measurements

Each row is one isolated `Kernel.isDefEq` call with a fresh checker, measured using `IO.getNumHeartbeats` around the forced result. HB below are **inclusive probe costs**, not declaration-check costs. The nanoseconds in `logs/probe1.stock.out` are elapsed probe times and are not elaboration times. One run gave:

| Cell or control | Direct HB | Alternate HB |
| --- | ---: | ---: |
| A, same receiver and endpoints | 1 | 1 |
| B, different receiver, same endpoints | 49 | 49 |
| C, fixed receiver, different source | 56 | 61 |
| C, fixed receiver, different target | 56 | 61 |
| D, receiver and source different | 67 | 72 |
| Endpoint pair | 47 | 15 |
| Hom type pair | 19 | 24 |
| Left/left and right/right | 1 each | 1 each |
| Repeat of C in a fresh checker | 56 | 61 |

The same-checker warm control is **not measured**: the stock `Kernel.isDefEq` API constructs a new checker per call. Repeating the call therefore costs the same HB. Treating this as a cache-warm result would be wrong. No declaration kernel-check HB is quoted in this round. `lean --profile` reports elaboration and type checking separately, but those totals are not the isolated comparison.

Exposing both direct groups to WHNF and comparing the two `G.mk` expressions costs 1,102 inclusive HB. Separately comparing constructor arguments costs 19 HB for the implicit carrier type, 40 for zero, 186 for add, 268 for `zero_add`, and 702 for `add_assoc`. These isolated field costs do not sum to the whole comparison because checks and caches are scoped differently. The associativity field is the largest isolated contributor. The live 56/61-HB application comparisons close before these law comparisons. The observer reports 7 recursive calls for the direct fixed-receiver C pair and 77 for its exposed constructor, corroborating that distinction; these are observer call counts, not stock HB.

## Answer and next decision

The fixed receiver and alternate endpoint heads produce a small clean 61-versus-15/24 HB separation. The first same-head variant is a negative result for reaching the expensive laws: its group comparison is only 9 HB above the endpoint comparison. Neither variant demonstrates a law comparison on the live route. The discrepancy is hand-made calibration.

Question for Nailin: should the direct pointwise construction be retained, or should the next experiment transport the group structure through `Hom.toFun` to make the law types depend more strongly on the endpoints? I choose the transported variant for the next inner-group test, while keeping this direct variant as the Round 1 control. Round 2 will first test the abbreviation and projection boundary as planned.
