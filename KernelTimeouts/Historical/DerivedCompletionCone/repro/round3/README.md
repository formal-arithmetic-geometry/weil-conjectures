# Round 3: natural proof abstraction and projected endpoints

`Round3.lean` imports only `Init`, is accepted by stock Lean 4.33.1, and its main declarations have no axioms according to `#print axioms`. The source uses identical expressions in each declaration's type and value. Ordinary instance synthesis supplies `instGoodBase (Envelope Nat)`, whose compound argument makes the proof nontrivial to Lean's `abstractNestedProofs` pass.

The observer records the same `instGoodBase (Envelope Nat)` application on both sides before abstraction. After the pass, the declared type is unchanged and the value uses `naturalAP._proof_1` under `instMCNat`. The stock kernel accepts the result. In `projected`, the same proof appears under `instPA` and `instZM` in the implicit argument of `CH.X` applied to the variable `K`; it cannot be erased by reducing the projection. The value binder domain also changes, and the kernel compares the binder domains before the `Tag` index. The observer records 39 inclusive HB on that binder-domain child and 18 on the later `CH.X` child. This is natural proof abstraction, not hand-selected proof syntax.

`projectedTensor` adds an independently synthesized `GoodTensor` proof. After abstraction, its value contains the reused P1 auxiliary in `CH.X` and `projectedTensor._proof_1` in the `Tensor.obj` receiver. The declared type retains both original applications. `Tensor.obj` itself returns its source object; that projection erases the P3 difference before an expensive group is reached. This is a negative propagation result, not a P3 version of the Round 4 cost.

| Stock isolated final conversion | HB, inclusive |
| --- | ---: |
| Natural AP / DP | 341 / 47 |
| `CH.X` projection | 80 |
| Tensor with both synthesized proof sources | 131 |
| P1-only source variant (`Tensor` local) | 147 |
| P3-only source variant (`ZM` local) | 94 |
| Both local, structurally aligned | 12 |

The P1-only and P3-only rows introduce different local binders. They verify the separate synthesis paths but are **not** a fixed-operand causal decomposition; their costs must not be subtracted from the both-different row. The stock probe calls `Kernel.check` first, then uses a fresh `Kernel.isDefEq` for the final conversion. The actual declaration comparison in the observer follows the same terms, but its HB accounting and cache state differ.

Question for Nailin: should P3 be kept in a data-valued tensor result rather than the current source projection? I choose to keep this failed P3 projection as the control and continue with P1 alone for the inner group, where the endpoint dependency is already verified.
