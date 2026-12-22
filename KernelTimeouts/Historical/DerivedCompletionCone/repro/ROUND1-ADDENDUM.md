# Round 1 addendum: why the direct construction was cheap, and the inline version

`ROUND1.md` found 56/61 HB for the fixed-receiver, different-source pair, close to the endpoint cost, and saw the 1,102 HB of the exposed constructors only in a separate probe. The cause is how the field is implemented:

- In `round1/Round1.lean`, `paEval := ⟨pointwise⟩`. `PA.homGroup` is a structure projection, so both sides unfold to `pointwise X Y`. `pointwise` is an ordinary `def`. With the same regular head on both sides, the kernel can compare the arguments and close. The group laws are not visited.
- In `round1/Round1Inline.lean` the field body is an inline structure literal: `homGroup X Y := { zero := …, add := …, zero_add := …, add_assoc := … }`. Nothing else changes. Unfolding now exposes `G.mk` on both sides.

Isolated `Kernel.isDefEq` probes, stock Lean 4.33.1, inclusive heartbeats, fixed receiver and target, different source:

| Pair | field is `pointwise` | field is inline |
| --- | ---: | ---: |
| `groupA` / `groupB` (same endpoint head, different proofs) | 56 | 1,205 |
| `alternateA` / `alternateB` (different endpoint heads) | 61 | 1,218 |

For comparison, `ROUND1.md` gives 47/15 HB for the endpoint pairs and 19/24 HB for the Hom types.

The closing rule in the `pointwise` case is inferred from the kernel's lazy-delta rule for equal regular heads and from the cost change. It has not been confirmed with the observer in this addendum.

`Round1Inline.lean` imports only `Init`, is accepted by the stock kernel, has no `sorry` or custom axiom, and depends only on `Quot.sound` (through function extensionality). The proof discrepancy is still hand-made.
