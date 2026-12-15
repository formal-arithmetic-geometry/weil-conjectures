# Original left and right `Quot.lift` applications

Direct original-root evidence: root 1843, event 1766461, parent 1766460, original left/right hashes 3888815401 / 376737893. Local context is the original 12 FVars; `X`, `Y`, and `f` are `_kernel_fresh.79986`, `.79987`, and `.79988`. Measurement: same-root inclusive 198901466 Kernel HB. The complete original applications, not reconstructed notation, are serialized as `LEFT` and `RIGHT` in archive `gate0-lift-exact.txt.zst`. The complete stream has end markers, and its application/argument SHA256 values are in `lift-expression-block-index.tsv`.

Both application heads are `Quot.lift` with universe list `[succ (succ u), succ (succ (succ u))]`. Their exact six argument hashes are:

| Index | Role | Left head/hash | Right head/hash |
| --- | --- | --- | --- |
| 0 | carrier α | `Quiver.Hom` 2588955071 | `Quiver.Hom` 2876154916 |
| 1 | relation r | `HomRel.CompClosure` 4130540932 | `HomRel.CompClosure` 3707641319 |
| 2 | codomain β | `Quiver.Hom` 4193529003 | `Quiver.Hom` 153009073 |
| 3 | function φ | lambda 3463894679 | lambda 1207182482 |
| 4 | compatibility h | `Quotient.lift._proof_1` 1278249463 | `Quotient.lift._proof_1` 88440472 |
| 5 | quotient input q | `Prod.fst` 65042416 | `Prod.fst` 3696737451 |

Readable bounded shape, cross-checked against the original argument hashes:

```lean
@Quot.lift α_L r_L β_L φ_L h_L (f.1) : β_L
@Quot.lift α_R r_R β_R φ_R h_R (f.1) : β_R
```

**Unknown in the display:** interiors of the six named arguments and the side-specific category/instance terms. They are present in the complete `Lean.Expr` serialization; the displayed notation is an index to those exact captures, not the authority for their types. The quotient input is the first projection of the original pair arrow `f`, so this lift constructs `(F_i.map f.1).app X.2` on the first-variable route.
