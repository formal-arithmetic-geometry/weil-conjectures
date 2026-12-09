# Six-argument `Quot.lift` boundary

**Direct root evidence.** Original M0 root 557 reaches the exact six-argument
`Quot.lift` pair at call 224451 (hashes 2063066496/358973348). Its six
argument event intervals plus two framework calls partition all 1,733,993
recursive calls. The comparison/reduction totals are 22,257.141/7,252.831 ms
in the prior unselected complete trace. See `quotlift-root-argument-partition.tsv`.

| Rank | Expr index | Role | Root calls | Root comparison ms | Child replay calls |
| ---: | ---: | --- | ---: | ---: | ---: |
| 1 | 2 | codomain `Quiver.Hom` | 894,836 | 11,678.304 | 894,900 |
| 2 | 4 | quotient compatibility proof type | 559,406 | 7,023.188 | 1,454,348 |
| 3 | 3 | lift lambda | 279,732 | 3,555.460 | 1,174,593 |
| 4 | 0 | prequotient carrier | 9 | 0.059 | 15 |
| 5 | 1 | closure relation | 7 | 0.046 | 28 |
| 6 | 5 | quotient input | 1 | 0.022 | 1 |

**Direct child replay.** Each exact argument pair was replayed in a separate
Lean process with the saved 15-declaration local context, fresh checker, and
recorded process-local FVar names. All six return true. The replay times are
counter-mode exclusive timings and are not additive to the root trace.

**Direct root evidence.** Argument 2's `Quiver.Hom` pair is also the separately
inferred type pair of the complete `Quot.lift` operands; that type probe is
outside this partition. Its immediate root child is `NatTrans`, whose two
`Functor.obj` branches cost 447,413 and 447,399 calls. Argument 4 selects
proof irrelevance and compares proposition types, skipping proof bodies.
Argument 3 opens the lambda and reaches a `Functor.map` body. Argument 5 is
structurally equal despite different pointers. Exact Exprs, types, and FVar
dependencies are keyed in `quotlift-argument-pairs.tsv` and retained in the
checksummed external capture.

**Inference.** Argument 2 is the first later deep-dive target by same-root
cost. The fresh replay inflates arguments 3 and 4 relative to the root charge;
the exact cache and dependent-context cause of each extra call remains
**Unknown**. Actual DAG sizes and independent inferred-type DefEq results
are also **Unknown**; the size ledger counts printed Expr constructors.
