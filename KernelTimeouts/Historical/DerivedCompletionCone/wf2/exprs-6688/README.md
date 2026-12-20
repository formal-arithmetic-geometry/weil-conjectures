# Requested expressions (Zulip #6688)

Complete expressions from the wf2 capture, with left and right in separate files:

| File | Expression | Left hash | Right hash | Source |
|---|---|---:|---:|---|
| `field-*` | the concrete value of `MonoidalCategoryStruct` field 2 (`.2`), selected at call 1766346 | 138028473 (flow 15) | 744294511 (flow 29) | Run B replay, FIELD block |
| `bmap-*` | `B.map f.1`, the major of the `NatTrans` field-0 projection at call 1766460 | 1882495777 | 2996650501 | Run A lazy projection, BEFORE block |
| `lambda-*` | the lifting lambda, argument 3 of `Quot.lift` at call 1766461 | 3463894679 | 1207182482 | Run A lift arguments, ARG block |

- `*.raw.expr.zst` is the lossless `Lean.Expr` repr, compressed with zstd.
- `*.abbr.txt` is the full readable rendering. Its first lines define abbreviations (`H`, `instH`, `Sh`, `Mod`, `upZ`), each replaced verbatim wherever it occurs.
- `#n` denotes de Bruijn indices.
- The free variables are the local context of the consumer: `x20079 = C`, `x20080` and `x20081` are the category and essentially-small instances, `x20082 = J`, `x20083 = R`, and `x20084` is the `CommRing R` instance.
- The left and right differ inside `H` in the `sheafIsAbelian` argument: `HistoricalR2.realInlineCone._proof_1 …` on the left and `GrothendieckTopology.hasSheafify_of_essentiallySmall … (instIsGrothendieckAbelianModuleCat …) …` on the right.
