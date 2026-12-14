# Selected original-root operand captures

The following bounded excerpts point to complete checksummed blocks in the archive. Each block contains the full left and right Lean `Expr`, immediate parent operands, and actual local-context declarations. The original root comparison uses hashes `1400702302/2936456747`.

| Call | Field and role | Left/right hashes | Locals | Excerpt |
| ---: | --- | --- | ---: | --- |
| 589656 | `map` lambda | 2059007282 / 1474807884 | 9 | [map operands](02-call-589656-early_map_binder.excerpt.txt) |
| 14506855 | `map_comp` lambda | 624744363 / 426730701 | 9 | [map_comp operands](03-call-14506855-targeted_entry.excerpt.txt) |
| 15290999 | mapped composite, `Eq` argument 1 | 3725675531 / 1202461263 | 14 | [first comp operands](04-call-15290999-targeted_entry.excerpt.txt) |
| 27835600 | composite of maps, `Eq` argument 2 | 450188818 / 368683228 | 14 | [second comp operands](05-call-27835600-targeted_entry.excerpt.txt) |

The [full-block index](../selected-operands-INDEX.tsv) gives the uncompressed byte lengths and SHA-256 values. The original full operands are large expanded terms; the report provides readable instantiated presentations with the side-specific curried bifunctors named `F_L` and `F_R`.
