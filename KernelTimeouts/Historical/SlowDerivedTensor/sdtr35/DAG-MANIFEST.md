# Round 35 lossless Kernel trace format

**[K35]** Root 540 is the explicit `Kernel.isDefEq` of the original proof's inferred Type against the stored Type. The final `S` event reports 8,090,168 recursive calls and 159,758,011 constructor nodes. There are 8,090,168 `E` and 8,090,168 `X` events, 5,757,257 `R`, 29,128,403 `I`, 15,851,803 `T`, 34,642,590 `C`, 13,747,815 `H`, 8,090,168 `M`, and one `S`. [Observer source](data/type_checker.cpp), [replay result](data/dag-final-replay.out).

**[K35]** Each archived stream is split at 4,800,000 bytes so every file stays below 5 MB. Concatenate parts in lexical order and decompress:

```sh
cat data/dag-nodes.zst.part-* | zstd -dc > dag-nodes.tsv
cat data/dag-events.zst.part-* | zstd -dc > dag-events.tsv
cat data/full-events.zst.part-* | zstd -dc > full-events.jsonl
```

**[K35]** `dag-nodes.tsv` has one `N<TAB>id<TAB>Lean-hash<TAB>kind...` row per exact expression constructor, with child IDs smaller than parent IDs. `L` rows describe referenced local declarations, including local ID, user name, type and optional let value. Names are encoded as `A` (anonymous), `S(prefix,hex-UTF8-segment)` and `I(prefix,numeral)`; universe levels as `Z`, `S(level)`, `M(lhs,rhs)`, `I(lhs,rhs)`, `P(name)`, `V(name)`. Node kinds are `bvar`, `fvar`, `mvar`, `sort`, `const`, `app`, `lam`, `pi`, `let`, `nat`, `string`, `mdata`, `proj`; binding information, projection structure/index, literal bytes and metadata are serialized. [Observer source](data/type_checker.cpp).

**[K35]** `dag-events.tsv` uses `tag<TAB>event-id<TAB>root<TAB>call...`: `E` gives parent, depth, checked/stored node IDs; `X` gives success and selected branch; `R` gives comparison phase and four before/after node IDs; `I` gives inner rule and before/after IDs; `T` gives expression and actual inferred-type IDs; `C` gives delta check expression and eligibility/hint; `H` gives definition name and reducibility hint; `M` gives eager-reduction and definition-safety mode; `S` gives calls and nodes. Numeric event IDs increase monotonically. [Observer source](data/type_checker.cpp).

**[K35]** The parallel JSON stream records parent, depth, branch, side heads, hashes, divergence and summary counters. Its complete stream SHA-256 after compression is `2d3f450ea15975ecbb2b73ec76b46e44f1ffbfaee4cc2d504b1eb85282eec318`; uncompressed SHA-256 is `9e23af354a6f158d2d85e62db86cc7a59f9ebe6ab0b53b0c2e201ac74fccff20`. The DAG is authoritative for exact expressions; C++ debug-print `.raw.gz` slices are readable indexes and may alpha-rename binders or omit structural details. [Observer source](data/type_checker.cpp).

**[K35]** The node stream is 7,345,887,732 bytes uncompressed, SHA-256 `e0cbfcf5b6e487e31dbdf69d1723657e3f876ef07613f9966ef0b1e89250df2f`; its 363-part compressed stream SHA-256 is `d37ca65925e9c78fbac83aac718461d8f09bd05c244f475abe2c900bed201c15`. The event stream is 5,800,529,645 bytes uncompressed, SHA-256 `bb692caaa2113b79ab5750106707bf2857ebf9dc0b907c30ffc4fabccd069111`; its 225-part compressed stream SHA-256 is `c3b2cfb0c543de74d8fc5eedc2d7afd1b2c40581cb97e09b44e8366e6bbd50f3`. Concatenated parts matched both compressed hashes; both reconstructed streams passed `zstd -t` with the stated uncompressed sizes. [Checksums](CAPTURE-SHA256.tsv).

**[K35]** Final checksums and part counts are recorded in [CAPTURE-SHA256.tsv](CAPTURE-SHA256.tsv). Each relevant compared pair in the four reports links here and to its readable or prior raw capture.

Note: only the captures linked from the round-35 reports, the probe sources and small logs are kept in the repository. The full split trace (about 3.2 GB) is archived on the experiment server and can be provided on request; `CAPTURE-SHA256.tsv` lists every capture with its checksum.
