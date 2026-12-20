# DMI side-file index

All paths below are relative to this directory. The archive names in
`CAPTURE-SHA256.tsv` refer to the separate compressed full-data archive.
No file in this directory exceeds 5 MB.

| File | Contents |
| --- | --- |
| `left-tensorLeft-arg-2.txt`, `right-tensorLeft-arg-2.txt` | Original, complete call-35 monoidal instance operands, including proof arguments |
| `chain/07-call-44-root_chain.txt.zst` through `chain/11-call-197547-root_chain.txt.zst` | Complete paired entry `Lean.Expr` records, local contexts, and universe levels |
| `call-47-handoff.txt.zst` | Complete changed working pair, all 11 argument headers, and exact argument-6 child pair at creation |
| `decl/*.txt.zst` | Compiled declaration type, value, telescope, levels, binder information, and kernel hint |
| `EXPR-RENDERINGS.md` | Left and right abbreviated paired sequence, with a separate legend for each side |
| `BINDER-MAP.tsv` | Local binder identities and source types |
| `PROVIDER-MAP.tsv` | Original provider slots and observed substitutions |
| `DECL-SOURCE.tsv` | Source locations for every compiled declaration record |
| `TYPE-SCHEMAS.tsv` | Call types and evidence class, including unavailable complete inferred types |
| `full/call-197548.txt.zst.part-*` | Complete paired constructor Expr and Types, split from one zstd stream |
| `full/call-44-projections.txt.zst.part-*` | Complete field-0 receiver and constructor projection stream, split from one zstd stream |
| `full/call-197548-entry-replay.txt.zst.part-*` | Complete replay entry and local context, split from one zstd stream |
| `full/reduction-44.23.txt.zst` | Original field-0 projection event |
| `CAPTURE-SHA256.tsv` | Checksums and locations of complete records |

The three split streams reassemble by concatenating their numbered parts in
lexical order, then decompressing with zstd. Each reassembled stream has the
same SHA-256 as its unsplit archive file. The archive also holds separate
left and right call-44 constructor selections. The report stops at
call-197548 entry.
