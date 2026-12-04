# Fresh M0 pass 2

The rebuilt Lean 4.33.1 root is 557 with 6,239,533 calls and expression hashes
707426742/65806873. The fresh counters, trace, selected-expression capture,
DAG probe, child splits, and joint factorial control are recorded here. The
4.35.0 roots in the surrounding package remain separate evidence.

`captures/` contains bounded human-readable outputs. Full compressed root
events (16,938,205 events covering all 6,239,533 calls) and selected
expressions are in the external study archive; the
checksum ledger names both. Pair counts are capped at five million and DAG
nodes use structural `Expr` equality. Child replays preserve the compared
expressions in a local context; controls changing a parent field are API-level
counterfactuals and do not preserve M0's theorem obligation.
