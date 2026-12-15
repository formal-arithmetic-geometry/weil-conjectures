# Selected descendant capture status

Original root 1843; selected events 2550468, 5686423, 1766494, 4902457, 10390659, 12350694, 8430609, 9214460, and 9606454. Measurement class: observational exact-expression capture in the original context. No costs in these streams supersede the unchanged original-root ledger.

The auxiliary archive `deep-descendant-pairs-expressions.txt.zst` contains complete left and right expression blocks for all nine selected events. Its trailing `LOCAL_TYPE` block for event 12350694 was interrupted, so the auxiliary stream as a whole is **incomplete**. The bounded `deep-descendant-block-index.tsv` lists only closed blocks; it is a partial index, not a claim that the final context closed.

The clean focused archive `deep-h-last-context-expressions.txt.zst` completed normally. Its event-12350694 left/right blocks have the same sizes and SHA256 digests as the auxiliary blocks: left 1659308 bytes, `62b3225984e36eeb21562da19597ea7321c4b22dfc4c98d1c481a1aeb5f628a7`; right 1910169 bytes, `7f2591d1537fbe80a606116075531c415c93074ef8706228631111ea9b311571`. The focused stream has fifteen complete local declaration and local type blocks, indexed by `deep-h-last-context-block-index.tsv`.
