# Repetition and distinct obligations

**Direct Tensor-root evidence:** all 248 roots use the same five-argument `Preadditive.homGroup` declaration and the same exact category, category-instance and preadditive-instance argument pairs. Every raw left/right root pair has a different hash pair; every left root hash and every right root hash is distinct. All 248 comparisons are pointer-distinct and structurally unequal side-to-side. The 248 Hom source argument pairs and 248 Hom target argument pairs are also distinct raw Expr pairs. These observations rule out literal repetition of a few exact pairs in this root. Hash uniqueness is sufficient for these non-equality claims; no positive cache hit is inferred from observer repeats.

**Inference (offline FVar normalization):** first-occurrence renaming of local FVars in the raw Expr pair produces two templates of 124 each. C1 varies the second bidegree while C2 varies the first. This normalization is diagnostic only and was never fed to the Kernel. The two templates are reused across β, h and φ, under different local binders and generated proof fields.

**Direct child replay:** the exact captured C1 median pair at event 615479 and C2 median pair at event 608325 each return true in a fresh checker with the saved local context, 6,900 calls each. These replay counts and times are separate from the same-root totals.

**Unknown:** the saved 248-frame export did not record a per-event positive-cache lookup result. The prior round established an exact β cache hit in the h child replay, but it does not establish a hit for each `homGroup` event.
