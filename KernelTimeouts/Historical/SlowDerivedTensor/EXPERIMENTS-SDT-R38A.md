# Round 38 A: post-elaboration baseline

**[COMPILED]** The build uses Lean v4.35.0, Weil `ac2b2d63e4a0c672f4492bc8d8ce5919ba0424f3`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, the [Direct source](sdtr38/probes/Direct.lean), both [homotopy](sdtr38/probes/HomotopyCategoryShortcut.lean) and [derived-category](sdtr38/probes/DerivedCategoryShortcut.lean) shortcut instances, and the sole [abbrev restoration](sdtr38/probes/abbrev-restoration.patch). The observational [Kernel patch](sdtr38/probes/observer-r38.patch) changes capture only. The [probe](sdtr38/probes/Probe38.lean) and [log](sdtr38/data/probe.out) identify every generated constant in this pinned environment.

**[RAW, COMPILED, REPLAY]** `Round17.directTensorControl` has ten binders and a 21-argument `Functor.IsLeftDerivedFunctor₂` proposition. Its complete [stored Type](sdtr38/data/r38-direct-type.raw.zst), [proof value](sdtr38/data/r38-direct-value.raw.zst), [opened proposition](sdtr38/data/r38-direct-opened-proposition.raw.zst), and separately Kernel-checked [inferred Type](sdtr38/data/r38-direct-inferred-type.raw.zst) preserve all universe levels, binders, and arguments. The ten binder-domain and 21 proposition-argument files are linked in the [capture index](sdtr38/CAPTURE-INDEX.md). The separate inferred-Type calculation is `[REPLAY]`; the actual compilation check is reported in B.

**[RAW, REPLAY]** In the stored and inferred Direct Types the source tensor is at `root.body^10.arg11.arg5`, with its K instance at `.arg2`. Both heads are `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures/8`; the complete [stored tensor](sdtr38/data/r38-direct-stored-tensor.raw.zst), [stored K](sdtr38/data/r38-direct-stored-K.raw.zst), [inferred tensor](sdtr38/data/r38-direct-inferred-tensor.raw.zst), and [inferred K](sdtr38/data/r38-direct-inferred-K.raw.zst) retain the differing supporting arguments. The stored K uses Sheaf colimit support; the inferred K uses DerivedCategory colimit support. The Direct target tensor is `root.body^10.arg10`, and its complete [application](sdtr38/data/r38-direct-proposition-arg-10.raw.zst) contains MC-D headed by `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory/10` at `.arg2`.

**[COMPILED]** Each row gives the complete `ConstantInfo.type` and `ConstantInfo.value`, with universe-parameter lists and the exact declaration name in the [probe log](sdtr38/data/probe.out). Generated proof locations refer to their enclosing source declaration.

| Declaration boundary and source | Type | Value |
|---|---|---|
| [COMPILED] Direct, `Direct.lean:22` | [Type](sdtr38/data/r38-direct-type.raw.zst) | [value](sdtr38/data/r38-direct-value.raw.zst) |
| [COMPILED] Adapter, `Instances/DerivedCategory.lean:45` | [Type](sdtr38/data/r38-adapter-decl-type.raw.zst) | [value](sdtr38/data/r38-adapter-decl-value.raw.zst) |
| [COMPILED] Specialized bridge, `DerivedCategory/Monoidal.lean:45` | [Type](sdtr38/data/r38-bridge-decl-type.raw.zst) | [value](sdtr38/data/r38-bridge-decl-value.raw.zst) |
| [COMPILED] Generated bridge proof, enclosing line 45 | [Type](sdtr38/data/r38-generated-proof-decl-type.raw.zst) | [value](sdtr38/data/r38-generated-proof-decl-value.raw.zst) |
| [COMPILED] D' derivedness, `Monoidal/Derived.lean:338` | [Type](sdtr38/data/r38-dprime-decl-type.raw.zst) | [value](sdtr38/data/r38-dprime-decl-value.raw.zst) |
| [COMPILED] Generated D' helper, enclosing line 338 | [Type](sdtr38/data/r38-helper-decl-type.raw.zst) | [value](sdtr38/data/r38-helper-decl-value.raw.zst) |
| [COMPILED] Bifunctor-counit instance, `Monoidal/Derived.lean:111` | [Type](sdtr38/data/r38-bifunctor-decl-type.raw.zst) | [value](sdtr38/data/r38-bifunctor-decl-value.raw.zst) |
| [COMPILED] Generic field, `Monoidal/Derived.lean:144` | [original Type](sdtr38/data/r38-field-type.raw.zst) | [value](sdtr38/data/r38-field-value.raw.zst) |

**[COMPILED]** The specialized bridge Type/value already contain MC-K-canonical, while the adapter Type/value already contain MC-K-shortcut. Their complete captures are in the table. The Direct proof value invokes the adapter, whose compiled value supplies the bridge application; the instantiated chain is preserved as [adapter body](sdtr38/data/r38-adapter-applied-body.raw.zst), [bridge application](sdtr38/data/r38-bridge-app.raw.zst), [generated proof application](sdtr38/data/r38-generated-proof-app.raw.zst), [D' application](sdtr38/data/r38-dprime-app.raw.zst), [helper application](sdtr38/data/r38-helper-app.raw.zst), and [bifunctor application](sdtr38/data/r38-bifunctor-proof-app.raw.zst).

**[RECONSTRUCTED]** Substituting the compiled proof-value arguments yields the concrete [generic field application](sdtr38/data/r38-field-app.raw.zst). Its argument 4 is the full [MC-K-canonical/19](sdtr38/data/r38-field-arg-4.raw.zst); its complete [inferred proposition](sdtr38/data/r38-field-inferred-proposition.raw.zst) contains `F_C` at source [Functor.comp/8](sdtr38/data/r38-source-comp.raw.zst), with [curriedTensor K](sdtr38/data/r38-source-arg-6.raw.zst) at `arg6` and the full [D' transport](sdtr38/data/r38-source-arg-7.raw.zst) at `arg7`. This substitution is a compiled-expression inspection, not an original Kernel comparison.

**[COMPILED]** The selected MC-D wrapper and specialized D provider are preserved as [wrapper Type](sdtr38/data/r38-mc-d-wrapper-type.raw.zst), [wrapper value](sdtr38/data/r38-mc-d-wrapper-value.raw.zst), [specialized Type](sdtr38/data/r38-target-type.raw.zst), and [specialized value](sdtr38/data/r38-target-value.raw.zst). The separate D' provider is preserved as [Type](sdtr38/data/r38-mc-dprime-provider-type.raw.zst) and [value](sdtr38/data/r38-mc-dprime-provider-value.raw.zst).

## Stage A compared pairs

| Evidence | Pair relevant to this baseline | Result | Lossless capture |
|---|---|---|---|
| [RAW, REPLAY] | R34 `A:A-k-shortcut-0`, Direct inferred/stored K | Shortcut/shortcut with differing support | [inferred](sdtr34/data/A-k-shortcut-0-inferred.raw.gz), [stored](sdtr34/data/A-k-shortcut-0-expected.raw.gz) |
| [RAW, REPLAY] | R34 `A:A-k-shortcut-1`, second K occurrence | Shortcut/shortcut | [inferred](sdtr34/data/A-k-shortcut-1-inferred.raw.gz), [stored](sdtr34/data/A-k-shortcut-1-expected.raw.gz) |
| [COMPILED] | New bridge Type / adapter Type source K | Canonical/shortcut in separate compiled declarations | [bridge](sdtr38/data/r38-bridge-decl-type.raw.zst), [adapter](sdtr38/data/r38-adapter-decl-type.raw.zst) |

**[UNKNOWN]** None of the Stage A expression captures alone proves a Kernel DefEq comparison. Stage B locates the first actual paired call.
