# Round 36 C: source instance provenance

Evidence labels: **[P36]** pinned source; **[O36]** compiled declaration/value observation; **[K36]** original Kernel root; **[L36]** exhaustive lineage; **[R36]** reconstruction from source and compiled Expr, not an elaborator search log; **[G36]** unavailable causal edge. Complete provider Exprs and their binders are in the linked lossless captures.

## Earliest fixed applications

| Evidence | Declaration/context | Compiled source K head | Capture |
|---|---|---|---|
| [O36,P36] | `Round17.directTensorControl` expected Type, Sheaf context | shortcut/8 | [source](sdtr36/data/Direct.lean), [compiled Type](sdtr36/data/r36-provider-direct-type.raw.zst) |
| [O36,P36] | `DerivedCategory.isLeftDerivedFunctor₂CurriedTensor` compiled adapter Type and `inferInstance` value | shortcut/8 | [adapter Type](sdtr36/data/r36-provider-adapter-type.raw.zst), [value](sdtr36/data/r36-provider-adapter-value.raw.zst) |
| [O36] | Generic `DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso` | canonical/19 | [generic Type](sdtr36/data/r36-provider-generic-bridge-type.raw.zst), [value](sdtr36/data/r36-provider-generic-bridge-value.raw.zst) |
| [O36] | `DerivedCategory.instMonoidalCategory` target bridge | canonical/19 | [target Type](sdtr36/data/r36-provider-target-bridge-type.raw.zst), [value](sdtr36/data/r36-provider-target-bridge-value.raw.zst) |

**[K36,L36]** The first two rows supply the actual original-root operands. The generic and target bridges are separate compiled declarations: neither `D'` nor their canonical application appears as a compared operand anywhere in root 540. This closes the direct-source-to-field provenance link for shortcut/shortcut, but gives no original-root canonical side to trace. [Full lineage manifest](sdtr36/DAG-MANIFEST.md), [field log](sdtr36/data/field-open.out).

**[P36,R36]** The direct consumer's expected source instance is fixed during its elaboration in the Sheaf context. The adapter is compiled earlier with a local `HasColimitsOfSize.{0,0} C := hasColimitsOfSizeShrink C`, and its Type and synthesized `inferInstance` value contain the shortcut application. The direct stored Type instead contains the Sheaf colimit provider. These are reconstructed selection contexts, not a historical search-order trace. [Direct source](sdtr36/data/Direct.lean), [adapter source](sdtr36/data/DerivedCategory.lean), [direct Type](sdtr36/data/r36-provider-direct-type.raw.zst), [adapter value](sdtr36/data/r36-provider-adapter-value.raw.zst).

## Provider construction

**[O36,P36]** Canonical `HomotopyCategory.MonoidalCategory.instMonoidalCategory` has 19 binders and a compiled `MonoidalCategory.ofBifunctorPentagon` value. Shortcut `instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures` has eight binders and a `letE` value whose body invokes the canonical provider. Its source introduces a local graded `HasTensor` witness via `inferInstance`, then infers the homotopy monoidal instance. These providers share the canonical tensor construction downstream but have different declaration heads at their call sites. [Canonical Type](sdtr36/data/r36-provider-k-canonical-type.raw.zst), [canonical value](sdtr36/data/r36-provider-k-canonical-value.raw.zst), [shortcut Type](sdtr36/data/r36-provider-k-shortcut-type.raw.zst), [shortcut value](sdtr36/data/r36-provider-k-shortcut-value.raw.zst), [shortcut source](sdtr36/data/HomotopyCategory.lean).

**[G36]** The captured shortcut value names generated `_proof_*` constants but does not by itself resolve the claimed `IsRightCancelAdd ℤ` proof provider to a particular argument. That earlier detail remains historical, not freshly established here. The first structural difference between the two *provider applications* is their declaration head; within the actual root, L/R share that head and differ in universe/support arguments. [Shortcut value](sdtr36/data/r36-provider-k-shortcut-value.raw.zst), [actual source L](sdtr36/data/r36-stored-source-mk.raw.zst), [R](sdtr36/data/r36-inferred-source-mk.raw.zst).

## Compared pairs selected for C

| Evidence | Pair | Finding | Lossless capture |
|---|---|---|---|
| [O36] | Direct expected source / adapter checked source | shortcut/shortcut, different support | [direct](sdtr36/data/r36-provider-direct-type.raw.zst), [adapter](sdtr36/data/r36-provider-adapter-type.raw.zst) |
| [K36,O36] | Actual stored/inferred uncurried source | shortcut/shortcut, K1 support difference | [stored](sdtr36/data/r36-stored-source-mk.raw.zst), [inferred](sdtr36/data/r36-inferred-source-mk.raw.zst), [lineage](sdtr36/DAG-MANIFEST.md) |
