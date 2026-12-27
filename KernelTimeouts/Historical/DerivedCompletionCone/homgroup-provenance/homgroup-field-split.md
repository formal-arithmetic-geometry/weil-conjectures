# One Sheaf-level `homGroup` comparison: what still differs, data fields and law fields

Call 1766769, fresh checker, kernel steps. The table for every field is [homgroup-field-split.tsv](homgroup-field-split.tsv).

## What still differs

Only P1 and P3. After both sides are reduced to `AddCommGroup.mk`, each field was compared as written. In every field and in every law statement, the only different subterms are

| Left | Right |
|---|---|
| `realInlineCone._proof_1` (P1) | `GrothendieckTopology.hasSheafify_of_essentiallySmall` |
| `realInlineCone._proof_3` (P3) | `instIsGrothendieckAbelianModuleCat` |

- The kernel never compares P1 or P3 with its partner directly: none of the 48,913 comparisons has P1 or P3 as its head. They stay inside larger terms until unfolding removes them.
- 37,507 comparisons have sides that differ, and all of them contain P1 or P3 on the left; 37,472 contain both. These take 790,499 steps, 98.6% of the total.

## Data fields and law fields

| Part | Steps | Share |
|---|---:|---:|
| **Data fields** (`add`, `neg`, `sub`, `nsmul`, `zsmul`, `zero`, with unfolding) | **106,708** | **13.3%** |
| – operations and unfolding | 18,734 | 2.3% |
| – proofs inside the operations | 87,974 | 11.0% |
| **Law fields** | **695,197** | **86.7%** |
| – the law statements themselves | 108,224 | 13.5% |
| – proofs inside the operations that the statements mention | 586,973 | 73.2% |

The parts are disjoint and include the nested functor-level `homGroup` (289,843 steps: data 39,429, laws 250,414), which is reached through the data field `zero`.

"Proofs inside the operations" are proofs that a sum, a negative or a multiple of maps is again natural (`instAddHomFunctor._proof_2`, `functorCategoryPreadditive._proof_1`) or linear (`LinearMap.instAdd._proof_1`). A law statement such as `a + b = b + a` contains the operation `+`, and therefore these proofs.

## Direct test

The same comparison in a kernel that accepts two proofs of the named kind without comparing their statements:

| Not compared | Steps |
|---|---:|
| nothing skipped | 801,905 |
| group laws | 107,037 |
| proofs inside the operations | 129,961 |
| all proofs | 19,470 |

Skipping either kind removes about 85%, because most of the cost lies where both occur: proofs inside the operations inside the law statements.

## Each data field alone

New checker for each; inclusive, so not to be added.

| Field | Steps | Group laws skipped | All proofs skipped |
|---|---:|---:|---:|
| `add` | 14,227 | 14,227 | 3,342 |
| `neg` | 12,896 | 12,896 | 2,916 |
| `sub` | 14,497 | 14,497 | 3,111 |
| `nsmul` | 14,804 | 14,804 | 3,645 |
| `zsmul` | 14,870 | 14,870 | 3,623 |
| `zero` | 291,457 | 40,995 | 7,535 |

`zero` is the exception, because the zero map needs the functor-level group and so starts the nested `homGroup`.
