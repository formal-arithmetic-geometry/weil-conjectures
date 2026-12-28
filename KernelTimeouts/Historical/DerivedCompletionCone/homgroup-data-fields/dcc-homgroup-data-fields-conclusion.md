# Data fields of `AddCommGroup.mk` and the nested `zero`

Pair: the representative Sheaf-level `Preadditive.homGroup` comparison at call 1766769 of `HistoricalR2.realInlineCone` (DCC).
"Nested" means the Functor-level `homGroup` that this pair reaches through `zero`, also run alone.
All numbers are kernel steps, the counter limited by `maxHeartbeats`, on Lean 4.33.1.
Every probe runs in a fresh checker, so nothing is cached at its start.
"Skipped" rows come from a modified kernel and are diagnostics, not source variants.

## Main result

1. The operations themselves are cheap: 1.4% of the outer comparison. Most of the 13% is proofs inside the operations.
2. There is one new expansion. The outer comparison opens its group **twice** and compares almost every law twice.
3. This expansion and the nested `zero` have the same source, the instance `Preadditive.fullSubcategory`. It takes an existing group and replaces its `zero`. The group before the replacement costs 317,799 steps, the group after it 801,905.

## 1. Where the 801,905 steps go

This is a disjoint partition.

| Region | Steps | Share |
| --- | ---: | ---: |
| operation proofs inside law statements | 373,828 | 46.6% |
| nested Functor-level `homGroup` | 289,843 | 36.1% |
| law statements themselves | 71,226 | 8.9% |
| proofs carried inside operations | 54,466 | 6.8% |
| direct operation unfolding | 11,302 | 1.4% |
| other: objects, types, constructors | 1,240 | 0.2% |

The earlier 13.3% for the data fields included the data part of the nested `homGroup`.

## 2. The six data fields, each alone

| Field | As written | Unfolded | Unfolded, embedded proofs aligned | Embedded proofs skipped |
| --- | ---: | ---: | ---: | ---: |
| `add` | 14,227 | 13,608 | 3,168 | 3,342 |
| `neg` | 12,896 | 12,485 | 2,935 | 2,916 |
| `sub` | 14,497 | 14,064 | 3,130 | 3,111 |
| `nsmul` | 14,804 | 13,932 | 3,114 | 3,645 |
| `zsmul` | 14,870 | 14,010 | 3,111 | 3,623 |
| `zero` | 291,457 | 6,776 | 2,592 | 45,792 |

- 77% to 79% of the cost of each of the first five fields is in the proofs they carry: naturality (`instAddHomFunctor._proof_2` and similar) and linearity (`LinearMap.instAdd._proof_1`, `_proof_2` and similar).
- Aligning only `P1` or only `P3` saves about 130 to 140 steps per field. Aligning both leaves 1 step.
- `zero` is expensive only as written. See `dcc-homgroup-zero-nested-trace.md`.

## 3. Operation proofs return inside the laws

In isolation, `add` compares its naturality proof once. In the whole outer comparison, without the nested part, the same proof is compared 17 times: once for `add` and 16 times in laws.

| Proof | In its own field | In laws |
| --- | ---: | ---: |
| `instAddHomFunctor._proof_2` (`+` is natural) | 1 | 16 |
| `functorCategoryPreadditive._proof_4` (`zsmul` is natural) | 1 | 6 |
| `functorCategoryPreadditive._proof_1` (`nsmul` is natural) | 1 | 4 |
| `functorCategoryPreadditive._proof_3` (`-` is natural) | 1 | 2 |
| `instNegHomFunctor._proof_2` (negation is natural) | 1 | 2 |

The proof body of a law is never compared. Its statement is, and the statement contains the operation with its proofs.
When the statements of these operation proofs are not compared, `add_assoc` alone falls from 32,858 to 6,348 steps.

## 4. The laws are compared twice

| Law | Alone | In the whole comparison | First copy | Second copy |
| --- | ---: | ---: | ---: | ---: |
| `zsmul_succ'` | 32,247 | 60,504 | 30,258 | 30,246 |
| `nsmul_succ` | 32,005 | 60,088 | 30,088 | 30,000 |
| `zsmul_neg'` | 31,763 | 59,868 | 29,934 | 29,934 |
| `sub_eq_add_neg` | 31,320 | 59,232 | 29,660 | 29,572 |
| `zero_add` | 17,631 | 32,064 | 16,035 | 16,029 |
| `add_zero` | 17,631 | 31,534 | 15,767 | 15,767 |
| `add_assoc` | 32,858 | 31,410 | 31,410 | – |
| `neg_add_cancel` | 30,225 | 31,120 | 15,643 | 15,477 |
| `zsmul_zero'` | 148,525 | 26,927 | 13,470 | 13,457 |
| `nsmul_zero` | 59,200 | 26,742 | 13,358 | 13,384 |
| `add_comm` | 27,215 | 25,565 | – | 25,565 |

The first copy is opened at the first field of `AddMonoid.mk`:

```text
AddMonoid.mk, field toAddSemigroup            291,733
→ projections of AddGroup and SubNegMonoid
→ Equiv.addCommGroup
→ Function.Injective.addGroup                 291,606
→ all operations and ten laws of that group
```

The checker needs only `add` and `add_assoc` here, but it compares the whole group they are projected from.
It then compares the remaining fields of the outer constructor, `Preadditive.fullSubcategory._proof_3` to `_proof_12`.
These have the same content but are different terms, so the first results are not reused.
The second copy costs 193,866 steps without `add_comm`, which occurs only once.

`zsmul_zero'` and `nsmul_zero` are more expensive alone than in the whole comparison.
Alone, their numeral `0` makes the checker open an `AddMonoid` with its laws. In the whole comparison these have already been compared.
Costs measured alone must therefore not be added.

### What exactly is compared the second time

The statements of the laws, not their proofs. After elaboration, `{ zero := Z.homMk 0, __ := g }` with `g := InducedCategory.homEquiv.addCommGroup` is:

```lean
{ toAddSemigroup := g.toAddSemigroup,          -- first copy: the kernel compares all of g here
  zero           := Z.homMk 0,
  zero_add       := fullSubcategory._proof_3 …, -- second copy starts here
  add_zero       := fullSubcategory._proof_4 …,
  …
  add_comm       := fullSubcategory._proof_12 … }
```

`_proof_3` is a new theorem with the statement `∀ a, 0 + a = a`. Its `+` is written as a projection of `g`. The law `zero_add` inside `g` has the same meaning, but its `+` is written as the operation `homEquiv.add`.
The kernel compares the statement of `_proof_3` on the two sides, which differ in `P1` and `P3` inside the group instance. The earlier comparison is for a different pair of terms, so the cache does not apply.

## 5. The source: replacing `zero`

Mathlib defines the group on morphisms of a full subcategory as follows (`CategoryTheory/Preadditive/Basic.lean`):

```lean
homGroup P Q := {
    -- Note: Add zero field explicitly for a better transparency of definitional properties
    zero := Z.homMk 0
    __ := InducedCategory.homEquiv.addCommGroup }
```

| Compared | Steps |
| --- | ---: |
| `InducedCategory.homEquiv.addCommGroup` | 317,799 |
| the same group with `zero` replaced (the actual `homGroup`) | 801,905 |

The replacement adds 484,106 steps, 60% of the comparison. The second copy of the laws (193,866) and the `zero` field (290,006) account for 483,872 of them.
In `InducedCategory.homEquiv.addCommGroup` the laws are compared once and no nested `homGroup` is opened.
Its `zero` field compared alone would also open the nested `homGroup` (291,663 steps). Inside the comparison of the whole group the checker does not need this.

This does not show that the line should be removed: it was added on purpose, and other proofs may depend on it.
The effect on the whole DCC check has not been measured. It needs a changed Mathlib.

## 6. Controls

| Pair | Steps | Law proofs skipped | Operation proofs skipped |
| --- | ---: | ---: | ---: |
| original | 801,905 | 107,037 | 129,961 |
| source aligned | 618,059 | 80,159 | 108,991 |
| target aligned | 629,846 | 82,442 | 101,963 |
| source and target aligned | 83 | 83 | 83 |
| `P1` aligned | 801,749 | 106,881 | 129,805 |
| `P3` aligned | 801,763 | 106,895 | 129,825 |
| `P1` and `P3` aligned | 1 | 1 | 1 |

For the next table the group is written out as constructors, with every operation unfolded. This form does not open the group twice and does not reach the nested `homGroup`, so its baseline is lower.

| Data fields | Laws | Steps | All proofs skipped |
| --- | --- | ---: | ---: |
| original | original | 320,859 | 10,096 |
| embedded proofs aligned | original | 267,895 | 9,897 |
| original | aligned | 68,979 | 9,979 |
| embedded proofs aligned | aligned | 12,823 | 9,780 |

About 10,000 steps remain when no proof is compared. This is the cost of the data.

## 7. Answers to the questions of the plan

1. **Operation values:** 11,302 steps, 1.4%.
2. **Proofs attached to the operations:** 54,466 steps, 6.8%, when met in the data fields.
3. **Repetition in laws:** the naturality proof of `+` is compared 16 times in laws and once in `add`.
4. **Largest laws:** `zsmul_succ'`, `nsmul_succ`, `zsmul_neg'` and `sub_eq_add_neg`, each about 60,000 steps in two copies. About 84% of each is operation proofs.
5. **`zero`:** special because of its implementation `homMk 0`, not because of its type.
6. **Nested divergence:** the same `P1` and `P3`, under the same path. No other difference was found.
7. **After alignment:** 83 steps with aligned source and target, 1 step with aligned `P1` and `P3`.
8. **Other large structures:** yes, `Function.Injective.addGroup`, which causes the first copy of the laws.

```text
P1 and P3 differ
→ different source and target objects
→ Preadditive.homGroup                                   801,905
→ first copy: Function.Injective.addGroup                291,606
→ zero := homMk 0 → nested Functor-level homGroup        289,843
→ second copy: the laws of Preadditive.fullSubcategory   193,866
→ add_comm                                                25,565
```

The laws, the operations and their proofs belong to the mathematics. The second copy and the nested `homGroup` come from how the instance is written. That any of this is compared at all comes from the two representations of `P1` and `P3`.

## Files

- `dcc-homgroup-data-fields.tsv`, `dcc-homgroup-operation-proof-probes.tsv`, `dcc-homgroup-operation-proof-visits.tsv`
- `dcc-homgroup-law-field-split.tsv`, `dcc-homgroup-data-law-matrix.tsv`, `dcc-homgroup-partition.tsv`
- `dcc-homgroup-zero-nested-trace.md`
- `data-field-operands-outer.txt.zst`, `data-field-operands-nested.txt.zst`: operands of each data field
- `repro/`: probes and scripts. The kernel patch is `../proof-families/repro/observer.patch`.
