# DCC, field `map`: why `β`, `f` and `h` of `Quot.lift` request `homGroup` so often

Scope: `Quot.lift` call 1766461 in the selected `map` comparison (call 589656), Lean 4.33.1, kernel steps. `P1` and `P3` are as in the earlier reports.

## Short answers

1. **Yes, it is all because of chain complexes, more precisely tensor products of two complexes.** Every request comes from four proofs in one double complex, `mapBifunctorHomologicalComplexObj._proof_1` to `_proof_4` (`_proof_1` and `_proof_2` state that a differential is `0` between non-adjacent degrees, `_proof_3` and `_proof_4` state `d ≫ d = 0`). In a kernel that accepts only these proofs without comparing their statements, the whole lift costs 32,325 steps instead of 198,903,973, and there is no request left.
2. **The three parameters expose one shared structure.** All three mention the functor `K ↦ (L ↦ K ⊗ L)` on complexes. Up to the names of bound variables, the 248 requests are only **2** different comparisons, each made 124 times: one for each direction of the double complex.
3. **The split 128 / 40 / 80 depends on the order of comparison.** Lean compares `β` first, so `β` pays for the part that `f` and `h` also need. Compared alone, `f` makes 168 requests (40 + 128) and `h` makes 208 (80 + 128).
4. **Aligning `β` alone saves nothing.** Its 128 requests move to `f`, and the total stays at 248.
5. **The lifting function is only compared, never applied.** The last argument of the lift is a free variable, so neither side reduces.

## What each parameter is

| Parameter | Meaning here | Requests in the original order |
|---|---|---|
| `β` | natural transformations `F ⟶ G` between two functors `L ↦ K ⊗ L` into the homotopy category | 128: 64 in `F`, 64 in `G` |
| `f` | sends a chain map `φ` to the natural transformation `φ ⊗ L` | 40: 8 in the component map, 32 in its naturality statement |
| `h` | homotopic chain maps have equal images | 80: 40 on each side of the equation |
| no lift above | `Hom` types of the localized category, in `ShrinkHoms.instCategory._proof_1` | 24 |

All of [dcc-map-beta-f-h-counts.tsv](dcc-map-beta-f-h-counts.tsv) consists of the same unit. Whenever a term mentions a complex `K ⊗ L`, Lean compares the double complex behind it, which needs four requests, one for each of these four proofs. Usually this happens twice for one mention: once in the proof that the total complex exists, and once in the complex itself.

- **`F` and `G`** follow the same path. They differ only in the complex `K`. In each, 8 requests come from the object, 8 from the morphism map and 48 from statements of functor laws (`Quotient.lift₂._proof_2`, `Functor.map₂HomologicalComplex._proof_3` and `_proof_5`).
- **`f`**: the naturality statement `φ_L ≫ G(g) = F(g) ≫ φ_L'` mentions `K ⊗ L` in its type and on both sides, which gives 32. The component map gives 8.
- **`h`**: each side of the equation is the value of `f` at one chain map, so each side repeats the 40 requests of `f`. The first side does not help the second, because the chain map is a different variable.

One complete path for each parameter is in [dcc-map-beta-trace.md](dcc-map-beta-trace.md). The boundary of each argument, including those that make no request (`α`, `r`, `q`), is in [dcc-map-beta-f-h-boundaries.tsv](dcc-map-beta-f-h-boundaries.tsv).

## Alignment matrix

"Aligned" means that the left argument is replaced by the right one. Each run compares the whole lift in a fresh checker.

| `β` | `f` | `h` | Requests | under `β` | under `f` | under `h` | Steps |
|---|---|---|---:|---:|---:|---:|---:|
| | | | 248 | 128 | 40 | 80 | 198,903,973 |
| aligned | | | 248 | 0 | 168 | 80 | 198,903,957 |
| | aligned | | 208 | 128 | 0 | 80 | 166,822,886 |
| | | aligned | 168 | 128 | 40 | 0 | 134,741,749 |
| aligned | aligned | | 208 | 0 | 0 | 208 | 166,822,887 |
| aligned | | aligned | 168 | 0 | 168 | 0 | 134,741,571 |
| | aligned | aligned | 128 | 128 | 0 | 0 | 102,660,535 |
| aligned | aligned | aligned | 0 | 0 | 0 | 0 | 296 |

- Aligning `f` or `h` removes only the requests that are its own: 40 or 80.
- The 128 shared requests disappear only when all three are aligned.
- `homGroup` accounts for 99.88% of the steps in every run that has requests.

## Inside the parameters

Fresh checkers, each part compared alone. All variants are in [dcc-map-beta-f-h-alignment.tsv](dcc-map-beta-f-h-alignment.tsv).

| Comparison | Requests |
|---|---:|
| `β`, with only `F` aligned; with only `G` aligned; with both | 64; 64; 0 |
| `F` alone; `G` alone | 64; 64 |
| `f`, nothing aligned | 168 |
| `f`, only its binder type aligned | 168 |
| `f`, only its body aligned | 0 |
| type of `f` alone | 128 |
| `f` reduced to a natural transformation: nothing aligned | 208 |
| – component map aligned; naturality aligned; both | 192; 144; 128 |
| statement of `h`, nothing aligned | 208 |
| – left side aligned; right side aligned; both | 168; 168; 128 |
| – relation aligned; relation and type of the equation aligned | 208; 208 |
| – everything aligned | 0 |

- For `f` the cost is in the body, not in the binder type: aligning the binder type removes nothing. The body is compared as a term and unfolded to a natural transformation; it is not applied to an argument of the lift.
- For `h` Lean compares two proofs, so it compares their statements. The relation contributes nothing. With both sides aligned, the 128 requests that remain are in the type of the equation, which is `β` again.

## P1 and P3

First positions are in [dcc-map-beta-f-h-proof-leaves.tsv](dcc-map-beta-f-h-proof-leaves.tsv).

- P1 is already in the first argument of the lift, `α`, and in `r` and `q`. None of these makes a request, so containing P1 is not enough.
- P3 first appears in `β`, inside the tensor product on sheaves. All three parameters that make requests contain both P1 and P3; all three that make none contain only P1.
- Aligning only P1 or only P3 changes no count: 128, 168 and 208 stay for `β`, `f` and `h` alone. Aligning both removes every request.
- `β`, `f` and `h` also differ in `realInlineCone._proof_6`, against `Sheaf.monoidalPreadditive`, and in one function argument. Neither reaches the operands of `homGroup`, where only P1 and P3 differ.

## Whole conversion

The same holds outside this field. Of the 896 requests in the whole conversion, 800 are below four lifts, and these 800 are again the same 2 comparisons, 400 times each. All 896 together are 10 different comparisons.

## What is observed

- All paths, counts and boundaries were recorded in one run of the original conversion. The matrix and the variants are separate comparisons of the captured arguments.
- "Different up to the names of bound variables" uses a hash of both sides after numbering the variables by first occurrence. It ignores the types of these variables.
- A repeated comparison is not found in the cache, because each new binder gives a new variable. If the cache recognised such comparisons, 2 would be enough instead of 248. This last step is an estimate from the counts; no such kernel was tested.
- The variants for `h` use a variable whose type is the changed statement, since only the statement of a proof is compared.

## Files

[counts](dcc-map-beta-f-h-counts.tsv) · [boundaries](dcc-map-beta-f-h-boundaries.tsv) · [paths](dcc-map-beta-trace.md) · [alignment](dcc-map-beta-f-h-alignment.tsv) · [proof leaves](dcc-map-beta-f-h-proof-leaves.tsv) · [full arguments](lift-arguments-explicit.txt.zst) · [repro](repro)
