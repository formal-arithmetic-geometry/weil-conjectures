# Growth by products: two size parameters, and layers of structures

Two variants of the forward-only example. In both, the two files of a pair differ in one word, `abbrev` or `def`. `import Init`, stock Lean 4.33.1, one thread, default options; no `sorry`; axioms `propext` and `Quot.sound`. HB are stock medians of three fresh processes. File times marked * are medians of five alternating runs with nothing else running. The counts of costly group comparisons come from the observer build.

The rule from [ISOLATION.md](isolation/ISOLATION.md) is used on purpose: the kernel pays once per distinct instance term, so a small source has to produce many different targets.

## 1. Two size parameters

[GridAbbrev.lean](layers/GridAbbrev.lean), [GridDef.lean](layers/GridDef.lean). For objects `X i` with `i < m` and `Y j` with `j < n`, take the targets `X i × Y j`. The declaration gives the zero sections for all of them, using a generic `FiniteProduct` twice.

| m × n | `abbrev` HB | `def` HB | Costly comparisons |
| --- | ---: | ---: | ---: |
| 2 × 3 | 445,659 | 3,625 | 6 |
| 1 × 16 | 1,174,415 | 6,526 | 16 |
| 2 × 8 | 1,195,115 | 7,040 | 16 |
| 4 × 4 | 1,201,933 | 8,090 | 16 |
| 8 × 2 | 1,198,343 | 10,268 | 16 |
| 8 × 8 | 4,847,585 | 26,574 | 64 |
| 12 × 12 | 10,937,649 | 55,938 | 144 |
| 18 × 18 | 24,656,004 | 120,384 | not counted |

The cost follows `m · n`; how the 16 targets are arranged hardly matters. One comparison costs about 75k HB here, against 29k when the target is a plain variable.

## 2. Layers of structures, no numeral

[LayersAbbrev.lean](layers/LayersAbbrev.lean), [LayersDef.lean](layers/LayersDef.lean). One layer is a structure with `k` fields. Each field holds the same kind of data `P` at a different target obtained from `Y`:

```lean
structure Layer (F G : SH → SH) (P : SH → Type 1) (Y : SH) : Type 1 where
  left : P (F Y)
  right : P (G Y)

abbrev layer (F G : SH → SH) {P : SH → Type 1} (f : (Y : SH) → P Y) (Y : SH) : Layer F G P Y :=
  ⟨f _, f _⟩
```

Applying `layer` `L` times to the standard diagrams gives `k ^ L` diagrams at `k ^ L` different targets, such as `F (G (F Y))`. The source grows by one application per layer. The keyword that changes is the one before `diagrams`, the name of the nested family.

| Fields k | Layers L | `abbrev` HB | `def` HB | Costly comparisons |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 57,380 | 165 | 2 |
| 2 | 2 | 118,987 | 221 | 4 |
| 2 | 3 | 246,637 | 261 | 8 |
| 2 | 4 | 510,915 | 301 | 16 |
| 2 | 6 | 2,186,497 | 382 | 64 |
| **2** | **8** | **9,321,824** | **462** | **256** |
| 3 | 2 | 267,106 | 236 | 9 |
| 3 | 3 | 830,937 | 277 | 27 |
| 3 | 4 | 2,583,217 | 318 | not counted |

At eight layers of two fields the files take 1.34 s and 0.57 s*. The cost per comparison rises slowly, from 28.7k to 36.4k HB. The `def` version stops at the arguments of `diagrams`, so it grows only by the size of the written term.

**With concrete operations.** [LayersProductAbbrev.lean](layers/LayersProductAbbrev.lean) and its `def` partner use `A × Y` and `Y × A` instead of variables `F` and `G`.

| Fields | Layers | `abbrev` HB | `def` HB | Costly comparisons |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 138,327 | 154 | 2 |
| 2 | 2 | 560,296 | 206 | 4 |
| 2 | 3 | 1,746,165 | 245 | 8 |
| 2 | 4 | 4,867,789 | 284 | 16 |
| **2** | **5** | **12,735,038** | **323** | **32** |
| 2 | 6 | 31,965,788 | 362 | 64 |

The count is the same, but each comparison also becomes more expensive with depth, from 69k to 499k HB. The targets are now nested products, whose operations are defined from those of the factors. That is the likely reason; it was not traced. At five layers the files take 1.55 s and 0.49 s*.

## Controls, 2 fields and 3 layers

| Change | `abbrev` HB | Costly comparisons |
| --- | ---: | ---: |
| None | 246,637 | 8 |
| Both fields use the same target `F Y` | 31,369 | 1 |
| `layer` is a regular `def` | 27,923 | 1 |

The fields must have different targets, otherwise the later ones reuse the first reduction. `layer` must be an `abbrev` as well. As a regular definition, its arguments are compared first, and these contain the inner family only once, for a generic target.

## Files

`layers/generate.py` holds the generator used for all sizes. The published pairs are 12 × 12 for the grid, 2 fields and 8 layers for `F`, `G`, and 2 fields and 5 layers for the products. `layers/controls/` holds the two controls.
