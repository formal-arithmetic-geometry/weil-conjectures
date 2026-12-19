# DCC `map` comparison: `homGroup` pairs and equivalence classes

This answers Nailin's Zulip #6304 question for the real DCC root 1843. The selected **single `map` comparison** is the nested `Functor.mk` map-field comparison at call **589656**, child argument 5 of call 197548. Its original inclusive cost is **218,155,978 heartbeats (HB)**. All costs below are disjoint `homGroup` HB from the frozen original comparison, so nested group comparisons are charged once each. The independent proof-key replay supplies identities, not costs.

## Count and scope

| Dynamic region in root 1843 | `homGroup` events | Disjoint HB |
|---|---:|---:|
| Selected M1 map, call 589656 | 1,360 | 217,883,968 |
| Outside selected map | 3,120 | 499,851,884 |
| Entire root | 4,480 | 717,735,852 |

The 1,360 descendants consume **99.8753%** of the selected map comparison's inclusive HB. The remaining 272,010 HB is the map's work outside those disjoint group owners. The [four-map ancestry census](hgeq/events.tsv) identifies M2 call 15290999 with 1,280 events and 205,067,264 HB; M3 call 37636277 with 640 and 102,533,632; M4 call 28227663 with 960 and 153,800,448. Their regions are disjoint. M1 owns the most `homGroup` events and HB among the four; it is also the map comparison specified in the question.

## Categories and lift branches

The five arguments of `@CategoryTheory.Preadditive.homGroup` are the category type, category instance, Preadditive instance, source and target. `C`, `J`, and `R` below denote the corresponding ordered local variables in the pinned DCC context. Writing `instC` and `instR` for the local category and commutative-ring instances, the **fully applied category type expressions** are:

```text
outer:   CategoryTheory.Sheaf C instC J
           (ModuleCat R (CommRing.toRing R instR))
           (ModuleCat.moduleCategory R (CommRing.toRing R instR))
functor: CategoryTheory.Functor (Opposite C) (CategoryTheory.Category.opposite C instC)
           (ModuleCat R (CommRing.toRing R instR))
           (ModuleCat.moduleCategory R (CommRing.toRing R instR))
base:    ModuleCat R (CommRing.toRing R instR)
```

| Level and exact category expression | Category instance pair | Preadditive pair | Events | Disjoint HB |
|---|---|---|---:|---:|
| Outer `CategoryTheory.Sheaf J (ModuleCat R)` | `ObjectProperty.FullSubcategory.category` / same | `Abelian.toPreadditive` / `Abelian.toPreadditive`, structurally different operands | 272 | 139,046,672 |
| `CategoryTheory.Functor (Opposite C) (ModuleCat R)` | `Functor.category` / same, with `Category.opposite` and `ModuleCat.moduleCategory` | `functorCategoryPreadditive` / same | 272 | 78,787,520 |
| Base `ModuleCat R` | `ModuleCat.moduleCategory` / same | `Abelian.toPreadditive` / same, using `ModuleCat.abelian` | 816 | 49,776 |

The exact universe levels and all category/instance operand Exprs are indexed by [event kinds](hgeq/event-kinds.tsv) and [complete representative pairs](hgeq/representative-pairs.tsv). The outer category is `Sheaf`, reached through a HomotopyCategory/DerivedCategory ancestry; `HomotopyCategory` is **not** the category argument of these `homGroup` calls. The outer category's Preadditive expressions differ across sides, though both have the same head. The functor and base instance pairs are structurally equal at this level.

| First-lift route | Events | Disjoint HB |
|---|---:|---:|
| β, source object | 320 | 51,266,816 |
| β, target object | 320 | 51,266,816 |
| φ, representative data | 40 | 6,408,352 |
| φ, naturality proposition | 160 | 25,633,408 |
| h, map(a) | 200 | 32,041,760 |
| h, map(b) | 200 | 32,041,760 |
| Non-lift descendant of M1 | 120 | 19,225,056 |

The β total is 640 / 102,533,632 HB; φ is 200 / 32,041,760; h is 400 / 64,083,520. Branches are assigned from the first `Quot.lift` descendant in the original ancestry, not from a substring in an endpoint term. The non-lift rows remain descendants of M1 but have no `Quot.lift` ancestor. [Category](hgeq/category-summary.tsv) and [branch](hgeq/branch-summary.tsv) TSVs retain all exact keys.

## Equivalence definitions and counts

An ordered pair keeps left and right distinct; no swapping or definitional reduction is allowed. For substitution equivalence, free variables in **both** operands and their ordered local context are replaced consistently by canonical variables indexed by local declaration position. Binder instantiations are normalized by the same replacement; binder structure and argument order remain. The context key retains every declaration's normalized type and optional value. The class key is `(contextId, wholeId)`, where `wholeId` is the exact aligned pair of the complete five-argument applications. Qlhg's `aligned` joint tuple alone is **not** this relation: it omits the context and the category/instance arguments. Qlhg gives 1,376 aligned joint endpoint tuples and 3,440 context-qualified tuples for the **whole** root. Restricting to M1 gives 608 unqualified aligned joint/whole pairs and 1,080 context-qualified joint/whole pairs; here the two context-qualified partitions coincide exactly.

| Relation on the selected 1,360 pairs | Classes | Size median | Size p95 | Max | Singleton / doubleton classes |
|---|---:|---:|---:|---:|---:|
| Raw ordered source/target tuples | 1,360 | 1 | 1 | 1 | 1,360 / 0 |
| Substitution, both operands and local context | **1,080** | **1** | **2** | **2** | **800 / 280** |
| Substitution plus proof erasure | **1,080** | **1** | **2** | **2** | **800 / 280** |

The p95 uses linear interpolation at position `0.95 × (n - 1)` on ascending sizes. [Substitution classes](hgeq/substitution-classes.tsv) and [proof classes](hgeq/proof-classes.tsv) list every class, size, HB, representative call, and member calls. The [merge ledger](hgeq/class-merges.tsv) has its header and **zero rows**: every substitution class maps to exactly one proof-erased class, and no two substitution classes merge. The class-ID names differ because the lists have independent ranking; the mapping is in `substitutionClasses` on every proof-class row.

Proof erasure traverses each complete operand and each local declaration type/value. At a candidate subterm `e`, a separate Lean kernel type checker infers `T = infer(e)` in the actual local context and tests `is_prop(T)`. Lean's `is_prop` infers the sort of `T` and checks whether its universe level normalizes to zero, so reducible `Prop` types are recognized. If true, traversal replaces the **whole** `e` by a synthetic identity placeholder `HGEQ.proof (erase(T))`; the recursively normalized type is part of the placeholder key. It does not inspect the erased proof body. Otherwise it traverses applications, projections, metadata, lets and binders; binder bodies are instantiated with fresh local declarations for type inference, then reabstracted, and all FVars are renamed by ordered context position. The placeholders are comparison keys, not terms submitted to the Kernel. All 1,360 selected calls had zero type-inference errors in this traversal. This is syntactic equality after typed proof erasure, not a claim of definitional equality or cache reuse.

| Leading proof class | Events | Disjoint HB | Representative call | Complete left/right pair |
|---|---:|---:|---:|---|
| P0001 | 2 | 1,022,402 | 2550726 | `D[8523]` / `D[8529]` |
| P0002 | 2 | 1,022,402 | 2599709 | `D[8665]` / `D[8669]` |
| P0003 | 2 | 1,022,402 | 5686676 | `D[17386]` / `D[17392]` |
| P0004 | 2 | 1,022,402 | 5735659 | `D[17528]` / `D[17532]` |
| P0005 | 2 | 1,022,402 | 2648648 | `D[8800]` / `D[8804]` |
| P0006 | 2 | 1,022,402 | 5784598 | `D[17663]` / `D[17667]` |
| P0007 | 2 | 1,022,402 | 2697592 | `D[8939]` / `D[8943]` |
| P0008 | 2 | 1,022,402 | 5833542 | `D[17802]` / `D[17806]` |
| P0009 | 2 | 1,022,402 | 2746640 | `D[9077]` / `D[9081]` |
| P0010 | 2 | 1,022,402 | 2795623 | `D[9213]` / `D[9217]` |

Here `D[n]` is a lossless, **complete Expr**, defined recursively by node `n` and its ordered child nodes in [the representative DAG](hgeq/representative-pairs.dag.txt.zst). For example, P0001 prints the complete applications

```text
left  = @Preadditive.homGroup D[987] D[1007] D[1027] D[8518] D[8522] = D[8523]
right = @Preadditive.homGroup D[987] D[1007] D[1120] D[8526] D[8528] = D[8529]
```

Each `D[n]` expands through all transitive children in the linked DAG, including exact constants, universe levels, binders and FVars. The [representative index](hgeq/representative-pairs.tsv) prints complete left/right roots and all five argument roots for the top ten classes and at least one class of each kind. No operand is replaced by a truncated pretty-print. The top ten have equal size and HB; class IDs break the tie. The [full DCC Expr DAG](hgeq/dcc-full-exprs.dag.txt.zst) and [ancestry DAG](hgeq/dcc-full-ancestors.dag.txt.zst) are also published, so every selected event's operands and parent path are recoverable.

## Are there unrelated kinds?

The [kind table](hgeq/kinds.tsv) classifies **proof-erased classes** by the source/target endpoint head family on both sides, exact category/instance pair, generated proof parent, and semantic route. The 24 resulting kinds are `3 category levels × 2 routes × 4 generated proof variants`; each proof class belongs to exactly one kind. At the outer and base levels, source and target both have `Functor.obj` heads. At the functor-category level, both have `ObjectProperty.FullSubcategory.obj` heads. The two routes are a direct generated square-zero/zero-morphism path and a `NatTrans.app → Functor.map` path. The four parent variants are `mapBifunctorHomologicalComplexObj._proof_1` through `_proof_4`; each variant contributes 340 events and 54,470,992 HB.

All 24 kinds share the generated `Eq`/`HasZeroMorphisms.zero` demand and the immediate `SubtractionCommMonoid.toSubtractionMonoid → Preadditive.homGroup` projection. The functor and base category instances are nested consequences of the same outer demand. Thus there are different category and endpoint families, but **zero purely unrelated kinds** under the question's conjunction: no kind has both a different category/endpoint family and no shared parent mechanism.

| Top kinds ranked by disjoint HB | Events | Event coverage | HB | HB coverage |
|---|---:|---:|---:|---:|
| 1 | 62 | 4.56% | 31,694,462 | 14.55% |
| 4 | 248 | 18.24% | 126,777,848 | 58.19% |
| 8 | 496 | 36.47% | 198,613,528 | 91.16% |
| 12 | 520 | 38.24% | 210,882,352 | 96.79% |
| 16 | 544 | 40.00% | 217,834,192 | 99.98% |
| 24 | 1,360 | 100% | 217,883,968 | 100% |

The first eight kinds are the four proof variants at outer Sheaf and functor levels on the `NatTrans.app → Functor.map` route. The base `ModuleCat` level contributes most events (816/1,360) but only 0.023% of HB. The distinction between a large number of typed expression classes and a small number of structural cost mechanisms is therefore material.

## Validation and files

The selected event set joins every frozen call by root, call, operand hashes and disjoint HB across qlhg and hgpf. It has exactly 1,360 rows and sums to 217,883,968 HB. The proof-key replay uses the pinned DCC source and matching dependency manifest, and runs one Lean process; its instrumented type checks consume additional heartbeats, so its HB is not used as a cost measurement. The [replay control](hgeq/replay-control.txt) records its root result, operand hashes and recursive calls. The first replay produced all selected keys but exceeded its heartbeat ceiling later in the root; a higher-ceiling replay was used to validate the result and key stability. The complete pair DAG and replay keys are in the [checksum archive manifest](hgeq/CAPTURE-SHA256.tsv). No consumer edit, commit or push is part of this analysis.
