# DCC intrinsic comparison cost and contextual repetition

## Verdict and measurement boundary

**Verdict: mechanism 3, both at different levels, with contextual recurrence dominating the aggregate.** A fresh isolated `Quot.lift` pair costs about 198.9 million Kernel heartbeats (HB), and the original β source/target object pairs can each cost about 51.33 million HB. The φ naturality proposition and each h equality-map branch cost about 25.66 and 32.08 million HB, respectively, as inclusive subtrees. Yet no literal terminal comparison is remotely that expensive: the largest terminal exclusive frame in the complete four-map census is **22 HB**. The large intervals consist of many dependent comparisons. Across four maps, three recurring `Preadditive.homGroup` category/instance families, with different endpoint objects and contexts, own **679,285,312 of 680,131,516 HB** by disjoint exclusive attribution.

The frozen unchanged consumer import was reverified from fresh `.olean` files: declaration **721,865,781 Kernel HB**, final DefEq **718,647,936 HB**, **43,909,377** recursive calls, maximum depth **116**, and root expression hashes **1400702302 / 2936456747**. These are **root-exclusive** reference figures. The complete observer census reproduced the four original map-root charges exactly. All following tables label **root-exclusive**, **inclusive**, **cold-replay**, **warm-replay**, or **context-aligned** results. Parent inclusive intervals are never added to descendants.

The full compressed streams, replay logs, observer source/build provenance, and checksums are retained in the round archive. Bounded tables and SHA256 manifest are in [`dccic/`](dccic/). The new observer only recorded comparison events and executed isolated replay checks; it did not change Kernel decisions or reducibility hints. Each Lean process used `timeout 3600`, `LAKE_JOBS=8`, and the disk guard. At most three experimental Lean processes ran concurrently. The root disk reached the 89% stop threshold during late type capture; no further Lean processes were started after that check.

## A. Complete disjoint census

| Map root | Original operand role | Recursive comparison events | Root-exclusive HB | `homGroup` owned HB | Other HB |
| --- | --- | ---: | ---: | ---: | ---: |
| M1 | `U_L.map f` versus `U_R.map f` in the left map-comp side | see complete stream | 218,155,978 | 217,883,968 | 272,010 |
| M2 | mapped composite `(f.1 ≫ g.1, f.2 ≫ g.2)` in the left side | see complete stream | 205,321,082 | 205,067,264 | 253,818 |
| M4 | `U_L.map g` versus `U_R.map g` in the right composition | see complete stream | 153,991,722 | 153,800,448 | 191,274 |
| M3 | `U_L.map f` versus `U_R.map f` in the right composition | see complete stream | 102,662,734 | 102,533,632 | 129,102 |
| **Sum, disjoint map roots** | | **41,554,744** | **680,131,516** | **679,285,312** | **846,204** |

The four roots are disjoint descendants of the final DefEq; its remaining **38,516,420 HB** lies outside them. The full census has **21,940,805 distinct left/right expression-hash pair proxies** and **19,613,939 subsequent proxy occurrences** (4,372,923 proxy groups recur). Those subsequent rows account for **45,727,407 root-exclusive HB**, but hashes omit types and local context; these are **not** established exact Kernel-key repeats. The observer's literal maximum comparison exclusive frame is **592 HB** (`AddHom.toFun`, a nonterminal node); the maximum terminal exclusive frame is **22 HB** (`CategoryTheory.Quotient.as`). For example, M3 terminal call 38028502 has operand hashes **1616394029 / 1284812314**, and M4 call 29404055 has **3358961826 / 2050552477**; each returns after **22 root-exclusive HB**. Their full Exprs were not separately serialized, so their head/hash identities mark the terminal expression-capture boundary. The complete stream, [`census-summary.json`](dccic/census-summary.json), [`top-exclusive-events.tsv`](dccic/top-exclusive-events.tsv), and [`top-terminal-events.tsv`](dccic/top-terminal-events.tsv) support these distinctions.

## B. Expanded pairs and readable operands

Write `Sh_i := Sheaf J (ModuleCat R)`, `HC_i := HomologicalComplex Sh_i`, `H_i := HomotopyCategory Sh_i`, and `Q_i := Quotient(HC_i, homotopic)`. The subscript `i` means the captured left or right category and instance expression, not an identification of the two. Let `G_i : Q_i ⥤ H_i` be the captured quotient-to-homotopy functor. For each map `j`, the six *elaborated* lift arguments are carrier `α_ij`, quotient relation `r_ij = HomRel.CompClosure homotopic`, target Hom `β_ij`, representative map `φ_ij`, compatibility proof `h_ij`, and quotient input `q_ij`. Its readable type is:

```lean
@Quot.lift α_ij r_ij β_ij
  (φ_ij : α_ij → β_ij)
  (h_ij : ∀ a b : α_ij, r_ij a b → φ_ij a = φ_ij b)
  (q_ij : Quot r_ij) : β_ij
```

The actual `q` Expr infers syntactically to a Hom in `H_i` and is definitionally accepted as the quotient input. M1 and M3 use `f.1 : X.1 ⟶ Y.1`, M2 uses `(f ≫ g).1 : X.1 ⟶ Z.1`, and M4 uses `g.1 : Y.1 ⟶ Z.1`. The β operand on each side is a dependent Hom **between the captured quotient-to-homotopy functor objects**:

```lean
β_i,j := G_i.obj (Quotient.as source_j) ⟶
         G_i.obj (Quotient.as target_j)
```

For M1 the source endpoint comparison is precisely `G_L.obj (Quotient.as X.1)` versus `G_R.obj (Quotient.as X.1)`; the target uses `Y.1`. Their complete inferred types are the side-specific object category Exprs with hashes **611983532 / 921862822**. The full M1 `Quot.lift` result types are **exactly the captured β Exprs**, hashes **4193529003 / 153009073**. Its `φ` types have hashes **1767149552 / 1548383104** and are the captured `α_i → β_i` functions. The h proof types have hashes **3828613434 / 3857722065** and instantiate `∀ a b, r_i a b → φ_i a = φ_i b`; proof irrelevance compares their proposition types, including the exact β pair. The full side-specific Exprs, their inferred types, universe levels, quotient relations, proof terms/types, and local declarations are indexed by [`selected-block-index.tsv`](dccic/selected-block-index.tsv) and [`type-block-index.tsv`](dccic/type-block-index.tsv), with the complete serialized blocks in the archive. The prior [β/h/φ report](EXPERIMENTS-DCC-QUOTLIFT-BETA-H-PHI.md) supplies a second independent reading of these same M1 operands.

| Map | `Quot.lift` original Expr hashes L/R | Lift inclusive HB | β disjoint child | φ disjoint child | h disjoint child | Other lift frame |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| M1 | 3888815401 / 376737893 | 198,901,466 | 102,657,939 | 32,081,215 | 64,162,225 | 87 |
| M2 | 3889077631 / 1324842006 | 198,901,311 | 102,657,822 | 32,081,152 | 64,162,213 | 124 |
| M4 | 1886660880 / 3135188916 | 147,572,367 | 51,328,958 | 32,081,118 | 64,162,213 | 78 |
| M3 | 1801238286 / 885041999 | 96,243,395 | included in 98-HB residual | 32,081,084 | 64,162,213 | 98 |

These are **inclusive** original-root lift and direct-child costs. The β/φ/h children are disjoint *inside each lift*; no lift is added to its map-root total. M1's two β endpoint pairs cost **51,328,963 / 51,328,865 HB**; M2's cost **51,328,929 / 51,328,865 HB**. M4's remaining expensive β endpoint costs **51,328,929 HB**. Each endpoint enters `Functor.obj`/`Quotient.lift`, then dependent functor-map proof and `HomologicalComplex.mapBifunctorMap` comparisons. The other endpoint work in M4 and both endpoint checks in M3 return without another deep β branch in this original order.

The φ `NatTrans.mk` comparison splits into a representative-data lambda of **6,417,389 HB** and a naturality proposition of **25,663,592 HB** in M1; the same charges recur within small frame variation across M2/M4/M3. The naturality proposition compares an `Eq` whose dependent Hom type costs **12,831,634 HB** and whose two composition endpoints cost **6,415,947 HB each**. h compares `φ a = φ b` by proof irrelevance; its two disjoint `Functor.map` operands cost **32,081,086 HB each** in M1 and about **32,081,080 HB** each in the other maps. The two branches differ in the final representative morphism. These are expensive **expanded exact pairs**, not 32-million-HB terminal leaves.

For every selected high-cost anchor, [`largest-child-paths.tsv`](dccic/largest-child-paths.tsv) gives the root-to-terminal highest-inclusive-child chain, and [`expansion-sibling-tree.tsv`](dccic/expansion-sibling-tree.tsv) retains every sibling at each chain level with parent, child-kind, strategy, heads, hashes, inclusive and exclusive HB. The complete comparison stream gives the reduction steps between those rows. The chosen **1,000-HB exclusive threshold** selects no individual frame; the listed β, φ, h, lift, and hom-group anchors were expanded because their inclusive subtrees are expensive. Selected full Expr/type captures attach at the original anchors. For unselected terminal nodes the census retains hashes and heads rather than full Expr serialization; that is the exact expression-capture boundary. The terminal chains end in 1–22-HB comparisons. Raw Expr and complete inferred type blocks exist for the M1 lift, both β endpoints, φ, h, and a representative hom-group occurrence. M2 and M4 full lift/β/φ/h inferred type blocks were captured and indexed separately. M3's selected Exprs and full local contexts were captured, but its new full-type stream remained empty when the 89% disk guard stopped the run; the prior four-map round retains bounded M3 type skeletons and hashes. That is the exact M3 type-expansion boundary.

## C. Contextual `Preadditive.homGroup`

The observer records exact left/right `Lean.Expr` pair identity, local-context digest, universes, category, category instance, preadditive instance, source object, target object, parent call, and original-map site. Every occurrence is an exact pair distinct from every other occurrence; there are **zero proven exact-pair repeats** among the **4,240** occurrences. Their source/target endpoint pairs are also all distinct. The alpha pass canonically renames local free variables while retaining constants and instance arguments; it yields **1,264 alpha hash-pair proxies** and **2,976 subsequent proxy occurrences**, accounting for **426,172,472 HB** after first proxy representatives. This is contextual similarity, not a proven cache saving: it does not identify full inferred types or canonical local-context types, and hash equality is weaker than Expr equality.

| Contextual family, same category on both sides | Category Expr hash | Category instance hash | Preadditive instance hashes L/R | Occurrences | Disjoint HB |
| --- | ---: | ---: | --- | ---: | ---: |
| Sheaf category over `ModuleCat R` | 2526675180 | 51099227 | 3131705956 / 991138420 | 848 | 433,498,448 |
| Functor category | 892398056 | 2400438443 | 518786940 / 518786940 | 848 | 245,631,680 |
| `ModuleCat R` | 3034162 | 482190634 | 1695594891 / 1695594891 | 2,544 | 155,184 |

All three occur in M1, M2, M4, and M3, with **1,360 / 1,280 / 960 / 640** total hom-group occurrences respectively. The first Sheaf occurrence at call 589988 has source object hashes **2799271706 / 1225765834**, target hashes **458039783 / 2884824375**, original inclusive **801,044 HB**, and disjoint owned subtree **511,201 HB**. Its inferred type is `AddCommGroup (Quiver.Hom (Sheaf J (ModuleCat R)) source target)` with separate L/R endpoint functor objects; the full type and 18-declaration local context are in the type and selected-expression blocks. [`hom-contextual-occurrences.tsv`](dccic/hom-contextual-occurrences.tsv), [`hom-alpha-groups.tsv`](dccic/hom-alpha-groups.tsv), and [`hom-category-summary.tsv`](dccic/hom-category-summary.tsv) give all rows and group charges. The parent call joins each occurrence to the complete census ancestry, including β endpoint, φ data/naturality, h left/right, and other map paths.

## D–E. Isolated cost and typed argument perturbation

Each probe creates a fresh checker in the saved local context at the original call, then repeats the exact pair in that checker and compares the left Expr with itself in a separate fresh checker. All results below are **cold-replay** or **warm-replay**, never original-root charges. The original-root lift intervals above are lower in M4/M3 because earlier comparisons in the same declaration populated reusable descendants.

| Lift | Original-root inclusive HB | Cold replay HB | Immediate warm replay HB | Identical frame HB |
| --- | ---: | ---: | ---: | ---: |
| M1 | 198,901,466 | 198,903,973 | 1 | 1 |
| M2 | 198,901,311 | 198,904,148 | 1 | 1 |
| M4 | 147,572,367 | 198,903,973 | 1 | 1 |
| M3 | 96,243,395 | 198,903,973 | 1 | 1 |

M1's type-preserving one-argument substitutions replace only the named left argument with the corresponding right argument, hold the other five arguments fixed, and recompare to the original right lift in a new checker. Each replacement passed inferred-type definitional equality, and the observer recorded its first structural divergence path. Replays are independent fresh-checker measurements.

| Changed argument | Cold HB | Δ from M1 cold HB |
| --- | ---: | ---: |
| none | 198,903,973 | 0 |
| `α` | 198,903,973 | 0 |
| `r` | 198,903,953 | −20 |
| `β` | 198,903,999 | +26 |
| `φ` | 166,822,886 | −32,081,087 |
| `h` | 134,741,749 | −64,162,224 |
| `q` | 198,903,958 | −15 |

Replacing φ or h removes approximately that argument's original-root subtree, while replacing α, r, β, or q changes only a small frame charge. This locates the deep independent φ/h paths, though β remains costly through dependent result types and other arguments. The first M1 β perturbation attempted in a multi-perturb process hit the declaration cap after prior probes; its incomplete row was discarded and replaced by the successful separate β process. The six valid typed results and divergence paths are in [`argument-perturbations.tsv`](dccic/argument-perturbations.tsv); source replay rows remain checksummed in the archive.

## F. Four-map structural matrix and cost decomposition

[`four-map-structural-matrix.tsv`](dccic/four-map-structural-matrix.tsv) lists each map's lift, β source/target, φ data/naturality, and both h branches. Columns include original expression-hash pair, parameter path, structural family, the union of category/instance identities observed within that map, terminal chain head, exclusive frame HB, inclusive subtree HB, contextual role count, and cache behavior. The hom occurrence table gives the specific category/instance and endpoint identity at each call. Empty β branch rows record an original-order early return and are included in the lift's residual rather than assigned a fabricated cold cost. Original M1 and M3 lift keys differ despite type-preserving FVar alignment making their serialized operands equal in a separate **context-aligned** replay. The prior [four-map report](EXPERIMENTS-DCC-FOUR-MAP-DEEP-DIVE-AND-CACHE.md) records that alignment and exact successful cross-map cache hits; structural resemblance alone is not reported as a Kernel cache hit here.

An additive decomposition of the **680,131,516 root-exclusive map HB** is:

| Disjoint bin | HB | Meaning |
| --- | ---: | --- |
| First occurrence in each of the three hom-group category/instance families | 800,936 | One chosen intrinsic representative per contextual family |
| Remaining distinct exact hom-group pair occurrences | 678,484,376 | Related family instantiations with different objects/contexts; includes their descendant frames |
| Proven exact hom-group pair repeats | 0 | No such repeats observed |
| Outside all hom-group-owned subtrees | 846,204 | 783,339 inside other lift work; 62,865 outside lifts |
| **Total** | **680,131,516** | Each exclusive comparison frame counted once |

The first-representative choice is a bookkeeping convention, not an estimate that all later family instances could be cached away. Conversely, the **1-HB warm exact replays** show genuine reuse of an already compared exact pair within one checker. The independent cold costs show large intrinsic work for the complete lift pair; the original-root census shows that work distributed over many small terminal frames and recurring dependent Hom, functor-map, `NatTrans`, and composition contexts. This satisfies the plan's **mixed (3)** criterion while making contextual repetition the dominant aggregate mechanism.

## Limits and reproduction

The complete census records hashes, heads, parent paths, depth, strategy, and HB for all four map roots. Full expression, inferred type, and local-context serialization is restricted to selected anchors; a complete 41.5-million-event Expr/type dump would exceed the resource budget. The exact stopping boundary for every other branch is its terminal census row plus the selected-anchor chain. Alpha groups are hash proxies; only original Expr-pair identity and observed successful cache hits are treated as exact. Type inference probes are separate executions and are not used to alter original-root costs. The archive manifest records SHA256 and byte sizes of the full captures. No prior DCC directories were modified, and no commit or push was made.
