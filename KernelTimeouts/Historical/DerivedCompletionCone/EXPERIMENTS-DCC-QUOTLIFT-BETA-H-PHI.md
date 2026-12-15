# DCC Quot.lift: exact maps, β, h, and φ

## Scope and baseline

Pinned Lean 4.33.1, Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11cda51a86af692955474`, consumer `9ba4d01f55cd864882a84a5f566d52ef44c2d389`. Fresh consumer `.olean` files reproduced the unchanged root: **721865781 Kernel HB** for the declaration, **718647936 HB** for the final DefEq, **43909377** recursive calls, maximum depth **116**, result `true`, root hashes **1400702302 / 2936456747**. This is direct original-root evidence. Subsequent inferred-type and selected-operand probes are observational and are not used to revise these costs.

## Gate 0: the exact maps and lift types

Write `Sh_i := Sheaf J (ModuleCat R)`, `H_i := HomotopyCategory Sh_i`, and `M_i := DerivedMonoidal DerivedCategory.Qh (HomotopyCategory.quasiIso Sh_i (ComplexShape.up Int))` only as readable abbreviations for the exact captured side-specific instances. The original left and right functor operands at M1 body event 589679 are both `CategoryTheory.Functor.comp` of the side's `MonoidalCategory.curriedTensor` with its whiskering-right/postcomposition `Functor.obj`. Their original Expr hashes are **2004492512 / 2088646118**, and complete inferred type hashes **2508824493 / 496522872**. The fully elaborated operands and types are the `F_LEFT`, `F_RIGHT`, and `_TYPE` blocks of `gate0-original-map-and-types.txt.zst`; `map-functor-identities.md` gives bounded argument skeletons. The inferred types establish `F_i : H_i ⥤ H_i ⥤ M_i`.

For the original pair arrow `f : X ⟶ Y` in `H_i × H_i`, the exact first-variable map Exprs have hashes **408892472 / 1610745565** and inferred type hashes **4163025024 / 1698866309**:

```lean
F_L.map f.1 : (F_L.obj X.1 ⟶ F_L.obj Y.1)  -- in H_L ⥤ M_L
F_R.map f.1 : (F_R.obj X.1 ⟶ F_R.obj Y.1)  -- in H_R ⥤ M_R
```

The `.app X.2` Expr hashes are **3653115026 / 344979719**, and its type hashes **154638194 / 3735660987**. Its type is `(F_i.obj X.1).obj X.2 ⟶ (F_i.obj Y.1).obj X.2` in `M_i`. The distinct second-variable component `(F_i.obj Y.1).map f.2`, hashes **3843023359 / 3051878691**, has type `(F_i.obj Y.1).obj X.2 ⟶ (F_i.obj Y.1).obj Y.2` in `M_i`, type hashes **2753932946 / 3888443315**. The original body composes those two components. Complete elaborated expressions and types are in the Gate 0 map capture. The ancestry `589679 → 589682 → 1373785 → 1373786 → 1766330 → 1766345 → 1766346 → 1766460 → 1766461` places the expensive lift under the first-variable natural-transformation component; 1766346 is a reduced inner map, distinct from the original `F_i.map f.1` operand.

Original event **1766461** compares complete left/right `Quot.lift` applications, Expr hashes **3888815401 / 376737893**, universes `[succ (succ u), succ (succ (succ u))]`, in the original 12-FVar context. `X`, `Y`, and `f` are `_kernel_fresh.79986`, `.79987`, `.79988`. Each side has the six original arguments, in order:

| Argument | Left Expr hash | Right Expr hash | Original role |
| --- | ---: | ---: | --- |
| α | 2588955071 | 2876154916 | representative `Quiver.Hom` in `HomologicalComplex Sh_i` |
| r | 4130540932 | 3707641319 | `HomRel.CompClosure` of homotopy |
| β | 4193529003 | 153009073 | dependent `Quiver.Hom` in `Quot(HomologicalComplex Sh_i) ⥤ H_i` |
| φ | 3463894679 | 1207182482 | lambda `α_i → β_i` |
| h | 1278249463 | 88440472 | quotient compatibility proof |
| q | 65042416 | 3696737451 | original `f.1 : Quot r_i` |

The complete original applications are `LEFT`/`RIGHT` in `gate0-lift-exact.txt.zst`, with serialization checksums in `lift-expression-block-index.tsv`. Their **complete inferred result types** are the original β Exprs, not a guessed signature: `LEFT_TYPE` hash **4193529003**, right hash **153009073**, in `gate0-lift-types.txt.zst`. Every left/right argument inferred type is complete in that archive, indexed in `quotlift-six-argument-types.tsv` and `lift-type-block-index.tsv`. The bounded instantiated reading is:

```lean
α_i := (Quotient.as X.1 ⟶ Quotient.as Y.1) -- in HomologicalComplex Sh_i
r_i := HomRel.CompClosure (homotopic ...) : α_i → α_i → Prop
β_i := (G_i.obj (Quotient.as X.1) ⟶ G_i.obj (Quotient.as Y.1))
       -- in Quot(HomologicalComplex Sh_i) ⥤ H_i
φ_i : α_i → β_i
h_i : ∀ a b : α_i, r_i a b → φ_i a = φ_i b
q_i := f.1 : Quot r_i
@Quot.lift α_i r_i β_i φ_i h_i q_i : β_i
```

`G_i` denotes the *captured* functor operand in β. Ellipses and these short aliases omit full side-specific category/instance interiors; the cited original serialized Exprs contain all of them. In particular, β is a Hom **between functors** in the quotient-to-homotopy functor category, not a Hom in derived `M_i`.

## β: dependent Hom endpoints

The original β `Quiver.Hom` comparison 1766479 costs **102657939 HB inclusive**, **6271926** recursive calls. Its source object pair at 1766493 has hashes **102334794 / 2456808489** and costs **51328963 HB**; its target object pair at 4902456 has hashes **2843330359 / 2928478317** and costs **51328865 HB**. These are the exact original pairs serialized in `deep-original-pairs-expressions.txt.zst`. Readably they are `G_L.obj (Quotient.as X.1)` versus `G_R.obj (Quotient.as X.1)`, and the corresponding pair with `Y.1`. The two pairs have identical elaborated application arguments 0–4 on each side; only argument 5 changes from `Quotient.as X.1` (hashes 1668781146 / 1144858267) to `Quotient.as Y.1` (682402676 / 514855200). Their whole Expr hashes and serialized SHA256 digests differ.

The source endpoint partitions into a **38496833 HB** `Functor.obj` comparison, **12832114 HB** `Quotient.lift₂._proof_2` proposition, and **16 HB** frame. The target partitions analogously into **38496800**, **12832050**, and **15 HB**. A separate strategy probe shows each initial `Functor.obj` abbrev pair becomes a side-specific `Quotient.lift` pair in 2 HB, then the regular-height-5 lift frame accounts for **51328952 / 51328855 HB**. Within the functor-object branch the original tree reaches `Functor.map₂HomologicalComplex._proof_5` (**19247668 HB**) and `HomologicalComplex.mapBifunctorMap` (**6417361 HB**), with proof irrelevance and dependent equality endpoints. Those descendants are nested inside 38.497M, not additional charges. β's two top-level endpoint children leave **111 HB** of frame, explaining **99.999892%** of its inclusive charge. The exact endpoint inferred category type hashes are **611983532 / 921862822** on both endpoints. The independent frame details and object types are indexed in `quotlift-beta-strategy-frames.tsv` and `quotlift-beta-type-and-category.tsv`.

## φ: representative map and naturality

The original φ argument 8038405, Expr hashes **3463894679 / 1207182482**, costs **32081215 HB inclusive**. Its full inferred function types have hashes **1767149552 / 1548383104** and are captured in the lift-type archive. Its binder consumes a representative complex arrow in α and produces the β natural transformation. The path `Functor.map → Functor.whiskerRight → NatTrans.mk` reaches constructor event 8038413 (**32081041 HB**). Its disjoint data lambda 8038439 costs **6417389 HB**; the naturality proof proposition 8430594 costs **25663592 HB**; only 60 HB is constructor frame. The data lambda expands `HomologicalComplex.mapBifunctorMap` at the bound arrow.

Proof irrelevance skips the naturality proof value. Its full inferred proposition type has hashes **151412117 / 4194285912** in the type archive. The proposition opens `Eq` event 8430607 (**25663541 HB**), whose exact type argument hashes are **1055532305 / 2563174736** and whose two `CategoryStruct.comp` endpoint pairs have hashes **3208196042 / 1847855538** and **2481492504 / 2172331704**. The disjoint Eq children are a dependent Hom type (**12831634 HB**) and two naturality-square composition endpoints (**6415947 HB each**), plus **13 HB** Eq frame. These are the reason the proposition takes about four times the data lambda's work. The exact proof/Eq Exprs, including both equality paths, are archived in the selected-pair stream; `quotlift-phi-naturality-proposition.md` gives their bounded square. φ's disjoint data/proposition children explain **99.999271%** of its charge, leaving **234 HB** of outer frames.

## h: compatibility proposition

The original h proof values have hashes **1278249463 / 88440472**. The full left/right inferred proposition types have hashes **3828613434 / 3857722065** and are argument-4 blocks in the lift-type archive. Event 9998477 explicitly selects `proof_irrelevance`, so the proof bodies are skipped. Its proposition quantifies over two representative arrows and their `HomRel.CompClosure homotopic` witness, and compares `φ a = φ b`. The proposition `Eq` event 9998490 costs **64162186 HB** of h's **64162225 HB** inclusive charge.

The original `Eq` type argument is **exactly β**, hashes 4193529003 / 153009073. A focused probe at the original h `Eq` independently inferred the full type of *each* map operand: both are the exact β Expr pair, with left/right full type serialization SHA256 **2bec7a7f… / cff1823f…**, identical to the Gate 0 β type blocks. Its two equality-map pairs, events 9998493 and 11958528, have hashes **1358143332 / 751899887** and **1547242191 / 3738249604**, respectively. Their fully elaborated `Functor.map` Exprs are in the selected-pair archive. Original application arguments 0–6 are identical between branches on each side; only final morphism argument 7 differs (hashes 4253672940 versus 683977121). Each branch costs **32081086 HB** and exposes a **25663592 HB** naturality proof proposition and a **6417389 HB** representative data lambda, leaving 105 HB of map frames. The map body path and cost pattern match φ's representative map construction, but exact cross-argument identity must come from a cache key or type-preserving substitution, not from equal costs. The two disjoint equality endpoints explain **99.999917%** of h, with **53 HB** remaining.

## Cross argument and cache

The original comparison chronology is β → φ → h. The major β endpoint pairs, h equality-map pairs, and φ constructor/data/proposition pairs have distinct original hashes. The β source/target pairs share exact functor arguments except their final quotient object; the h map pairs share exact functor arguments except their final representative arrow. h and φ follow the same `mapBifunctorMap` plus naturality proof construction, with distinct full parent pairs. The original h `Eq` type argument is the exact β pair, and its map operands independently infer to byte-identical β types. See `quotlift-beta-h-phi-expression-matrix.tsv` for hashes, categories, context, and ancestry.

The original six argument pairs were replayed in fresh checkers at the saved 12-local context. All four batch context lines have identical SHA256 `cdd2944c9f49eb291bda6337e9f48ad5ced33a7421e8bb970ca6ef590f46ba0b`. These are **cold-replay** and **warm-replay** measurements, not original-root charges:

| Replay | β HB | h HB | φ HB |
| --- | ---: | ---: | ---: |
| Each first in a fresh checker | 102660418 | 166822870 | 134741554 |
| After β | -- | 64162383 | 32081246 |
| After h | 1 | -- | 32081088 |
| After φ | 163 | 64162387 | -- |

The complete `β→h→φ` sequence costs **198903889 HB** and reverse `φ→h→β` **198903942 HB**, a 53-HB difference. Cold h and φ each revisit about 102.66M HB of β-dependent work; their warm costs return near the distinct 64.162M and 32.081M original-root intervals. `h→β` hits the whole exact β key and completes β in 1 HB. `φ→β` costs 163 HB because endpoint descendants were cached but the whole β key was not logged as a direct hit. The 57 first-hit records from the eleven required sequences in `quotlift-cache-events.tsv` give exact key hashes, first recorded source call, later hit call, and context hash. In `β→h`, the whole β pair **4193529003 / 153009073** was inserted at replay call 26463223 and hit at h proposition call 32735446; 14 nested β object/proof keys were also logged. `β→φ` logged 14 nested β keys. h and φ share a few quotient-lift/functor-object descendant keys, while no full h-map or φ-lambda parent pair was logged as a cross-step hit. Nested source costs must not be summed into a saving. The logger records only the first hit per exact key in each sequence; subsequent hits may be present without another event row. A targeted repeat of `φ→h→β`, listed separately in the same event table, records h's insertion of the complete β key at replay call **9998708** (a 176-HB nested comparison) and the final β hit at **13918796**. Thus h computes or certifies the β type in its proposition even after φ has populated endpoint descendants; the final β comparison is then one successful lookup.

## Bounded M1 residual and §12 answers

The two other disjoint M1 regions are `Equiv.proj`/`ShrinkHoms`/`Small` at 589683 (**12833538 HB**) and localization/`Equiv.invFun`/Hom at 1373787 (**6419100 HB**). They total **19252638 HB**, **8.825171%** of M1, and do not overlap the 198901466 HB lift interval. Together with the lift they leave **1874 HB** of enclosing M1 frame. The original M1 comparison takes a `second_whnf` route, so assigning those two intervals uniquely to the printed first or second component remains Unknown; the lift itself is fixed to first-coordinate input `f.1`. See `m1-non-quotlift-residuals.md`.

§12 A-B: the exact side-specific `F_i`, first map, evaluated component, second map, six-argument lift applications, and complete inferred types are frozen in the Gate 0 captures. §12 C: disjoint original descendants explain over 99.999% of each β, h, and φ charge; the mechanisms are dependent endpoint objects, proof-type equality maps, and `NatTrans.mk` naturality/data, respectively. §12 D: the original parent pairs differ; shared construction ancestry and the exact β type relationship are established, while exact cache reuse is stated only where the ordered replay key ledger proves it. No change to Kernel decisions or reducibility hints was made.

All heartbeat totals here are same-root inclusive unless explicitly called a disjoint partition or frame. Cold/warm replay and type-probe measurements use their own labels and are never added to the unchanged-root partition. No context-aligned substitution was needed. The auxiliary `deep-descendant-pairs-expressions.txt.zst` has nine complete selected left/right pairs but an incomplete trailing local-context block after interruption. A focused clean repeat `deep-h-last-context-expressions.txt.zst` reproduces its last pair byte for byte and captures all fifteen local types. Two earlier zero-output type probes were excluded after a FVar-context mismatch; the corrected captures are complete. Only closed blocks are cited; their digests are in the public indexes. The public `dccql/CAPTURE-SHA256.tsv` maps archived data to checksums. Every public artifact is bounded; the complete original Exprs remain in the archive.
