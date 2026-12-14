# M3 and M4: composite of two maps

## Captured parent and mathematical types

The unchanged-cost root compares event `27835600`, an application of
`CategoryTheory.CategoryStruct.comp` on each side. Original expression
hashes are `450188818 / 368683228`. The full original Lean Exprs and
14-local context are in the frozen archive block with call `27835600`;
its uncompressed SHA-256 is
`e59d7ed42f0aa2142aa39fcf9711e236275c95283a1dc1578ffc90e595c50ecc`.
The exact direct outer arguments `5` (M3) and `6` (M4) have also been
split from that serialized Expr into four compressed L/R archive
slices; `original-operand-slices.tsv` records each slice's SHA-256,
uncompressed size, and argument index. These are verbatim embedded
subtree text, with ancestor closing parentheses possibly retained at
the end; no Lean term was reconstructed for this extraction.
The side-specific category, localization, and derived monoidal instances
are expanded in that capture. The following equations use `F_L/F_R` as
the *actual side-specific captured curried tensor functors*, not as
replacement expressions in any measurement. `H_i` is the captured
homotopy category, and `M_i` is its captured derived monoidal target.

```lean
-- Left:  CategoryStruct.comp M_L _ (U_L.map f) (U_L.map g)
CategoryStruct.comp M_L _
  ((F_L.map f.1).app X.2 ≫ (F_L.obj Y.1).map f.2)
  ((F_L.map g.1).app Y.2 ≫ (F_L.obj Z.1).map g.2)

-- Right: CategoryStruct.comp M_R _ (U_R.map f) (U_R.map g)
CategoryStruct.comp M_R _
  ((F_R.map f.1).app X.2 ≫ (F_R.obj Y.1).map f.2)
  ((F_R.map g.1).app Y.2 ≫ (F_R.obj Z.1).map g.2)
```

For each side `i`, the whole comparison has dependent type
`((F_i.obj X.1).obj X.2) ⟶ ((F_i.obj Z.1).obj Z.2)` in `M_i`.
`X,Y,Z : H_i × H_i`, `f : X ⟶ Y`, and `g : Y ⟶ Z` are the
last five of the 14 captured locals. The full inferred Type Expr for
event `27835600` is retained in the frozen type-probe archive; its
type hashes are `3988908476 / 2942411446` in that separate probe.
That type probe changed later heartbeat counts, so its type hashes are
not original-root pair hashes.

The exact free-variable names in this captured proof context are
`X = _kernel_fresh.1493632`, `Y = _kernel_fresh.1493633`,
`Z = _kernel_fresh.1493634`, `f = _kernel_fresh.1493635`, and
`g = _kernel_fresh.1493636` (local indexes `9` through `13`).
The first nine indexes are `0=C`, `1,2=instances`, `3=J`, `4=R`,
`5=instance`, `6=I`, `7=K`, and `8=ambient Y`; the complete local Type Exprs
and side-specific instances are preserved in the frozen block.

## Exact branch identification

The original outer argument `5`, M3 (`U.map f`), has hash pair
`2713183096 / 3587179705`. Argument `6`, M4 (`U.map g`), has
`1344867263 / 106061585`. These hash pairs recur as logged
composition events `37636277` and `28227663`, respectively, after
localization reduction; hash agreement alone is not a proof of
Expr identity. The full nested expression pair is event
`27835602` (`3071864536 / 3814107919`). Its two direct disjoint
children are not whole map calls: they are `DFunLike.coe` comparisons
of its localized morphism arguments. Child `27835603` (160,408,647
same-root inclusive HB) is argument `7` and contains M4. Child
`37636262` (102,662,975 same-root inclusive HB) is argument `6` and
contains M3. The Kernel compares the second localized morphism first.

An independent scan of the full original `27835600` Expr confirms the
outer app-spine mapping: direct argument `5` contains the captured `f`
FVar twice and no `g` FVar on each side; direct argument `6` contains
the captured `g` FVar twice and no `f` FVar on each side. This check
uses the serialized Expr tree, not pretty-printed variable names.

The inner derived compositions compare the two component maps.
For M4, event `28227669` has first-component descendant `28620002`
at 147,573,646 HB and second-component descendant `28227670` at
6,417,914 HB. For M3, event `37636283` has first-component descendant
`38028622` at 96,244,601 HB and second-component descendant
`37636284` at 6,417,971 HB. These descendants are coercions through
equivalences. The exact original component Expr subtrees were split
from the four operand slices and checksummed in
`original-component-slices.tsv`; the four first-component Expr heads
are `NatTrans.app` and the four second-component heads are
`Functor.map`. The reduced `DFunLike.coe` child pairs and their full
inferred Type Exprs were not separately serialized in this bounded
round. Lift argument Type hashes and bounded skeletons are reported
below.

The reduced M4 inner composition pair `28227669` has also been
captured verbatim in the selected-light archive block
`call-28227669.txt.zst` (hashes `377863744 / 3298225537`).
Its 8,198,680,320-byte serialized Expr/context block is retained
compressed and indexed separately; this is same-root observational
Expr evidence, with heartbeat charges taken from the frozen ledger.

The frozen `ARG` ledger gives original component L/R hashes:
M3 first `1609428064 / 3660232432`, M3 second
`852441339 / 1134419417`; M4 first
`1517485179 / 752025806`, M4 second
`1588591447 / 868770722`. These differ from the reduced
`DFunLike.coe` pair hashes in `M3-M4-component-maps.tsv`.

In both inner compositions the Kernel visits the second component
first (child index `7`), then the first component (child index `6`).
The source and target schemata for the original components are:

| Pair | First component | Second component |
| --- | --- | --- |
| M3 | `(F_i.map f.1).app X.2 : (F_i.obj X.1).obj X.2 ⟶ (F_i.obj Y.1).obj X.2` | `(F_i.obj Y.1).map f.2 : (F_i.obj Y.1).obj X.2 ⟶ (F_i.obj Y.1).obj Y.2` |
| M4 | `(F_i.map g.1).app Y.2 : (F_i.obj Y.1).obj Y.2 ⟶ (F_i.obj Z.1).obj Y.2` | `(F_i.obj Z.1).map g.2 : (F_i.obj Z.1).obj Y.2 ⟶ (F_i.obj Z.1).obj Z.2` |

The first component path on both sides proceeds through
`DFunLike.coe`, `EquivLike.coe`, `Equiv.toFun`, `Equiv.invFun`,
`NatTrans.app`, `Functor.map`, `NatTrans.proj`, and `Quot.lift`.
M4 reaches lift `28620133` (147,572,367 HB); M3 reaches lift
`38028749` (96,243,395 HB). Both lift intervals are same-root
inclusive and disjoint. The second component path proceeds through
equivalence coercions, `ShrinkHoms` proof irrelevance, dependent
`Quiver.Hom`, quotient/functor object projections, and graded
homological-complex tensor obligations.

## Mechanism and residual

The two lifts split into quotient codomain Hom, lift function, and
compatibility proof comparisons. M4's disjoint children cost
51,328,958 (`Quiver.Hom`), 32,081,118 (lift function), and
64,162,213 HB (compatibility proposition); frame 78 HB. M3's
logged disjoint children cost 32,081,084 (lift function) and
64,162,213 HB (compatibility proposition); its entire unlogged
remainder is only 98 HB, so its codomain comparison is cheap at
that point. These are original-root charges, not independent replays.
Cache-key evidence is needed before assigning the M3 codomain result
to a particular earlier hit.

The new exact lift capture confirms six application arguments for each
root, indexed `0` carrier `Quiver.Hom`, `1` relation
`CategoryTheory.HomRel.CompClosure`,
`2` codomain `Quiver.Hom`, `3` lift function, `4` compatibility proof,
and `5` quotient input `Prod.fst`. The root pairs are M4
`1886660880 / 3135188916` and M3 `1801238286 / 885041999`.
`M3-M4-quotlift-arguments.tsv` records all twelve exact argument
hash pairs and the disjoint child charges. At each corresponding
argument index, the M3 and M4 hash pairs differ; this rules out
identity of those argument Expr pairs in this original context, while
allowing shared descendants within them. Full left/right lift operands
are in the complete selected lift blocks `call-28620133.txt.zst`
(SHA-256 `aeb1a74d5b4f7c82fe11b56607436885cfda2470df0b7d7390ff1010f91c63e7`)
and `call-38028749.txt.zst`
(SHA-256 `b8cb333a9034514b6e55625b6b5de953e44a25d7f4b3f288b5b90359e97927f7`),
respectively. Full serialized inferred argument Type Exprs were not
captured in these operand blocks.

Bounded M4 and M3 type probes separately inferred each lift's
dependent `Quiver.Hom` result type, with respective hash pairs
`2015471327 / 1376355467` and `2317229452 / 252769001`, and all
twelve argument Type Expr hashes, recorded in the same TSV. Their
archived `ARG_TYPE_SKELETON` rows retain the side-specific
`HomologicalComplex`, `Quotient.as`, and derived-category constructors.
These probes record type structure and hashes, not full serialized
Type Exprs or original-root heartbeat charges.

The dependent argument types can be read from the instantiated lift
signature. For M3 set `(S,T,V,q)=(X.1,Y.1,X.2,f.1)`; for M4 set
`(S,T,V,q)=(Y.1,Z.1,Y.2,g.1)`. On side `i`, let `A_ij` be the
captured `Quiver.Hom` of representative `HomologicalComplex` maps
between the `Quotient.as` objects for `S,T`, let `R_ij` be its
`HomRel.CompClosure`, and let
`B_ij := ((F_i.obj S).obj V ⟶ (F_i.obj T).obj V)` in `M_i`.
The six arguments have type schema `A_ij : Sort`,
`R_ij : A_ij → A_ij → Prop`, `B_ij : Sort`,
`φ_ij : A_ij → B_ij`,
`h_ij : ∀ a b, R_ij a b → φ_ij a = φ_ij b`, and
`q : Quot R_ij`; the lift returns `B_ij`. This schema is derived
from the accepted parent and quotient-lift declaration. The bounded
probe's full side-specific skeletons and hashes remain the measured
type evidence.

The fresh A→B replay charges 218,157,858 then 263,071,741 HB; the
fresh reverse B→A replay charges 378,566,747 then 102,662,828 HB.
Thus B's marginal charge moves by 115,495,006 HB, while A's moves
by 115,495,030 HB. These are cold/warm replay measurements, not
same-root charges.

An additional fresh-checker replay of the exact original M3
(`U_L.map f` versus `U_R.map f`) pair in the same 14-local context
charges **218,157,572 HB** (independent cold replay; hashes
`2713183096 / 3587179705`). In the unchanged full root, the
corresponding mapped-arrow event `37636277` costs **102,662,734 HB**
inclusive, inside the 102,662,975-HB localized branch. The numerical
gap is 115,494,838 HB; it is an order/context comparison, not a
per-cache-key saved-HB total. M3 is independently expensive even
though its original-root marginal charge is lower.

The concurrent A-then-B replay trace has direct successful Kernel
cache-key hits inside B after A (`A` is M2 and `B` is this full RHS
comparison). Selected exact left/right key hash pairs are:

| Key head | L/R hashes | A source event, inclusive HB | B hit event |
| --- | --- | ---: | ---: |
| `Equiv.proj` | `2640607432 / 3034803037` | `14506901`, 12,835,202 | `27835939` |
| `ShrinkHoms.fromShrinkHoms` | `3207183106 / 1332001490` | `14506907`, 6,418,327 | `27835950` |
| `Quotient.as` | `3261905016 / 1157864315` | `14506973`, 6,417,590 | `28620061` |
| `Functor.obj` | `3703280256 / 3817208930` | `14506913`, 6,417,959 | `28620094` |
| `Functor.obj` (M2 lift `beta` descendant) | `3748092000 / 3405791671` | `15683850`, 51,328,963 | `38029111` |
| `Functor.obj` (M2 lift `beta` sibling) | `1615322139 / 3837812854` | `18819813`, 51,328,865 | `31756452` |

These are direct `m_success` hits, not hash-overlap guesses. Several
source intervals are nested, so the table cannot be summed as avoided
work.
The source event IDs here belong to the independent A/B replay tree,
not to the original root. The two 51M keys match original-root M2
`Functor.obj` events `15683521` (51,328,929 HB) and `18819478`
(51,328,865 HB). Several other matching pair keys in the original
root occur under the enclosing `map_comp` proposition's `Quiver.Hom`
sibling, outside the original M2 subtree. A bounded replay ancestry
trace places B hit `31756452` under M4 `Quot.lift` `28620471`, its
codomain `Quiver.Hom` argument-2 child `28620489`, then the hit
`Functor.obj` argument-5 child. B hit `38029111` has the parallel
M3 path `38029087` `Quot.lift` → `38029105` `Quiver.Hom` argument 2
→ `38029111` `Functor.obj` argument 4. Thus the replay's M3 codomain
path directly hits an M2-origin beta-descendant key, supporting the
mechanism for the cheap original-root M3 beta. M4 beta still pays its
other 51.329M-HB `Functor.obj` branch. The nested 38.497M descendants
must not be added to their 51M ancestors.

Three *disjoint* A-source intervals in this fresh replay, the
12,835,202-HB `Equiv.proj` path and the two 51,328,963/51,328,865-HB
`Functor.obj` siblings, total 115,493,030 HB. This lies 1,976 HB
below the observed 115,495,006-HB B order transfer. It is a bounded
origin-interval accounting comparison, not a per-key saved-HB
measurement or a partition of the original root.

A fresh three-step exact replay in the common 14-local context gives
M2 `A` cold 218,157,858 HB, M3 `D` warm 160,408,553 HB, then M4
`E` warm 102,662,767 HB. It directly records a `Functor.obj` key
from A (`3748092000 / 3405791671`, source inclusive 51,328,963 HB)
hit during D; a different key from D
(`2009868878 / 1133739358`, source inclusive 51,328,865 HB) hit
during E; and an A key (`1615322139 / 3837812854`, source inclusive
51,328,865 HB) also hit during E. The source cost of the D-to-E key
was paid in warm D, and the same key arises in an independent cold D
replay. These are direct cache-hit observations in the replay tree;
their inclusive source intervals are not a sum of avoided HB and do
not change the original-root branch accounting.

The pinned `CategoryTheory.Quotient.lift` definition maps a quotient
morphism by `Quot.liftOn hf (fun f => F.map f)` and supplies a proof
from the relation-preservation hypothesis; its quotient Hom is `Quot`
over `HomRel.CompClosure` (`Mathlib/CategoryTheory/Quotient.lean`).
Thus the `phi` comparison is the representative-map function, `h` is
the well-definedness proposition, and `beta` is the dependent target
`Quiver.Hom` type. Under the M4 `beta` child, a `Functor.obj` interval
51,328,929 splits into `Functor.obj` 38,496,800 and
`Quotient.lift₂._proof_2` 12,832,114 HB, plus 15 HB frame.
The M4 `h` child opens by proof irrelevance; its `Eq` proposition
comparison (64,162,174 HB) has two disjoint `Functor.map` children
of 32,081,080 HB each and 14 HB frame. M3's `h` has the same
64,162,213 HB parent and same 32,081,080/32,081,080 HB Eq split.
The lift-function paths expose
`Functor.map₂HomologicalComplex._proof_7` (25,663,592 HB) and a
roughly 6.417M HB sibling, so the function argument's cost is itself
a nested proof-Type and dependent-Hom comparison.

Five pairwise disjoint intervals account for 263,068,393 of the
263,071,705 HB parent: M4 lift 147,572,367; M3 lift 96,243,395;
endpoint path `27835607` 6,416,746; M4 second component
`28227670` 6,417,914; and M3 second component `37636284`
6,417,971. The cost outside the two lifts is 19,255,943 HB; the
three dependent-Hom paths account for 19,252,631 of it. The residual
is 3,312 HB. This partition accounts for 99.9987% of the parent.
Nested proof/type leaves under the lifts have event hashes and costs
above, but not all were serialized as separate Expr blocks.

Within the M4 outer branch, the 12,836,280 HB outside its lift splits
into the endpoint path (6,416,746), second component (6,417,914),
and 1,620 HB of branch frame. Within M3, the 6,419,580 HB outside
its lift splits into the second component (6,417,971) and 1,609 HB
of branch frame. The parent and nested composition frames add 83 HB;
these three frame amounts give the 3,312-HB parent residual.

## Cross-occurrence comparison

M1's mapped-arrow body and M3's `U.map f` pair become structurally
identical after the explicit context substitution M1 `X`
`_kernel_fresh.79986` to M3 `X` `_kernel_fresh.1493632`, M1 `Y`
`.79987` to M3 `Y` `.1493633`, and M1 `f` `.79988` to M3 `f`
`.1493635`. The nine enclosing local declarations and their types
agree under that substitution. The aligned M1 lift `1766461` and M3
lift `38028749` have identical serialized left and right Exprs and
identical Exprs for all twelve argument sides, verified by the
context-alignment repr checksums in `m1-m3-lift-repr-alignment.tsv`.
This is context-aligned identity, not an original-context cache hit:
the original FVars and original root pair hashes differ. It explains
why M3's independent cold map replay (218,157,572 HB) is close to
M1's original 218,155,978-HB map-field charge, despite M3's much
smaller original-root lift charge after preceding work.

M2 and M4 compare different mapped arrows: the M2 quotient input is
`(f ≫ g).1 : X.1 ⟶ Z.1`, while M4's is `g.1 : Y.1 ⟶ Z.1`.
Their full lift roots and each of the six corresponding original
argument Expr pairs differ. Their nested descendant work can still
share exact cache keys; the M2 `Functor.obj` key
`1615322139 / 3837812854` is observed again in the M4-side replay
tree. The full four-occurrence parameter comparison and provenance
are in `four-map-quotlift-argument-matrix.tsv` and
`quotlift-cache-correlation.tsv`.
