# Slow Derived Tensor: cost of one generated `Functor.map` field

## Identity and method

**Direct root evidence.** A fresh Lean 4.33.1 counter process checked the
unchanged historical M0 obligation and returned `true`: root 557,
6,239,533 recursive DefEq calls, depth 95, operand hashes
707426742/65806873. The consumer, Mathlib, and Lean revisions are recorded in
[root-identity.tsv](sdtsm/root-identity.tsv). A second fresh process captured
all 16,938,205 events, with 6,239,533/6,239,533 call coverage, and full
expressions at selected frames. A third fresh counter process recorded the
selected frames' own Kernel exit branches and argument hashes. No theorem,
obligation, reducibility hint, or Kernel decision was changed.

The cost tables below use the complete **unselected** M0 event trace for
mutually exclusive same-root exclusive charges. Full Expr printing in the new
selected trace increases its apparent frame time, so that trace supplies exact
operands and ancestry, not comparative timing. Counter-run and trace-run
absolute times differ with machine load and observer overhead. Independent
child replays are labelled separately and are never added to a root partition.
The unselected cost stream is the previous round's checksummed M0 archive
([manifest](sdtnr/CAPTURE-SHA256.tsv)); its selected-frame reduction is
[published here](sdtsm/selected-events.jsonl). The fresh full streams and
selected Exprs remain in the new external archive, identified by the
[checksum manifest](sdtsm/CAPTURE-SHA256.tsv).

## One map field

**Direct root evidence.** `Functor.mk` call 41 has `map` as constructor
argument 5. Its exact pair is call **56,065**, hashes
**2694535869/1421886623**, three nested lambdas, with
**1,902,386** calls and **24,131.132/7,794.922 ms** comparison/reduction
exclusive in the unselected trace. The fresh Expr capture starts with
`fun X => ...`; after binder opening, the local context has
`X = _kernel_fresh.6854`, `Y = .6855`, and `f = .6856`, alongside the twelve
original declarations. Call 56,066 is its `CategoryStruct.comp` body.
An independent type-only probe on this exact field frame inferred a `forall`
type pair with hashes 3320619743/556090245; full left/right types are in the
type capture. It preserved the root call count but its printing time is not
used in the partition.
[Field paths](sdtsm/map-field-paths.tsv) and the compressed exact operands
preserve the selected Expr identities.
The prior structural probe of these constructor fields counted
565,629/487,437 tree nodes but only 620/501 structural DAG nodes; the pair
was not pointer equal. These are structural counts, not allocation sizes or
the exact opened-frame pointer graph. [Size ledger](sdtsm/expr-size-dag.tsv)
keeps that evidence class separate.

| Disjoint region in call 56,065 | Calls | Comparison ms | Reduction ms |
| --- | ---: | ---: | ---: |
| Lambda/binder setup | 1 | 0.051 | 0.000 |
| Composition head and dependent source | 111,954 | 1,233.482 | 361.531 |
| Outer `NatTrans.app` value path | 1,734,110 | 22,258.326 | 7,253.223 |
| Inner map value path | 56,294 | 638.743 | 179.828 |
| Other composition work | 27 | 0.530 | 0.340 |
| **Total** | **1,902,386** | **24,131.132** | **7,794.922** |

The field type has no separate recursive child under constructor argument 5,
so it has zero charge *inside this partition*. Binder domains likewise have
no child event; the one setup call opens three FVars. Their exact local types
are retained in the selected Expr capture. The earlier independent replay of
the app's inferred Hom type took about 112,002 calls and 0.8 s; that is
**Direct child replay**, not another charge to add here. The
[partition ledger](sdtsm/map-field-partition.tsv) gives disjoint event
intervals.

## First dominant child pair

**Direct root evidence.** The outer `(F.map f.1).app X.2` appears at call
224,335 (hashes 671397566/2410510874). Its underlying `Functor.map` call
224,336 reaches a nested `NatTrans.app` at call **224,449**, hashes
**1235635793/1550037998**, with 1,733,996 calls. That app's immediate
function child is the pair
`NatTrans.proj.0 (F_L.map f.1)` versus
`NatTrans.proj.0 (F_R.map f.1)` at call **224,450**, hashes
**2098151194/2027986070**. It consumes **1,733,994** calls and
**22,257.294/7,252.872 ms**. The object argument `Prod.snd` costs one call.
The projection sources at entry are `Functor.map` expressions with hashes
**1554928452/2227190857**.
Separate type probes infer `Quiver.Hom` for the outer app
(1977821644/2583710189) and nested app
(1333171404/3913795597). These are distinct dependent Hom pairs.

The **first pair that explains the cost through its own arguments** is the
projection-source comparison created at call **224,451**:

```text
Quot.lift (Quiver.Hom ...) (HomRel.CompClosure ...)
  (Quiver.Hom ...) (fun f => ...) (Quotient.lift._proof_1 ...) (Prod.fst ...)
versus the same six-argument constructor with distinct source Functors.
Expr hashes: 2063066496 / 358973348.
```

It takes **1,733,993** recursive calls and **22,257.141/7,252.831 ms**
comparison/reduction exclusive, almost all of the nested app. With a 50%
dominance threshold, its largest immediate child is `Quiver.Hom` argument 2
(hashes 4192850232/1577699198): **894,836** calls,
**11,678.304/3,740.442 ms**. The other material children are the quotient
proof argument 4 (**559,406** calls, **7,023.188/2,320.798 ms**) and the
lambda argument 3 (**279,732** calls, **3,555.460/1,191.568 ms**). The Hom
pair is also the *inferred type* of the selected `Quot.lift` operands:
the separate type probe returned `Quiver.Hom` on both sides with exactly
the argument-2 hashes. Type inference preserved the root call count but its
printing cost is excluded from the cost table. The Hom child becomes a
`NatTrans` type comparison whose two `Functor.obj` arguments
cost 447,413 and 447,399 calls. Proof irrelevance on argument 4 first
compares its proposition types for 559,405 calls; its `Eq` body contains two
279,695-call `Functor.map` branches. The lambda body enters a 279,730-call
`Functor.map` branch through `whiskerRight`. Thus the large subtree is
distributed across dependent Hom, proof type, and function arguments of one
quotient-lift source; it is not the cost of reading a projection field.
[Immediate children](sdtsm/nattrans-app-child-costs.tsv), the
[recursive tree](sdtsm/nattrans-app-recursive-tree.tsv), and the
[underlying map ledger](sdtsm/underlying-functor-map.tsv) contain the event
IDs and exclusive charges. Full left/right Exprs and local declarations are
in the checksummed selected capture. At the selected frame, the context has
the opened `X`, `Y`, and `f` FVars and fifteen declarations.

## Kernel decisions and source

**Direct source/Kernel evidence plus fresh selected-frame outcomes.** At call
224,449, quick equality and cheap WHNF do not settle the pair. Lazy delta
symmetrically unfolds the abbrev `NatTrans.app`, then the abbrev
`MonoidalCategoryStruct.whiskerRight`, and reaches `NatTrans.proj`; neither
projection is a delta candidate. Application congruence compares the function
first. At call 224,450 the paired-projection branch compares its *sources*
before a projected component value. In that source comparison, both
`Functor.map` and `Quot.liftOn` are unfolded to `Quot.lift`; at call 224,451
neither side is delta reducible, both WHNF passes leave the pair in place,
and application congruence visits its six arguments. The fresh outcome log
records `application -> projection -> application` for calls
224,449/224,450/224,451. The selected delta log records `both_delta`, not a
chosen left or right side. [Strategy frames](sdtsm/kernel-strategy-frames.tsv)
give hashes, parent IDs, before/after WHNF heads, and outcomes. The observer
records successful exits and selected delta attempts; it does not record
every failed quick or proof-irrelevance attempt as a separate event.

**Direct declaration evidence.** `Sheaf.monoidalCategory._aux_5` has a
regular-height-13 reducibility hint, type hash 1833256203 and value hash
3622113999. Its value is a component of
`(Localization.Monoidal.tensorBifunctor ...).map f` at `Y`; the full type and
value are in [aux5-declaration.txt](sdtsm/aux5-declaration.txt). At root call
194, `MonoidalCategoryStruct.whiskerRight` exposes the side-specific
`Sheaf.monoidalCategory._aux_5` applications (hashes
2767524639/4059679355) at call 195. That entry costs only 21 calls and
0.237 ms, with the aux application costing 20 calls and 0.209 ms in the
unselected trace. The twelve arguments include site/category/topology,
providers, proofs, and four whisker inputs. This establishes the source of
the higher-order map component and a cheap transmission entry; it does not
attribute the 1.7-million-call subtree to the projection itself. The distinct
`MorphismProperty.instCategoryLocalization._aux_5` is a downstream
localization composition and is recorded separately.
[Aux ledger](sdtsm/whiskerRight-aux5.tsv) gives the root path.
The canonical/shortcut `MonoidalCategory` mismatch remains the established
producer from the prior rounds; `whiskerRight` transmits it here. The exact
occurrence of the two instantiated `_aux_5` values after all quotient-lift
reductions is not separately isolated, so the 1.7-million-call charge is
assigned to the observed `Quot.lift` pair and its children, not to `_aux_5`.

## `map_comp` validation and verdict

The standalone map has one outer component and one inner map. In the same M0
root's `map_comp` RHS, the two transported maps use opened
`g = _kernel_fresh.249637` and `f = .249636`, each with seventeen local
declarations. Their **same-root**, mutually exclusive charges are
1,398,945 and 895,554 calls, while independent replays of each take about
1,902,432 calls. Their opposite-side partners and opened FVars differ; the
measured success-cache hit fractions are both about 18.6%. The precise cause
of every difference in root charge is **Unknown**; the replay counts cannot
be substituted into the same-root partition. The LHS has one transported map
over the composite morphism; the RHS has two plus a cheap final composition.
This is validation of the single-map pattern, not a total-cost claim.
[Validation ledger](sdtsm/mapcomp-validation.tsv) retains the contexts and
cache counts.

**Section 12 verdict: met for the dominant mechanism.** One generated map
field spends 1,734,110 of its 1,902,386 calls in the outer app path. The
nested app compares its projection function, the projection branch compares
the underlying quotient-lift source, and application congruence then spends
1,733,993 calls across that source's dependent Hom, proof type, and lambda
arguments. This is an observed comparison mechanism, not a Kernel-defect
claim. Exact inferred types and structural DAG sizes for every internal
frame, and a causal allocation of the unequal RHS `map_comp` charges, remain
open; the [hypothesis ledger](sdtsm/hypotheses.tsv) labels those limits.
