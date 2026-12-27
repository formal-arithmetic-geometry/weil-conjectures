# Representative call 1766769: the complete path

Position is the argument of the parent (from 0). `-1` means that the kernel first unfolded or reduced a side. All heads are equal on both sides unless two are shown. Steps are inclusive, so they must not be added.

| Call | Position | Statements of two proofs | Head / number of arguments | Steps | Note |
|---:|---:|:-:|---|---:|---|
| 1 | -1 |  | `forall` | 718,647,938 |  |
| 24 | -1 |  | `Limits.Cone/5` | 718,647,862 | the final conversion |
| 34 | 4 |  | `Functor.comp/8` | 718,647,833 | P3 enters here, inside `tensorLeft` |
| 35 | 7 |  | `MonoidalCategory.tensorLeft/4` | 718,647,817 |  |
| 36 | -1 |  | `Functor.mk/8` | 718,647,766 |  |
| 42 | 4 |  | `fun` | 718,643,484 |  |
| 44 | -1 |  | `MonoidalCategoryStruct.tensorObj/5` | 718,643,482 |  |
| 45 | -1 |  | `Functor.obj/6` | 718,643,372 |  |
| 46 | -1 |  | `Functor.obj/6` | 718,643,269 |  |
| 47 | -1 |  | `proj:Functor.0(Functor.totalLeftDerived/11)` | 718,643,136 |  |
| 197547 | -1 |  | `Functor.obj/6` | 715,427,494 |  |
| 197548 | -1 |  | `Functor.mk/8` | 715,427,451 | the two functors, field by field |
| 589656 | 5 |  | `fun` | 218,155,978 | field `map` |
| 589679 | -1 |  | `CategoryStruct.comp/7` | 218,155,710 |  |
| 589680 | -1 |  | `DFunLike.coe/6` | 218,155,575 |  |
| 589681 | -1 |  | `EquivLike.coe/6` | 218,155,528 |  |
| 589682 | -1 |  | `Equiv.toFun/4` | 218,155,484 |  |
| 1373785 | 3 |  | `CategoryStruct.comp/7` | 205,321,902 |  |
| 1373786 | -1 |  | `MorphismProperty.instCategoryLocalization._aux_5/8` | 205,321,870 |  |
| 1766330 | 6 |  | `DFunLike.coe/6` | 198,902,755 |  |
| 1766331 | -1 |  | `EquivLike.coe/6` | 198,902,708 |  |
| 1766332 | -1 |  | `Equiv.toFun/4` | 198,902,664 |  |
| 1766333 | -1 |  | `Equiv.invFun/4` | 198,902,620 |  |
| 1766345 | 3 |  | `NatTrans.app/8` | 198,902,514 |  |
| 1766346 | -1 |  | `Functor.map/8` | 198,902,443 |  |
| 1766459 | 7 |  | `NatTrans.app/8` | 198,901,510 |  |
| 1766460 | -1 |  | `proj:NatTrans.0(Functor.map/8)` | 198,901,490 |  |
| 1766461 | -1 |  | `Quot.lift/6` | 198,901,466 | **`Quot.lift`**, stuck on `f.1` |
| 1766479 | 2 |  | `Quiver.Hom/4` | 102,657,939 | argument `β`: a type of natural transformations |
| 1766480 | -1 |  | `NatTrans/6` | 102,657,870 |  |
| 1766493 | 4 |  | `Functor.obj/6` | 51,328,963 | source functor |
| 1766494 | -1 |  | `Quotient.lift₂._proof_2/10` | 12,832,114 | two proofs written differently |
| 1766495 | -1 | yes | `forall` | 12,832,095 | Lean compares their statements |
| 1766518 | -1 |  | `Eq/3` | 12,832,042 |  |
| 1766520 | 0 |  | `Quiver.Hom/4` | 12,831,697 |  |
| 1766521 | 3 |  | `Functor.obj/6` | 6,415,836 |  |
| 1766526 | -1 |  | `Functor.obj/6` | 6,415,796 |  |
| 1766527 | -1 |  | `fun/2` | 3,208,663 |  |
| 1766528 | -1 |  | `HomologicalComplex.instHasTensorOfHasTensorX/14` | 3,208,656 |  |
| 1766529 | -1 | yes | `Limits.HasCoproduct/4` | 3,208,611 | again the statements of two proofs |
| 1766535 | -1 |  | `Discrete.functor/4` | 3,208,587 |  |
| 1766536 | 3 |  | `GradedObject.mapObjFun/6` | 3,208,575 |  |
| 1766537 | -1 |  | `HomologicalComplex₂.toGradedObject/9` | 3,208,558 |  |
| 1766539 | 7 |  | `Functor.obj/6` | 3,208,542 |  |
| 1766678 | -1 |  | `fun` | 801,836 |  |
| 1766679 | -1 |  | `Functor.mapBifunctorHomologicalComplexObj._proof_4/21` | 801,835 | the proof of `d ≫ d = 0` |
| 1766680 | -1 | yes | `Eq/3` | 801,824 | its statement |
| 1766763 | 2 |  | `OfNat.ofNat/3` | 801,204 | the zero on the right side |
| 1766764 | -1 |  | `Limits.HasZeroMorphisms.zero/5` | 801,185 |  |
| 1766765 | -1 |  | `AddMonoid.toZero/2` | 801,134 |  |
| 1766766 | -1 |  | `proj:SubNegMonoid.0(SubNegZeroMonoid.toSubNegMonoid/2)` | 801,106 |  |
| 1766767 | -1 |  | `proj:SubNegZeroMonoid.0(SubtractionMonoid.toSubNegZeroMonoid/2)` | 801,080 |  |
| 1766768 | -1 |  | `SubtractionCommMonoid.toSubtractionMonoid/2` | 801,064 |  |
| 1766769 | -1 |  | `Preadditive.homGroup/5` | 801,044 | **`homGroup`** |

## The two operands

Both sides are `@Preadditive.homGroup C inst P S T` with the same category `C` and category instance. [representative-operands.txt](representative-operands.txt) prints arguments 2, 3 and 4 of both sides in full.

| Argument | Left contains | Right contains |
|---|---|---|
| 2, group instance | P1, at `Abelian.toPreadditive[2] → sheafIsAbelian[6]` | the proof that P1 abbreviates |
| 3, source | P1, at `… HomologicalComplex.X[3] → preadditiveHasZeroMorphisms[2] → toPreadditive[2] → sheafIsAbelian[6]`; P3, at `… GradedObject.mapBifunctor[6] → curriedTensor[2] → monoidalCategory_sheaf_of_essentiallySmall[3]` | the proofs that they abbreviate |
| 4, target | P1 and P3, at the same places as in the source | the same |

Replacing P1 and P3 on the left by the proofs they abbreviate makes the two sides identical.

P1 is `realInlineCone._proof_1`, P3 is `realInlineCone._proof_3`.

## Below the call

[representative-call-tree.tsv.zst](representative-call-tree.tsv.zst) has all 48,913 comparisons of the fresh run (801,905 steps), with inclusive and own steps. In the whole conversion the same call costs 801,044 steps, because some smaller results were already known.
