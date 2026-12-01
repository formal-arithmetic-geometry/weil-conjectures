# Round 35 Kernel event graph

**[K35]** All call IDs are from explicit `Kernel.isDefEq` root 540. Arrows without an ellipsis connect direct parent and child comparisons; an ellipsis omits intermediate comparisons. These are executed call edges, not declaration dependencies. The [lossless event/DAG manifest](DAG-MANIFEST.md) supplies exact before/after expression nodes, results, reduction rules, delta checks, hints and modes.

```text
1  complete inferred/stored Pi Types
└─ 2  IsLeftDerivedFunctor₂ dependent body
   ├─ 38  target Functor.obj (outer child argument 6)
   │  └─ 39 Functor.mk → 45 → 47 Functor.obj
   │     └─ 48 MC-D.tensorObj projection
   │        └─ 49 paired _aux_1 applications
   │           └─ 52 shared hasDerivedMonoidalCategory provider (argument 10)
   │  └─ ... → 481 → 508 Functor.map → 509 whiskerLeft projection → 510 _aux_3
   │  └─ ... → 529 → 541 NatTrans.app → 542 whiskerRight projection → 543 _aux_5
   ├─ 1245 source Functor.obj (outer child argument 7)
   │  └─ 1246 Functor.mk → ... → 1273 Functor.proj
   │     └─ 1274 tensorObj projection: two shortcut delta, two canonical-body delta
   ├─ 6199672 Functor.prod (outer child argument 8)
   ├─ 6199687 DFunLike.coe (outer child argument 9; nested Functor.comp)
   ├─ 8090119 MorphismProperty.prod (outer child argument 10)
   └─ 8090160 IsLocalization.prod (outer child argument 11)
```

**[K35]** The first target `MC-D` field demand is call 48. Its checked/stored projection results are specialized `_aux_1` applications compared at call 49. `whiskerLeft` and `whiskerRight` are subsequently projected at 509 and 542; their applications are compared at 510 and 543. [Calls 48/49](data/call-48.raw.gz), [509/510](data/call-509.raw.gz), [542/543](data/call-542.raw.gz).

**[K35]** The K shortcut delta chain at call 1274 belongs to the source `Functor.obj` path, not the `μNatTrans` source occurrence: [complete parent call](data/k-call-1274.raw.gz), [all four delta before/after expressions](data/k-ops-final.raw.gz). `Functor.comp` at call 6,199,687 belongs to the later `Functor.prod` branch, with [full pair](data/call-6199687.raw.gz).

**[L35]** The [lineage scan](data/lineage-final.raw.gz) traverses nested expression children in operands, reductions and actual inferred-type returns. Its absence result for D' and generic derivedness is bounded to this conversion root and these captured classes; it says nothing about compiled declaration values. [Observer source](data/type_checker.cpp).
