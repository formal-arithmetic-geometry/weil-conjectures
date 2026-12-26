# Why the cost stops growing when `PA` is removed

Question: in the linear reproduction (`simplified/TargetsForwardAbbrev.lean`), removing the class `PA` leaves the first comparison expensive, but the cost no longer grows by the same amount with each target. Why?

**Answer.** It is a cache effect on one projection. To get a zero map, the kernel has to evaluate the projection that gives the group.

- Without `PA`, that projection is `paEval.homGroup`. It is a closed term, the same for every target. The first target stores its reduced form in the weak-head cache (`whnf_core`), and every later target finds it.
- With `PA`, the projection is `(instPABuild (Y i) _).homGroup`. It contains `Y i`, so every target has a new cache key, misses, and compares the two whole groups again.

The first comparison costs the same in both versions because the cache is still empty.

## Costs

Stock Lean 4.33.1 rules, one conversion (inferred type of the value against the declared type) in a fresh checker, heartbeats (HB). All versions use `abbrev middleObjects`.

| Version | 1 target | 2 | 3 | 16 | 17 | Each further target |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| With `PA` | 30,255 | 59,806 | 89,355 | 473,504 | 503,054 | about 29,550 |
| Without `PA` | 30,139 | 33,185 | 36,232 | 75,843 | 78,892 | about 3,050 |

## The two traces, side by side

Two targets. Each line is a comparison with its inclusive HB; lines with a key are cache events of `whnf_core`.

**First target: the same in both versions.**

```
with PA                                               without PA
ZM.zero                                    26989      ZM.zero                                26891
  G.zero                                   26895        G.zero                               26807
    PA.homGroup (instPABuild (Y 0) _)      26857          paEval.homGroup                    26769
      store PA.homGroup (instPABuild ..), both sides
      RawPA.homGroup paEval                26788
        store paEval.homGroup                               store paEval.homGroup
        G.mk =?= G.mk                      26546            G.mk =?= G.mk                    26546
          zero, add, neg and eight laws                       zero, add, neg and eight laws
```

**Second target: they separate.**

```
with PA                                               without PA
ZM.zero                                    26913      ZM.zero                                  477
  G.zero                                   26820        G.zero                                 394
    PA.homGroup (instPABuild (Y 1) _)      26783          HIT paEval.homGroup, both sides
      store: two new keys                                 Hom.mk =?= Hom.mk                    145
      RawPA.homGroup paEval                26715
        HIT paEval.homGroup, both sides
        zero, add, neg and eight laws
```

Both versions hit the cached `paEval.homGroup` at the second target. **The hit helps only if it comes before the kernel commits to comparing the structures:**

- Without `PA`, unfolding `G.zero (paEval.homGroup X Y)` immediately finds the reduced group. Both sides are then `(G.mk ...).zero`, the projection picks the zero field, and only the two zero maps are compared.
- With `PA`, the structure under `.zero` is `(instPABuild (Y 1) _).homGroup X`. The kernel does not unfold the instance at this stage, so the projection is stuck. It therefore compares the two groups as whole structures (`lazy_delta_proj_reduction`). By the time `paEval.homGroup` is reached and hit, the question is already "are these groups equal", and all fields and laws are compared.

## Tests

**1. Ignoring the cache hits.** A diagnostic kernel ignores the hits for one structure and changes nothing else.

| Version | Hits ignored | 1 target | 2 | 16 | 17 | Growth |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Without `PA` | none | 30,139 | 33,185 | 75,843 | 78,892 | small |
| Without `PA` | `RawPA` projections | 30,141 | 59,597 | 471,965 | 501,420 | **full growth returns** |
| With `PA` | `RawPA` projections | 30,257 | 59,824 | 473,746 | 503,312 | unchanged |

**2. Two predictions from the cache key.** If the key is what matters, the class itself should not. Both predictions were made before the runs, and both held.

| Version | Key depends on `Y`? | 1 target | 2 | 16 | 17 | Growth |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| No class, but the group is `(paFor Y).homGroup`, where `paFor _ := paEval` | yes | 30,154 | 59,621 | 472,143 | 501,609 | **full** |
| Class kept, but as `PA` for all targets at once, so its instance does not mention `Y` | no | 30,199 | 33,271 | 76,293 | 79,368 | small |
| The same, ignoring the hits for `PA` | no | 30,199 | 59,687 | 472,503 | 501,990 | **full** |

So the number of expensive comparisons is the number of distinct *projection terms*. The class matters only because its instance carries `Y`.

## What this means

- Your suspicion is right: it is projection and cache together. The cache stores the reduced projection. It does not store the fact that the two groups are equal.
- This is the same mechanism as the shared-target case in [TRACE.md](TRACE.md), where repeating one target also made later requests cheap.
- Keep `PA Y` in the reproduction. It is what makes each target pay.
- In a library, an instance that does not mention the varying object is cheaper here than one that does. This hides the repetition but not the first expensive comparison.

**Not tested:** whether DCC's repeated `homGroup` comparisons can be made to share a key in this way.

## Files

[`pa-cache/`](pa-cache/) has the sources at 2 targets for the five versions, the driver, all measured values and the kernel patch. The traced kernel is Lean 4.33.1 with logging and the option to ignore hits. With that option off, it makes the same decisions as the stock kernel.
