# Round 5: outer-to-inner route and controls

`Round5.lean` and `Smallest.lean` import only `Init` and pass stock Lean 4.33.1. `#print axioms` reports only the core `Quot.sound` axiom. The source of the provider difference in each natural pair is value-side abstraction of `instGood (Envelope Nat)`; the declared type retains the original proof application. In the fast pair, the value reuses the slow pair's auxiliary theorem, yet its declared type still has the original proof. The discrepancy has **not** disappeared.

The first full outer `OuterF` AP/DP pair costs 2,447/81 stock isolated final-conversion HB. AP unfolds `leftAP`, selects `OuterF.mk`, and visits `innerF.map` and `G.mk` through the **outer map field**. The outer object branch stops at `UF.obj`; it does not request the whole `U` argument. This is the first missing edge in the direct `transform U` attempt. The matched AI/DI source control costs 2,367/81; the local-instance aligned control costs 10.

`transformSelect` reconstructs `UF` with `obj := fun p => selectObj v p`. The regular `selectObj` head forces comparison of the complete `U` argument while `(transformSelect U).obj` is compared. The observer confirms this live parent/child route:

```text
leftAP → OuterF.mk → MC.tensorObj → UF.obj → selectObj
       → U → UF.mk → InnerF.map → Frag.mk → G.zero
       → PA.homGroup → G.mk → law statement
```

The full selector AP/DP pair costs 3,192/81 stock isolated final-conversion HB. The observer's `U` child costs 968 inclusive observer HB and the selected `G.mk` child 651 inclusive observer HB. These are descendants; neither is an exclusive increment. The object-only outer control removes `OuterF.map` and still follows the route above, costing 2,330/81 stock HB. This isolates the outer **object** path from the outer map branch. The smaller standalone version in `Smallest.lean` costs 2,357/81; its observer actual declaration check costs 1,250/166 inclusive HB, of which the final conversion is 1,172/88 observer HB. Different checker cache states make those numbers distinct from the stock fresh-checker probe.

| Control | Stock isolated final-conversion HB | Interpretation |
| --- | ---: | --- |
| Full AP / DP, direct transform | 2,447 / 81 | Inner map reached only through outer map |
| Full AI / DI, inlined family field | 2,367 / 81 | Abbreviation effect remains without family projection |
| Full AP / DP, selector transform | 3,192 / 81 | Whole `U` compared on object route |
| Object-only AP / DP, selector | 2,330 / 81 | Outer map not needed for object route |
| Full AP, direct `U.obj` bypass | 2,429 | Outer map still carries inner group |
| Object-only AP, same-typed `Ucheap` map | 1,147 | `G.mk` no longer visited |
| Local-instance aligned AP | 10 | No proof discrepancy |

`U_eq_Ucheap : U = Ucheap` is proved by `rfl`, so the downstream replacement is same-typed and definitionally equal. Its `Frag` proof type and endpoints remain dependent, explaining residual work. The observer confirms no `G.mk` child on that control. This does not show a complete removal of every disputed input.

The complete outer-object-to-inner-group **synthetic** path is achieved with `selectObj`. The exact historical-style edge where comparing `(transform U).obj` alone makes lazy delta compare the whole `U` argument is **not achieved**; the direct construction is retained as the negative result. No quotient boundary was added. The example demonstrates that the route can occur under the stock kernel; it does not prove that this selector is the mechanism of the original DCC case.

Question for Nailin: should `selectObj` count as enough of an outer-to-inner demonstration, or should the next experiment force the whole-`U` comparison at `transform` itself? I choose to publish the complete selector-assisted route and explicitly mark the exact direct-transform edge as open.
