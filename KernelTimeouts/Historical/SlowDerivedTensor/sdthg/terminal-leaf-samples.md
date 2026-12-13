# Terminal leaf samples

**Direct Tensor-root evidence.** These selected calls have complete left/right Exprs and inferred types
in the archived full capture. The printed operands below are compact heads and types; the raw AST is
checksummed. The frozen ledger records the initiating parent strategy, while the fresh selected-frame
observer records the final exit strategy. A second private observational rerun records entry
structural equality and positive-cache status, plus post-WHNF/projection-source status where reached.
The latter was not recorded for the remaining leaves.

| Event | Left / right operands | Type hashes L/R | Exit mechanism | Children |
|---:|---|---|---|---:|
| 374 | `CategoryTheory.Functor.obj` / `CategoryTheory.Functor.obj`; raw hashes 228132485/1750945281 | 1409185744/1409185744 | positive cache hit at entry | 0 |
| 401 | `CategoryTheory.Functor.obj` / `CategoryTheory.Functor.obj`; raw hashes 1762393494/3102263834 | 1409185744/1409185744 | positive cache hit at entry | 0 |
| 416 | `Quiver.Hom` / `Quiver.Hom`; raw hashes 313876267/639445337 | 1576806903/1576806903 | positive cache hit at entry | 0 |
| 490 | `CategoryTheory.NatTrans.proj0` / `CategoryTheory.NatTrans.proj0`; raw hashes 2062066227/280890670 | 2406449346/2694629195 | lazy projection source reduction | 0 |
| 502 | `CategoryTheory.Functor.proj0` / `CategoryTheory.Functor.proj0`; raw hashes 2804587557/717824186 | 965235540/965235540 | positive cache hit at entry | 0 |
| 612 | `CategoryTheory.ObjectProperty.FullSubcategory.obj` / `CategoryTheory.ObjectProperty.FullSubcategory.obj`; raw hashes 2817853230/3735714461 | 2673704171/2673704171 | positive cache hit at entry | 0 |
| 1593 | `CategoryTheory.NatTrans.app` / `CategoryTheory.NatTrans.app`; raw hashes 2143417955/1009838128 | 3452664284/1078903686 | positive cache hit at entry | 0 |
| 895242 | `CategoryTheory.Functor.obj` / `CategoryTheory.Functor.obj`; raw hashes 4263627029/986857745 | 1409185744/1409185744 | positive cache hit at entry | 0 |
| 895343 | `CategoryTheory.Functor.proj0` / `CategoryTheory.Functor.proj0`; raw hashes 2733959517/2923826373 | 965235540/965235540 | positive cache hit at entry | 0 |
| 895346 | `CategoryTheory.Functor.proj0` / `CategoryTheory.Functor.proj0`; raw hashes 2699322493/1965235769 | 965235540/965235540 | positive cache hit at entry | 0 |
| 1174941 | `CategoryTheory.Functor.obj` / `CategoryTheory.Functor.obj`; raw hashes 3486202582/2769005747 | 1409185744/1409185744 | positive cache hit at entry | 0 |
| 1174967 | `CategoryTheory.Functor.obj` / `CategoryTheory.Functor.obj`; raw hashes 1643647015/2847581562 | 1409185744/1409185744 | positive cache hit at entry | 0 |
| 1175056 | `CategoryTheory.NatTrans.proj0` / `CategoryTheory.NatTrans.proj0`; raw hashes 1763106467/4230884969 | 4056557534/1934994441 | lazy projection source reduction | 0 |
| 1175068 | `CategoryTheory.Functor.proj0` / `CategoryTheory.Functor.proj0`; raw hashes 3933745852/3926307258 | 965235540/965235540 | positive cache hit at entry | 0 |
| 1175178 | `CategoryTheory.ObjectProperty.FullSubcategory.obj` / `CategoryTheory.ObjectProperty.FullSubcategory.obj`; raw hashes 1415456534/771174196 | 2673704171/2673704171 | positive cache hit at entry | 0 |
| 1176158 | `CategoryTheory.NatTrans.app` / `CategoryTheory.NatTrans.app`; raw hashes 1017807988/889225513 | 2564300204/1444319621 | positive cache hit at entry | 0 |

**Direct Tensor-root evidence:** the 14 `quick` exits are positive-cache hits
at entry on structurally unequal operands. The two `projection` exits have no entry
cache hit; initial WHNF leaves their Expr hashes unchanged and projection-source
Exprs remain unequal and uncached. Each projection call succeeds without recursive
children. **Direct source evidence:** `lazy_delta_proj_reduction` can conclude
DefEq from lazy reduction of the source terms before a recursive projection field
comparison. That is the applicable no-child route here. No sample is evidence that
all 428,705 leaves use one mechanism.
