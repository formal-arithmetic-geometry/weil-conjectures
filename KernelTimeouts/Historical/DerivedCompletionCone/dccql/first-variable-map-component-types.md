# M1 map components and types

Direct original-root Expr evidence: event 589679, root 1843, original left/right body hashes 723947935 / 4172678734. The body is a composition of the following exact original application subterms, serialized with their full inferred types in archive `gate0-original-map-and-types.txt.zst` (`APP_LEFT`/`APP_RIGHT`, `SECOND_LEFT`/`SECOND_RIGHT`, and `_TYPE` blocks). The same 12-FVar context is in `gate0-map-body.txt.zst`. Measurement class for inferred types: separate type probe, not a same-root charge.

```lean
-- left first component, original hash 3653115026
(F_L.map f.1).app X.2 : (F_L.obj X.1).obj X.2 ⟶ (F_L.obj Y.1).obj X.2
-- right first component, original hash 344979719
(F_R.map f.1).app X.2 : (F_R.obj X.1).obj X.2 ⟶ (F_R.obj Y.1).obj X.2

-- left second component, original hash 3843023359
(F_L.obj Y.1).map f.2 : (F_L.obj Y.1).obj X.2 ⟶ (F_L.obj Y.1).obj Y.2
-- right second component, original hash 3051878691
(F_R.obj Y.1).map f.2 : (F_R.obj Y.1).obj X.2 ⟶ (F_R.obj Y.1).obj Y.2
```

All four Hom types live in the side-specific `M_i`. The first map itself, before `.app`, is a natural transformation in `H_i ⥤ M_i` from `F_i.obj X.1` to `F_i.obj Y.1`, original Expr hashes 408892472 / 1610745565 and full inferred type hashes 4163025024 / 1698866309. The second component type hashes are 2753932946 / 3888443315. **Unknown in this display:** the interiors of `H_i`, `M_i`, `F_i`, and endpoint objects; the complete original elaborated expressions and side instances are retained in the cited archive. The original M1 composition reduces by `second_whnf`, so its syntactic argument pairs have cold-replay costs, not disjoint root costs. Original-root lift ancestry follows only the first-variable action.
