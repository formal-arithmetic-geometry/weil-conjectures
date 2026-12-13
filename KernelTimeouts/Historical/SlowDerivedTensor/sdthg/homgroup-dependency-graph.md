# Backward dependency graph

**Direct Tensor-root evidence:** `homgroup-ancestry.tsv` stores all 248 parent ID and head paths. The branches split as β 64/64 under object calls 69/447511, h 40/40 under map calls 1174671/1454366, and φ 40 under J.map call 894930. Each branch contains four `mapBifunctorHomologicalComplexObj._proof_1` through `_proof_4` ancestry classes; their counts are β 32 each, h 20 each, φ 10 each.

```text
J = map₂HomologicalComplex (curriedTensor S) : C ⥤ C ⥤ C
  -> F = postcompose₂.obj q J : C ⥤ C ⥤ K
  -> G = quotient-lift intermediate Functor.mk : C ⥤ K ⥤ K
      -> β: G.obj KX.as / G.obj KY.as
      -> h: proof type, Eq endpoints G.map a / G.map b
      -> φ: lambda body G.map f -> natTransLift -> whiskerRight -> J.map f
  -> complex-level mapBifunctor generated field/type
  -> zero, add, and proof propositions on sheaf FullSubcategory Hom
  -> Preadditive.homGroup S category preadditive P Q
  -> AddCommGroup (P ⟶ Q)
```

**Direct source evidence:** Mathlib `Preadditive.homGroup` is an instance-reducible class field. `Preadditive.fullSubcategory` defines its zero field as `Z.homMk 0` and imports the remaining additive group from `InducedCategory.homEquiv.addCommGroup`. Thus a value dependency introduces the group structure. The resulting `AddCommGroup (P ⟶ Q)` and generated proof proposition domains are type dependencies. The observed Kernel lazy-delta, application, projection and proof-irrelevance comparisons are comparison dependencies. These classifications coexist; the event ledger alone does not label every individual field as exclusively value or type.

**Direct Tensor-root evidence:** the immediate predecessor of every selected root is a `SubtractionCommMonoid.toSubtractionMonoid` comparison; the root is the second argument of that projection. The exact parent path, local context hash, and selected strategy are in the ancestry and inventory TSV files. The raw J pair is an exact subexpression of G on both sides in the prior checksummed capture.
