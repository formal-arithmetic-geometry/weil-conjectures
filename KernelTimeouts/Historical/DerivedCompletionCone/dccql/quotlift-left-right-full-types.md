# Complete inferred `Quot.lift` types

Original root 1843, lift event 1766461. Measurement class: separate inferred-type probe.

Separate inferred-type probe at the original lift hashes 3888815401 / 376737893, event 1766461. The complete inferred `LEFT_TYPE`, `RIGHT_TYPE`, and all twelve argument-type `Lean.Expr` trees are archived in `gate0-lift-types.txt.zst`. Every block has a matching end marker; `lift-type-block-index.tsv` records exact uncompressed byte counts and SHA256 digests. This is type evidence, not an original-root cost measurement.

The inferred **whole application** types are exactly the original β expressions: left type hash **4193529003**, right type hash **153009073**. The `LEFT_TYPE` serialization is 323731504 bytes and SHA256 `2bec7a7f0ad3b24cb7f999df2d7a4f7dc42c3bbe89d744a65bd25ddf6cf3639f`; the `RIGHT_TYPE` is 355262046 bytes and SHA256 `cff1823f0e9f1274148c0ee6e58be45201958c5cde03c437b233882139986170`. Thus the entire inferred result type is stored exactly, with no guessed parameters.

Readable bounded type skeleton on side `i`:

```lean
α_i = Quiver.Hom (HomologicalComplex ... ) (Quotient.as X.1) (Quotient.as Y.1)
r_i = HomRel.CompClosure (homotopic ...) : α_i → α_i → Prop
β_i = Quiver.Hom (Quotient (HomologicalComplex ...) ⥤ H_i)
          ((G_i).obj (Quotient.as X.1)) ((G_i).obj (Quotient.as Y.1))
φ_i : α_i → β_i
h_i : ∀ a b : α_i, r_i a b → φ_i a = φ_i b
q_i = f.1 : Quot r_i
@Quot.lift α_i r_i β_i φ_i h_i q_i : β_i
```

Here `G_i` names the exact captured functor whose `Functor.obj` endpoints occur in β, not a newly elaborated replacement. **Unknown in this display:** each omitted interior denoted `...`, the full binder names in h, and the full category/instance terms. The archived type Exprs are complete and authoritative. In particular β is a Hom in the **functor category from the quotient of homological complexes to `H_i`**, not a Hom in `M_i`. Its two endpoints are functors. The quotient carrier and relation differ between L/R through their captured instances.
