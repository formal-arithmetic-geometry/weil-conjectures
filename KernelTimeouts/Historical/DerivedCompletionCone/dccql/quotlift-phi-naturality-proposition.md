# φ naturality proposition

Original root 1843, argument event 8038405. Measurement classes: direct original-root inclusive costs and separate inferred-type probe.

Direct original-root evidence: `NatTrans.mk` event 8038413 contains a naturality proof event 8430594, original left/right hashes **1253329688 / 4124124372**, **25663592 HB** inclusive. Its strategy is `proof_irrelevance`: proof values are skipped and their proposition Types are compared. The independent original-hash type probe gives full proposition type hashes **151412117 / 4194285912** in `deep-exact-types-types.txt.zst`. The proposition opens an `Eq` at event 8430607, hashes **2572941440 / 4185796551**, **25663541 HB**. That exact elaborated `Eq` has type argument hashes **1055532305 / 2563174736** and two `CategoryStruct.comp` endpoint arguments **3208196042 / 1847855538** and **2481492504 / 2172331704**. The full original proof and Eq operand pairs are in validated `deep-original-pairs-expressions.txt.zst`, indexed by `deep-original-block-index.tsv`.

The original Eq comparison has three disjoint large children: a dependent `Quiver.Hom` type event 8430609 (**12831634 HB**) and two composition endpoints 9214460 / 9606454 (**6415947 HB each**). The Hom type compares the source and target functor objects of the naturality square; each composition compares one path around that square. The two paths expose `HomologicalComplex.mapBifunctorMap` and `Functor.map` with side-specific `HasTensor`/coproduct instances. This is why the naturality proposition costs roughly four times the data lambda's 6417389 HB. The 8430607 partition leaves **13 HB** of Eq frame. These are mutually exclusive root children; their inner proof, Hom, and tensor-operation descendants are nested within them.

Readable bounded shape:

```lean
-- for each representative arrow g in the second complex variable
  map_source g ≫ component_target = component_source ≫ map_target g
```

**Unknown in this display:** the complete original binder order and both fully instantiated equality endpoints; the archived original `Lean.Expr` trees and hash-indexed type probes are the authority. The proposition pertains to the `NatTrans.mk` produced while mapping a representative first-variable complex arrow into β, not to the outer `tensorLeft` naturality proof.
