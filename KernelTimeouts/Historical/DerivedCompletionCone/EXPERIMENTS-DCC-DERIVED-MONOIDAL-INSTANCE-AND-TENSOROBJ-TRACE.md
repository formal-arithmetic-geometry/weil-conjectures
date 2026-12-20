# DCC: derived monoidal instance to the uncurried input functor

## Scope and evidence

This is the pinned inline-Type replay of `HistoricalR2.realInlineCone` at revision
`9ba4d01f55cd`, Lean `819816b2e0a3`, Mathlib `0df444a360ea`. The selected
root is 1843, inferred/declared hashes `1400702302/2936456747`. The new replay
matched these hashes and stopped at entry to call 197548. It did not compare that
constructor's fields. `dmi/CAPTURE-SHA256.tsv` indexes the complete records and
their compressed archive counterparts. `dmi/INDEX.md` explains the side files.

The left and right `MonoidalCategory D` arguments are the *actual argument 2*
of the two call-35 `tensorLeft K` applications, saved as
`dmi/left-tensorLeft-arg-2.txt` and `dmi/right-tensorLeft-arg-2.txt`.
They retain every proof argument. The existing provider match ledger identifies
the left as the post-abstraction value and the right as the pre-abstraction
declared value; no instance was re-synthesized here.

## Construction

Write `A := Sheaf J (ModuleCat R)`,
`H := HomotopyCategory A (ComplexShape.up ℤ)`,
`D := DerivedCategory A`, `L := DerivedCategory.Qh (C := A) : H ⥤ D`,
`W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)`, and
`D′ := DerivedMonoidal L W`. The compiled `DerivedMonoidal` body is `D`,
and `L′ := toDerivedMonoidal L W` has compiled body `L`; thus `L′ : H ⥤ D′`.
The actual postcomposition is through `L′`, retaining that alias.

```lean
F := curriedTensor H ⋙ (Functor.whiskeringRight H H D′).obj L′
U := Functor.uncurry.obj F                    -- H × H ⥤ D′
B_D := F.leftDerived₂ L′ L′ W W             -- D′ ⥤ D′ ⥤ D′
-- expanded leftDerived₂:
B_D = Functor.curry.obj
  ((Functor.uncurry.obj F).totalLeftDerived (L′.prod L′) (W.prod W))
tensorObj X Y := (B_D.obj X).obj Y
```

This matches the proposed sketch. `Functor.totalLeftDerived` retains `U` as
its whole **binder 6, `F : H × H ⥤ D′`**. Its body uses
`HasLeftDerivedFunctor.hasRightKanExtension F (L′.prod L′) (W.prod W)`
and `rightKanExtension (L′.prod L′) F`; the latter is the chosen
`RightExtension`'s `CostructuredArrow.left`. Thus a whole functor survives
inside the object field before any `obj` or `map` field comparison.

The declaration chain is:

1. `DerivedCategory.monoidalCategoryOfMonoidalClosedBraidedCategory`
   (ten binders, levels `w v u`, hint `regular:27`) returns an
   `inferInstance` application of
   `DerivedCategory.instMonoidalCategory_weilConjectures`. Its binder 9 is
   `Qh.HasDerivedMonoidalCategory W`; the compiled body passes this premise.
2. `DerivedCategory.instMonoidalCategory_weilConjectures` builds the
   `MonoidalCategory`; its structure field is an auxiliary declaration
   whose body applies `DerivedMonoidal.instMonoidalCategory L W`.
3. `DerivedMonoidal.instMonoidalCategory` applies
   `MonoidalCategory.ofBifunctor`. Builder argument 2 is
   `(L′).obj (𝟙_H)`, argument 3 is `DerivedMonoidal.bifunctor L W`;
   arguments 4–8 are associator, left unitor, right unitor, pentagon,
   triangle. Its derived-bifunctor application supplies
   `HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂`.
4. `MonoidalCategory.ofBifunctor` (nine binders, hint `regular:5`)
   builds `MonoidalCategoryStruct.mk`. Structure field 0 is
   `fun X₁ X₂ => (F.obj X₁).obj X₂`; `whiskerLeft X₁ _ _ f₂ :=
   (F.obj X₁).map f₂`; `whiskerRight f₁ X₂ := (F.map f₁).app X₂`.
5. `DerivedMonoidal.bifunctor` (hint `regular:8`) applies
   `Functor.leftDerived₂` to the explicit `F` above.
   `leftDerived₂` (hint `regular:7`) uncarries, derives, then curries.

Compiled types, complete bodies, universe parameters, binder names and
`BinderInfo`, and kernel reducibility hints are in the declaration side
files. In particular the specialized field is
`fun X Y : D′ => ((DerivedMonoidal.bifunctor L W).obj X).obj Y`;
the outer `DerivedCategory` transport identifies `D′` with `D`.
`DerivedCategory.Qh` is the localization functor
`HomologicalComplexUpToQuasiIso.Qh`.

### Provider argument map

The following are positions in the *ten-argument shortcut provider*, not
positions in `totalLeftDerived`. The complete source applications and
stage-domain comparison are indexed in `dmi/PROVIDER-MAP.tsv`. The left
argument-2 provider is an exact captured subtree of the left call-35 term,
and likewise on the right. In deeper definitions the expressions undergo
instance projection, beta reduction, and transport; those links are
observed substitutions or source reconstruction, not byte-identical
subtrees.

| Provider slot | Captured left/right distinction | Builder, bifunctor and object-field route |
| ---: | --- | --- |
| 2 | `sheafIsAbelian`; left contains `_proof_1`, right the original sheafify proof | Supplies Abelian/category data in `H`, `D`, `Qh` and derived-instance domains; this data appears in the specialized `B_D` and `tensorObj` types and applications. |
| 3 | Left `_proof_2`, right `isGrothendieckAbelian_sheaf_of_essentiallySmall` | Supplies the Grothendieck premise used to build the derived-category data and dependent builder domains; no independent direct object-field constant is asserted. |
| 5 | `monoidalCategory_sheaf_of_essentiallySmall`; left contains `_proof_3` | Supplies `MonoidalCategory A`, hence the homotopy tensor used by `curriedTensor H`, then `F`, `U`, `B_D`, and field 0. |
| 7 | Left `_proof_6`, right `Sheaf.monoidalPreadditive` | Supplies `MonoidalPreadditive A` to the homotopy/derived monoidal instance; it enters dependent instance arguments and their types on the builder route. |
| 9 | Left `_proof_12`, right `DerivedCategory.hasDerivedMonoidalCategory` | This is the `Qh.HasDerivedMonoidalCategory W` premise. Its `curriedTensor_hasLeftDerivedFunctor₂` projection supplies the proof argument of `DerivedMonoidal.bifunctor`, then `totalLeftDerived` argument 10. The premise's dependent type contains the pre-derived `F`; proof value and dependent-type occurrences are tracked separately. |

The stage capture reports exact syntactic changes at provider slots
2, 3, 5, 7, 9; the instantiated expected domains for 3, 7, 9 also change,
and the kernel probe reports them definitionally equal. This table does
not claim every nested provider occurrence is a direct value origin.

## Live object path

The complete paired entry operands, nine-local contexts, and universe levels
for calls 44–197547 are in the compressed `dmi/chain/` files. The local
binder map is `dmi/BINDER-MAP.tsv`: `C`, its category and smallness
instances, `J`, `R`, `CommRing R`, `I`, `K`, then `Y`.
The compiled types and the source field types establish the category schemas
in the table. The original captures did not save complete inferred Type Exprs
for calls 44–197547; `dmi/TYPE-SCHEMAS.tsv` labels these as independent
reconstructions. Only the call-197548 Type was saved as a full paired
`Lean.Expr` in the original comparison block. No additional type replay
was made outside the missing 47-to-197547 handoff.

| Call | Paired entry, left/right hashes | Type and transition |
| ---: | --- | --- |
| 44 | `MonoidalCategoryStruct.tensorObj D ... K Y`, `2744195926/3933800877` | `D`. **Live:** call 42's object lambda compares its `tensorObj` body. Reduction 44.23 projects field index 0; the constructor has two parameters, so field 0 is application argument 2. The receiver passes through `toMonoidalCategoryStruct` to `MonoidalCategoryStruct.mk`. |
| 45 | `Functor.obj ((B_D).obj K) Y`, `2398225591/195334394` | `D′ = D`. **Live:** field 0 is applied to `K,Y`; both sides expose a `Functor.obj` projection. |
| 46 | `Functor.obj (U.totalLeftDerived (L′.prod L′) (W.prod W)) (K,Y)`, `3821088781/137394027` | `D′ = D`. **Live:** `curry.obj` and the first `obj` projection expose the uncurried derived functor applied to the product object. |
| 47 | `(U.totalLeftDerived ...).obj` projection, `3800282554/400350390` | Projection-major type `(D′ × D′) ⥤ D′`; source reconstruction of that type. **Live:** call 46 takes the function head of the object application, separating the product object argument. |
| 197547 | `Functor.uncurry.obj F`, `1695069289/481037010` | `H × H ⥤ D′`. **Live:** the call-47 working pair is compared at `totalLeftDerived` argument 6. |
| 197548 | `Functor.mk` exposing `U`, `3373465932/2485541132` | The full paired type is `H × H ⥤ D′`. **Live:** both `uncurry.obj` projections reduce to constructors; the new replay stopped at constructor entry. |

The abbreviations and both readable expression sequences are in
`dmi/EXPR-RENDERINGS.md`. They are summaries only; the complete Expr
records and local contexts are the authoritative evidence.

### The decisive argument 6

The new windowed observer ran inside `type_checker::is_def_eq_args` at the
moment call 47 requested its next child. The working expressions on both
sides were **11-argument `CategoryTheory.Functor.totalLeftDerived`
applications**, with hashes `3868665574/2032430391`, not the raw
`Functor` projections saved at call-47 entry. This is the missing handoff.
The kernel's lazy-delta optimization first checks the common constant head,
then `is_def_eq_args` walks the application spine right to left, labeling
arguments zero-based from the left. Arguments 10, 9, 8, and 7 were accepted
before it requested index 6. The rule is `lazy_delta`'s argument comparison;
the owner is `Functor.totalLeftDerived`, binder **`F`**, with instantiated
expected type `H × H ⥤ D′`. The left/right actual values are exactly
`Functor.uncurry.obj (curriedTensor H ⋙ (whiskeringRight H H D′).obj L′)`
with their original side-specific category and provider arguments.

The new handoff's `CHILD_LEFT/RIGHT` Expr blocks are byte-identical to the
original call-197547 `LEFT/RIGHT` blocks (SHA-256
`db08c5e705fbe0281751e964ae250dd11b3c7fc8a788f97818ab972ecbcd16dc` /
`2bdd70141ecb52464c1d73d7ba385f88972342ed7efaf57e69e189f2c144c6ed`).
The replay's call-197548 constructor blocks also match the original
comparison byte for byte (SHA-256
`f8e30130daffa931b6b660f2946523228af1607ead95376a46944f8c348b7506` /
`fea21ec9e32995953f40073ae05b8caa7ea4777d1f657c3e5ac3280bd404f7b6`).
The call-197548 constructor has source `H × H`, target `D′`, and the
captured fields are the complete `Functor.uncurry.obj F` fields; the replay
did not descend into them.

The call-47 projection branch extracts the already present major pair with
`proj_expr`; `lazy_delta_proj_reduction` passes that pair to
`lazy_delta_reduction_step`, whose `is_def_eq_args` call consumes it and
creates call 197547. No new call-47 WHNF is inferred from the entry ledger.
Call 197547's projection WHNF is produced there and consumed by the
second-WHNF constructor comparison at 197548.
The existing call ledger alone did not save the first transformed working
pair. The new `call-47-handoff` capture closes precisely that gap.

## Smallest construction indicated

A smaller reproducer should keep a monoidal instance built with
`ofBifunctor`, a bifunctor formed by
`curry.obj ((uncurry.obj F).totalLeftDerived L₂ W₂)`, and an object
comparison through `tensorLeft K`. It should retain the complete
uncurried input `U` as the `totalLeftDerived` functor argument and two
definitionally equal but syntactically different provider applications
whose category data reach that argument. The decisive kernel choice is
the lazy-delta same-head argument check at the object projection. The
sheaf, module, and K-flat constructions may be simplified in a later
experiment; this trace makes no claim that such simplification preserves
the behavior.

No raw capture from the separate archive service was needed. No transition
on this selected path remains unresolved at the requested boundary. The
missing complete inferred Type Exprs for calls 44–197547 are a record
limitation, distinct from the established parent-to-child transitions.
