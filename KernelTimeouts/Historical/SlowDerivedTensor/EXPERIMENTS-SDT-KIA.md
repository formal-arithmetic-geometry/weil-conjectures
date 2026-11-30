# Round 16 Stage II: K-instance divergence before uncurrying

## Evidence and boundary

**[R16]** denotes the current-master sorry-free abbreviation Root B full call records in [`sdtide5/root-full-events.txt`](sdtide5/root-full-events.txt); its fresh root ID is 514. **[A15]** denotes Root A raw occurrence maps and the complete prior Root-B head coverage in [`EXPERIMENTS-SDT-KPU.md`](EXPERIMENTS-SDT-KPU.md), [`sdtide4/field-app.out`](sdtide4/field-app.out), [`sdtide4/current-full-coverage.txt`](sdtide4/current-full-coverage.txt), and [`sdtide4/current-target-exprs.raw`](sdtide4/current-target-exprs.raw). **[P16]** denotes [`sdtide5/provider-declarations.txt`](sdtide5/provider-declarations.txt) and raw compiled values. **[C16]** denotes `sdtide5/control-{a,b,c}*`. **[S12]** denotes the independently extracted historical STM source-functor pair in [`sdtide4/source-transport.txt`](sdtide4/source-transport.txt). **[U]** means no verified Root-B correspondence. [R16,A15,P16,C16,S12]

Here `K = HomotopyCategory`, `D = DerivedCategory`, `D' = DerivedMonoidal Qh quasiIso`, `MC-K-shortcut = instMonoidalCategoryHomotopyCategoryIntUp_weilConjectures`, and `MC-K-canonical = HomotopyCategory.MonoidalCategory.instMonoidalCategory`. Root A compares the ten-binder consumer stored type with the inferred type of its unchanged proof; Root B explicitly checks their Kernel DefEq. Root C is the separate STM source-functor extraction, and its historical event IDs are not current root IDs. The experiment stops before `Functor.uncurry` implementation fields. [A15,R16,S12]

## Initial occurrences and provider paths

Root A has two direct `curriedTensor K`/`μNatTrans` K-shortcut applications in the stored type (`A.E.KS0..1`) and two in the inferred type (`A.I.KS0..1`), before any Kernel reduction. Full application paths, binders, and universe levels are indexed in `sdtide4/paths-current.out` and `field-app.out`. Both sides have shortcut at this initial boundary; no initial canonical/shortcut pair was observed. [A15]

Root B call 48 projects two `MonoidalCategoryStruct.tensorObj` operands to `DerivedCategory.instMonoidalCategory._aux_1`. Call 49 compares the two 13-argument auxiliaries; checked argument 10 is `DerivedCategory.hasDerivedMonoidalCategory/10`, stored argument 10 is `AlgebraicGeometry.Etale.derivedTensor._proof_9/10`. Call 52 compares those applications. `_proof_9` has a compiled body applying the same class provider under ten local binders, so the provider-head difference is a stored wrapper difference. Call 53 compares their class types, with K-shortcut as class argument 4 on both sides; call 74 directly compares those two full shortcut applications. [R16,P16]

`Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂` has local `[MonoidalCategory C]` argument 4 and projects a field from `self`. Neither Event-52 provider value contains a direct generic-field application. The separately compiled `D'` bridge has nine applications with a local de Bruijn variable at argument 4. The actual expression substituted for that variable on each Root-B side, and the resulting field proposition before WHNF, were not captured. A canonical constant in a binder domain or in the shortcut's compiled body is not evidence that the generic field received canonical as a concrete argument. [P16,A15,U]

## Occurrence lifecycle

| Root-qualified occurrence | Selection or storage | First observed exposure/comparison | Source-tensor role |
|---|---|---|---|
| `A.E.KS0..1` | Stored expected type already contains full K-shortcut applications. | Root B class type reaches shortcut at 514.53 and compares shortcut pair at 514.74, but individual raw-to-call identities are unproved. | Two initial `curriedTensor K`/`μNatTrans` roles; no per-call assignment. [A15,R16,U] |
| `A.I.KS0..1` | Inferred proof type already contains full K-shortcut applications. | Same 514.53/74 limitation. | Two initial source roles; no per-call assignment. [A15,R16,U] |
| `B514.49.L10` | Concrete `DerivedCategory.hasDerivedMonoidalCategory` stored as `_aux_1` checked argument 10. | Compared with `B514.49.R10` at 514.52; its type supplies shortcut at 514.53. | No concrete generic-field argument 4 or source-tensor role traced. [R16,P16,U] |
| `B514.49.R10` | Concrete `derivedTensor._proof_9` stored as `_aux_1` expected argument 10. | Compared at 514.52; its type supplies shortcut at 514.53. | Generated wrapper; no concrete generic-field argument 4 or source-tensor role traced. [R16,P16,U] |
| `B514.74.L/R` | Full K-shortcut applications already present in provider class types; some support arguments differ. | Actual paired comparison at 514.74, same shortcut head and universes on both sides. | Class-type arguments, not a demonstrated paired source `curriedTensor K`. [R16] |
| `B514.1345.L/R` | Paired K-shortcut applications within a later `MonoidalCategoryStruct.tensorObj` projection path. | Initial WHNF leaves them; projection and delta expose shortcut bodies, each containing its own `MC-K-canonical` occurrence. | Both-sided exposure, not a canonical/shortcut comparison; mapping to the initial `KS` IDs is unknown. [R16,A15,U] |
| `C.F_L.K` / `C.F_R.K` | Historical STM extraction supplies canonical on left and shortcut on right. | Compared inside the independent source-functor Root C; direct Kernel DefEq is `true` in 372 ms. | `curriedTensor K` in `Functor.comp`, but no verified Root-B occurrence match. [S12,U] |

Selection here means an elaborator inserted a concrete instance. Exposure means Kernel reduction revealed a previously compiled application. Comparison means Kernel DefEq received two existing expressions. Call 74 is comparison; call 1345 is two-sided exposure of the shortcut's canonical-containing body. Neither records a new Kernel instance search. The canonical occurrence inside each shortcut body is distinct from canonical occurrences in generic or target bridge declarations. [R16,A15]

## First paired source tensor and STM mapping

The complete Round 15 current Root-B head-pair log has 21,939,316 records, reaches root exit below its cap, and has no direct paired `curriedTensor K` head. Its first directly paired `Functor.comp` is call 6,199,767: argument 6 is `Functor.prod` and argument 7 is a target `Functor.obj` on both sides, structurally different from the STM source-functor compositions. Its captured call 39 contains nested tensor text but no direct canonical or shortcut application name on either full `Functor.mk` operand. Thus this current Root-B coverage does **not** identify a first paired `curriedTensor K` comparison, or its two concrete monoidal arguments. It also cannot prove no such nested pair exists inside a compared larger operand. [A15,U]

The historical Root C has `F_L = curriedTensor K [MC-K-canonical] ⋙ (Functor.whiskeringRight K K D').obj Q_L` and `F_R = curriedTensor K [MC-K-shortcut] ⋙ (Functor.whiskeringRight K K D').obj Q_R`, with both localization wrappers reducing to `Qh`. Its extracted source-tensor pair is genuine canonical-left/shortcut-right. The current Root A starts with shortcut on both sides; current Root B call 74 and call 1345 also have shortcut on both sides before any delta. There is no verified structural identity, exact application correspondence, or independent DefEq connecting the STM pair to a Root-B paired source-tensor node. The first Root-B canonical/shortcut source-tensor asymmetry and its creating reduction or substitution therefore remain **unobserved**, not established as absent. [S12,A15,R16,U]

| Expression | Root A raw path | Root B | Root C | Match status |
|---|---|---|---|---|
| `DerivedCategory.hasDerivedMonoidalCategory` | Inferred `curriedTensor D` path | 514.49 argument 10, 514.52 checked | No matching provider occurrence extracted | Root A to B identified; C unknown. [A15,R16,U] |
| `derivedTensor._proof_9` | Expected `derivedTensor` path | 514.49 argument 10, 514.52 stored | No matching provider occurrence extracted | Root A to B identified; C unknown. [A15,R16,U] |
| Generic field argument 4 | Compiled `D'` bridge uses a local variable | No instantiated field application captured | Source tensor carries concrete canonical/shortcut | No cross-root transfer established. [A15,P16,S12,U] |
| Left `curriedTensor K` | Checked raw shortcut occurrences | No paired direct head assigned | STM left canonical | No identity or DefEq match. [A15,S12,U] |
| Right `curriedTensor K` | Stored raw shortcut occurrences | No paired direct head assigned | STM right shortcut | Shared declaration name alone does not establish correspondence. [A15,S12,U] |

## Controls

Control A, the current sorry-free `abbrev` overlay, has stock Kernel DefEq `true` in 66,416 ms and instrumented root 514 with 8,090,218 recursive calls. Control B, current regular `def` with the same original consumer, has `true` in 3 ms and 412 calls. Its complete prior trace reaches direct shortcut pairs but not the Event-52 provider comparison. The two paths therefore differ at the outer definition boundary without proving any one-sided K-instance difference. [C16,A15]

Control C writes the consumer target as `curriedTensor D` directly. It source-compiles on the current sorry-free overlay; stock Kernel DefEq returns `true` in 60,986 ms, and instrumented root 1085 has 8,090,168 calls. The captured prefix repeats calls 48-49 but compares `DerivedCategory.hasDerivedMonoidalCategory` with itself at call 52. Its call 53 is a different proof auxiliary, so neither the original Event-52 pair nor its argument-4 transfer is reproduced. No corresponding first K-instance pair was captured in this control. This shows the provider-head asymmetry is not necessary for the slow result, while leaving any shared later path unproved. [`sdtide5/control-c.lean`](sdtide5/control-c.lean), [`sdtide5/control-c-prefix.jsonl`](sdtide5/control-c-prefix.jsonl). [C16,U]

## §11 outcome and limits

| §11 item | Outcome |
|---|---|
| 1-3, provider heads/parents/full arguments | Established in Root B at 514.49 argument 10 and 514.52; full operands retained. [R16] |
| 4, generic field parameters at Event 52 | Both **provider class types** have K-shortcut; concrete generic-field argument 4 is unknown. [R16,P16,U] |
| 5, reduction exposing providers | Event 48 projection exposes `_aux_1`; application descent at 49 selects already stored argument 10. [R16] |
| 6, concrete generic-field K arguments | Unknown on both Root-B sides after bridge substitution. [P16,A15,U] |
| 7-8, first paired `curriedTensor K` and argument equality | No direct paired head identified in complete Root-B head log; nested comparison remains unresolved. [A15,U] |
| 9, operation creating a canonical/shortcut pair | Unresolved for Root B. Two-sided shortcut delta at 1345 does not establish it. [R16,U] |
| 10, identity with STM pair | Unresolved; Root C is independent and historical. [S12,A15,U] |
| 11, direct consumer control | Compiles and remains slow, but its Event-52 heads differ from Control A; later K correspondence unknown. [C16,U] |

The full §11 causal-chain acceptance is **not met**. The valid current-root result is narrower: a verified provider-wrapper difference at Event 52, equal shortcut heads in their class types at Event 74, and no observed paired canonical/shortcut source tensor before the stopping boundary. The historical STM pair remains a separate compatibility observation. [R16,P16,A15,S12,U]

The current-master source was not changed in tracked files; the observer patch in [`sdtide5/observer-v435.patch`](sdtide5/observer-v435.patch) adds output only. Stock and instrumented DefEq both return `true`; the 8,090,218-call instrumented root matches the prior v4.35.0 observer. The stock binary has no recursive-call counter, so a literal stock-versus-instrumented call-count equality cannot be measured. All replays use independent Kernel checks or fresh DefEq invocations; no counterfactual is claimed without a Kernel result. The current sorry-free STM pair was not re-extracted, so Root C uses the labeled historical result. [R16,C16,A15,S12,U]
