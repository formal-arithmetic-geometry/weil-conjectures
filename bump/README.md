# Bump to Lean v4.36.0 / Mathlib v4.36.0

Branch `bump/v4.36.0`, draft PR #2918. Remove this `bump/` directory before the final merge.

## State

- `lean-toolchain`: `leanprover/lean4:v4.36.0`.
- Mathlib: tag `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). `lake update` moved the
  transitive dependencies (batteries, aesop, Qq, plausible, ProofWidgets, importGraph,
  LeanSearchClient, Cli) to the revisions Mathlib pins. The lakefile has no other requirement (no
  checkdecls), so nothing was dropped. `leanOptions` are unchanged.
- Last full build (`lake build WeilConjectures`, build 7): 27466 modules in `WeilConjectures`,
  **13077 build**, **45 fail**, and 14344 are blocked behind those 45.
- Three fix rounds are done (165, 109 and 55 modules fixed). Each fixed layer exposes the next one,
  because the blocked modules have never been compiled on v4.36.
- No `sorry`, axiom, heartbeat raise or statement change was added. A few proofs were sped up
  (instances cached as local `have`s, sub-proofs split into private lemmas).

## Files

- `renames.txt`: Mathlib renames (`old -> new`), applied repo-wide at the reported warning
  locations. Entries marked "no alias" have no deprecation alias, so the old name is an error, or
  silently means a different lemma.
- `fix-patterns.txt`: recipes for the non-rename breakages, collected from the fix rounds. Read it
  before starting a package.
- `errors-by-dir.tsv`: per directory, the number of failing modules, the number of
  failing-or-blocked modules, and the first errors.
- `failing-modules.tsv`: the 45 currently failing modules with package, number of dependents and
  first error.
- `package-modules.tsv`: the exact module → package map for all 14389 failing or blocked modules.

## Most common breakages

- Mathlib dropped transitive imports. `Grp.AB` no longer re-exports `Grp.FilteredColimits`
  (gives missing `HasSheafify`/`WEqualsLocallyBijective … AddCommGrpCat`), `ShortComplex.ExactFunctor`,
  `Abelian.FunctorCategory`, `ShortComplex.Ab`. `ShortExact`, `exact_cokernel`, `Grp.EpiMono` and
  `Limits.Preserves.FunctorCategory` now need explicit imports.
- `Set` is a structure: `fun x ↦ …` as a set becomes `{x | …}`, `Subtype.mono_coe s` becomes
  `Subtype.mono_coe (· ∈ s)`, and defs with set values may need `noncomputable`.
- `Polynomial` is now an `AddMonoidAlgebra`: `Polynomial.coeff p n` becomes `p.coeff n`,
  `coeff_monomial` becomes `coeff_monomial_apply`, and `Polynomial.ext` is deprecated.
- `Ring.jacobson R` replaces `(⊥ : Ideal R).jacobson` (`HenselianRing.jac`, `*_jacobson_bot`);
  bridge with `Ideal.jacobson_bot`.
- `Nat.strong_induction_on` alternatives: `| h` becomes `| ind`. `Matrix`/`LinearMap` `*_apply`
  lemmas are protected. `Module.End.mul_apply` becomes `mul_apply_eq_comp`.
- `TopCat.Sheaf` is an `abbrev`: no `TopCat.instCategorySheaf`, and colimit instance search can
  loop. See the local shortcut instance in `Topology/ConstantSubsheafStalkBound.lean`.
- Heartbeat timeouts, mostly in `SheafOfModules` over over-sites, from repeated synthesis of
  `Abelian`/`HasSheafify`/`HasWeakSheafify`/`WEqualsLocallyBijective`. Cache them as local
  `have`s at the start of the proof.

## Work packages

The packages split the 14389 failing or blocked modules into contiguous ranges of module paths:
directory prefixes, with the flat `AlgebraicGeometry/` directory cut by file-name prefix. The exact
lists are in `package-modules.tsv` (`grep '^P03' bump/package-modules.tsv`). Packages share no
files, so they can be fixed in parallel without edit conflicts.

They are **not import-closed**, and no split by directory can be: at directory level the remaining
modules form a single dependency cycle of about 16.7k modules. A package can only make progress on
the modules whose imports already build. Suggested workflow:

1. Fix the failing modules of your package (`failing-modules.tsv`).
2. Push to `bump/v4.36.0` often, in small commits touching only your package.
3. Pull, and rebuild your package's modules to find the next layer.

| Package | Range (under `WeilConjectures/`) | Main contents | Failing or blocked | Failing now |
|---|---|---|---|---|
| P01 | `Algebra/` … `AlgebraicGeometry/Composite*` | Algebra, AlgebraicGeometry A–Co | 1497 | 6 |
| P02 | `AlgebraicGeometry/Condensed*` … `AlgebraicGeometry/Etale*` | AlgebraicGeometry Co–Etale | 1414 | 3 |
| P03 | `AlgebraicGeometry/Etale/` … `AlgebraicGeometry/Lisse*` | AlgebraicGeometry Etale/–Lisse | 1532 | 2 |
| P04 | `AlgebraicGeometry/Lisse/` … `AlgebraicGeometry/QuotientFrobenius/` | AlgebraicGeometry Lisse/–Quotient | 1557 | 3 |
| P05 | `AlgebraicGeometry/QuotientSectionTensor/` … `AlgebraicGeometry/Unbounded*` | AlgebraicGeometry Quotient–Unbounded | 1543 | 6 |
| P06 | `AlgebraicGeometry/Unbounded/` … `SixFunctors/Coefficient*` | rest of AlgebraicGeometry, CategoryTheory, RingTheory, EtaleCohomology, PoincareDuality, DeligneLaumon, FourierTransform, ConstructibleSheaf, ProperBaseChange | 1553 | 13 |
| P07 | `SixFunctors/Coefficient/` … `SixFunctors/ProEtale/Absolute*` | SixFunctors up to ProEtale/Absolute | 1532 | 0 |
| P08 | `SixFunctors/ProEtale/Adic/` … `SmoothPurity/CompletedCoefficientPushforward/` | rest of SixFunctors, SmoothBaseChange, SmoothPurity C… | 1555 | 6 |
| P09 | `SmoothPurity/CompletedLineTensor/` … `WeilObject/` | rest of SmoothPurity, TraceFormula, Topology, TateTwist, WeilObject | 1472 | 4 |
| P10 | `WeilSheaf/` … `ZetaWeil/` | WeilSheaf, ZetaFunction, ZetaWeil | 734 | 2 |

The most-depended-on failures are in P06 (`CategoryTheory/RingedSiteKInjectiveResolutions`, about
13k dependents, plus `CategoryTheory/Sites` and `RingTheory`, about 8.5k each), P01
(`AlgebraicGeometry/AlternatingCechSortingBoundaryTransport`, about 10k; `Algebra/Homology`), P04
(`ModuleFiniteTypeAffineUnion`, about 10k) and P09 (`Topology/`, about 9k each). Fix these first. P07
has no failing module now and P10 only two; they will mostly wait for upstream packages.

### Heartbeat items

These currently fail with a heartbeat timeout under the default limit. Speed them up; do not raise
`maxHeartbeats`.

- P01 `Algebra/Homology/DerivedCategory/PerfectTower.lean`
- P04 `AlgebraicGeometry/ModuleFinitePresentationAffineReplacement.lean`
- P04 `AlgebraicGeometry/ModuleFiniteTypeAffineUnion.lean`
- P05 `AlgebraicGeometry/RHomSupportedQuasiCoherentPseudoPartBound.lean`
- P05 `AlgebraicGeometry/StrictPerfectTensorLocalComparison.lean`

### Memory

Peak RssAnon per file, sampled every 2 s during the builds (with `LEAN_NUM_THREADS=6`). These files
are above 4 GB:

| File | Peak |
|---|---|
| `SixFunctors/Etale/Derived/Kunneth/Limits/PushforwardZero.lean` | 9.0 GB |
| `AlgebraicGeometry/CartesianChartLiftNaturality.lean` | 7.8 GB |
| `AlgebraicGeometry/RawModuleScalarSourceClassFormula.lean` | 6.9 GB |
| `SixFunctors/ProEtale/Adic/LisseCover/Descent.lean` | 5.6 GB |
| `AlgebraicGeometry/Cohomology/Affine/AffineMorphism.lean` | 5.4 GB |
| `AlgebraicGeometry/Affine/AffinePerfectSectionsCounit.lean` | 5.3 GB |
| `AlgebraicGeometry/CompatiblePullbackSheafSystem.lean` | 5.3 GB |
| `SixFunctors/Etale/Derived/Finiteness/BocksteinLimit.lean` | 5.2 GB |
| `SixFunctors/ProEtale/FiniteCoefficient/Derived/ExtendScalars/UpperStarComparisonCoherence.lean` | 5.2 GB |
| `AlgebraicGeometry/Sites/CohomologyContinuity.lean` | 4.6 GB |
| `AlgebraicGeometry/Proper/Smooth/EtaleHigherDirectImageGaZariski.lean` | 4.2 GB |
| `SixFunctors/ProEtale/FiniteCoefficient/Derived/ExtendScalars/LowerStarDualizable.lean` | 4.1 GB |

On a 16 GB machine, the first three get OOM-killed when they run in parallel with other modules
(`Lean exited with code 137`). They build fine on their own. Blocked modules are not measured yet.

### Warnings

CI builds with `--wfail`. The deprecation and linter warnings in modules that build are fixed: new
linters flag unused section variables, `all_goals`/`try` that only ever see one goal, and unused simp
arguments. A few warnings remain in failing files and go away with their fixes. Each package owns the
warnings in its own files.
