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

The 14389 failing or blocked modules are split into 10 packages of about 1439 modules. The exact
module lists are in `package-modules.tsv` (`grep '^P03' bump/package-modules.tsv`). No file is in
two packages.

**Import closure.** The packages follow a topological order of the import graph: a module only
imports modules from its own package, from an earlier package, or modules that already build.
So `P01`, `P01 ∪ P02`, …, `P01 ∪ … ∪ Pk` are import-closed for every k, and fixing a package never
needs edits outside it and the earlier packages. The script checks this for every import edge.
Within this order, modules are taken in path order, so related files stay together.

Fully disjoint import-closed packages are impossible here. About 80% of the blocked modules
depend on failing modules in several directories: even the best grouping of the 45 failing modules
leaves about 11.5k blocked modules depending on more than one group. Directory prefixes do not
work either, since at directory level the remaining modules form a single import cycle.

**Parallel work.** All packages with failing modules can start now (P01, P02, P03, P04, P07). Packages
with no failing module now start as earlier packages land. Suggested workflow:

1. Fix the failing modules of your package (`failing-modules.tsv`).
2. Push to `bump/v4.36.0` often, in small commits touching only your package.
3. Pull, and rebuild your package's modules to find the next layer.

| Package | Modules | Failing now | Imports from | Main directories (modules) |
|---|---|---|---|---|
| P01 | 1439 | 25 | none | AlgebraicGeometry (1112), Algebra/Homology (97), AlgebraicGeometry/Cohomology (30), AlgebraicGeometry/Picard (29) |
| P02 | 1439 | 8 | P01 | AlgebraicGeometry (380), Algebra/Homology (177), AlgebraicGeometry/ProEtale (90), CategoryTheory (70) |
| P03 | 1439 | 9 | P01, P02 | AlgebraicGeometry (444), SixFunctors/ProEtale (387), SixFunctors/Coefficient (60), Algebra/Homology (47) |
| P04 | 1439 | 1 | P01, P02, P03 | AlgebraicGeometry (652), AlgebraicGeometry/Curve (126), AlgebraicGeometry/Morphisms (95), AlgebraicGeometry/Lisse (43) |
| P05 | 1439 | 0 | P01, P02, P03, P04 | AlgebraicGeometry (357), SixFunctors/Etale (317), SixFunctors/ProEtale (74), AlgebraicGeometry/Etale (71) |
| P06 | 1439 | 0 | P01, P02, P03, P04, P05 | SixFunctors/ProEtale (217), SixFunctors/Etale (211), AlgebraicGeometry (136), EtaleCohomology/Purity (106) |
| P07 | 1439 | 2 | P01, P02, P03, P04, P05, P06 | PoincareDuality/Pod (98), SmoothPurity/Integral (81), WeilSheaf (75), SmoothPurity/Completed (37) |
| P08 | 1439 | 0 | P01, P02, P03, P04, P05, P06, P07 | SixFunctors/ProEtale (420), TraceFormula/Specialization (260), TraceFormula (119), SixFunctors/NearbyCycles (85) |
| P09 | 1439 | 0 | P01, P02, P03, P04, P05, P06, P07, P08 | AlgebraicGeometry/DiagonalTrace (162), AlgebraicGeometry/SpTowerClasses (133), WeilSheaf (115), TraceFormula/Specialization (105) |
| P10 | 1438 | 0 | P01, P02, P03, P04, P05, P06, P07, P08, P09 | WeilSheaf (240), WeilSheaf/Native (176), AlgebraicGeometry/DiagonalCoefficients (173), AlgebraicGeometry/RationalP1 (142) |

P01 holds the failures with the most dependents and 25 of the 45 failing modules
(`CategoryTheory/RingedSiteKInjectiveResolutions`, about 13k dependents;
`AlgebraicGeometry/AlternatingCechSortingBoundaryTransport`, about 10k; `ModuleFiniteTypeAffineUnion`,
about 10k), so it should go to the team with the most capacity. P02 and P03 come next
(`CategoryTheory/Sites/RGammaDerivedLimit`, the `Topology/ConstantSubsheaf*` failures, about 9k
each).

### Heartbeat items

These currently fail with a heartbeat timeout under the default limit. Speed them up; do not raise
`maxHeartbeats`.

- P01 `Algebra/Homology/DerivedCategory/PerfectTower.lean`
- P01 `AlgebraicGeometry/ModuleFinitePresentationAffineReplacement.lean`
- P01 `AlgebraicGeometry/ModuleFiniteTypeAffineUnion.lean`
- P01 `AlgebraicGeometry/RHomSupportedQuasiCoherentPseudoPartBound.lean`
- P01 `AlgebraicGeometry/StrictPerfectTensorLocalComparison.lean`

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
