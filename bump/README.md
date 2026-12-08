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
- `package-modules.tsv`: the package (or `POOL`) of each of the 14389 failing or blocked modules.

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

The 45 failing modules are grouped into 10 packages, P01 to P10, of 4–5 failing modules each, in path
order so related files stay together. Each package also contains every blocked module whose failing
ancestors all lie in that package. The exact lists are in `package-modules.tsv`
(`grep '^P03' bump/package-modules.tsv`).

**Each package is import-closed.** For every module in a package, each of its imports either already
builds or is in the same package. So a package can be fixed and rebuilt on its own, in parallel with
the others, and no file is in two packages. The script checks this on every import edge: 0 violations.

The other 11904 blocked modules (`POOL` in `package-modules.tsv`) depend on failing modules from
several packages, so no import-closed package can hold them without also holding those packages.
This is forced by the graph: restricted to the 14389 unbuilt modules, the import graph has one
connected component of 14365 modules (the other 24 modules form 7 tiny components). Any disjoint
split of *all* unbuilt modules into import-closed packages must therefore put those 14365 modules in a
single package. Covering everything with 8–12 roughly equal, disjoint, import-closed packages is
impossible at this stage. Packages P01–P10 cover the 45 failing modules (all the work that can be done
now) plus everything that depends only on them. After they land, the next full build turns the pool
into the next set of failing modules, which get split the same way. Within the pool, files still
belong to the directories listed in `errors-by-dir.tsv`.

Workflow: fix the failing modules of your package, rebuild the package's modules
(`lake build <Module>`) to uncover the next layer inside it, and push small commits to
`bump/v4.36.0`.

| Package | Failing modules | Modules in package | Failing modules (under `WeilConjectures/`) |
|---|---|---|---|
| P01 | 5 | 711 | `Algebra/Homology/DerivedCategory/PerfectTower`<br>`Algebra/Homology/DerivedChangeOfRingsCochainModel`<br>`Algebra/Homology/RingedSitePointTensor`<br>`Algebra/Homology/SheafRingDerivedHomComparison`<br>`AlgebraicGeometry/AlternatingCechSortingBoundaryTransport` |
| P02 | 4 | 120 | `AlgebraicGeometry/ClosedFamilyGeometricFibreShrink`<br>`AlgebraicGeometry/DiagonalCoefficients/Completed/CompletedAffineFreeLocalDual`<br>`AlgebraicGeometry/EtaleComplexGradedClassDescent`<br>`AlgebraicGeometry/EtaleSupport` |
| P03 | 5 | 38 | `AlgebraicGeometry/GabberCriterionDegree`<br>`AlgebraicGeometry/KoszulExtOffRankStalk`<br>`AlgebraicGeometry/ModuleFinitePresentationAffineReplacement`<br>`AlgebraicGeometry/ModuleFiniteTypeAffineUnion`<br>`AlgebraicGeometry/PurityRegularSection` |
| P04 | 4 | 21 | `AlgebraicGeometry/RHomSupportedQuasiCoherentPseudoPartBound`<br>`AlgebraicGeometry/ScalarPullbackZeroGlobalSections`<br>`AlgebraicGeometry/ScalarUnitCohomologyComparisonFamily`<br>`AlgebraicGeometry/ScalarUnitCohomologyCoordinates` |
| P05 | 5 | 11 | `AlgebraicGeometry/StrictHenselianCohomologyLocallyZero`<br>`AlgebraicGeometry/StrictPerfectTensorLocalComparison`<br>`CategoryTheory/AcyclicHeartEdge`<br>`CategoryTheory/DerivedCategory/Perfect/ResidueField`<br>`CategoryTheory/ModuleObjects/DerivedExtendScalarsIhomProjection` |
| P06 | 4 | 1534 | `CategoryTheory/RingedDerivedRestrictionGeneral`<br>`CategoryTheory/RingedSiteKInjectiveResolutions`<br>`CategoryTheory/SetGeneratedDerivedBrown`<br>`CategoryTheory/Sites/RGammaDerivedLimit` |
| P07 | 5 | 13 | `FieldTheory/TameLaurentSeries`<br>`RingTheory/HenselizationColimit`<br>`RingTheory/HenselizationPairGRingCore`<br>`RingTheory/IntegralOverHenselianPair`<br>`RingTheory/TateResidue/ResidueTheorem` |
| P08 | 4 | 17 | `SecSmoothPurity/CochainTensoratorExistence`<br>`SixFunctors/ProEtale/Adic/CondensedModelEquivalence`<br>`SixFunctors/ProEtale/Adic/LisseAbelian`<br>`SixFunctors/ProEtale/Adic/LisseCover/RegularLattice` |
| P09 | 5 | 12 | `SixFunctors/ProEtale/Adic/PadicIntModuleRationalizationRegular`<br>`SixFunctors/ProEtale/ModuleObject/Derived/Finite/FiniteEtaleSplitHomDescent`<br>`SixFunctors/ProEtale/ModuleObject/WeaklyContractibleSections`<br>`Topology/ConstantSubsheafPositivePresentation`<br>`Topology/ConstantSubsheafQuotientSection` |
| P10 | 4 | 8 | `Topology/FiniteClosedCoverCohomologyVanishing`<br>`Topology/TopologicalFilteredCohomology`<br>`WeilSheaf/Native/NativeMapModLaxTensor`<br>`WeilSheaf/Real` |

P06 has the most dependents (`CategoryTheory/RingedSiteKInjectiveResolutions`, about 13k, and
`CategoryTheory/Sites/RGammaDerivedLimit`, about 8.8k), followed by P01
(`AlternatingCechSortingBoundaryTransport`, about 10k), P03 (`ModuleFiniteTypeAffineUnion`, about 10k)
and P09/P10 (`Topology/`, about 9k each). These unblock most of the pool.

### Heartbeat items

These currently fail with a heartbeat timeout under the default limit. Speed them up; do not raise
`maxHeartbeats`.

- P01 `Algebra/Homology/DerivedCategory/PerfectTower.lean`
- P03 `AlgebraicGeometry/ModuleFinitePresentationAffineReplacement.lean`
- P03 `AlgebraicGeometry/ModuleFiniteTypeAffineUnion.lean`
- P04 `AlgebraicGeometry/RHomSupportedQuasiCoherentPseudoPartBound.lean`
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
