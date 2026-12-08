# Bump to Lean v4.36.0 / Mathlib v4.36.0

Branch `bump/v4.36.0`, draft PR #2918. Remove this `bump/` directory before the final merge.

## State

- `lean-toolchain`: `leanprover/lean4:v4.36.0`.
- Mathlib: tag `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). `lake update` moved the
  transitive dependencies (batteries, aesop, Qq, plausible, ProofWidgets, importGraph,
  LeanSearchClient, Cli) to the revisions Mathlib pins. The lakefile has no other requirement (no
  checkdecls), so nothing was dropped. `leanOptions` are unchanged.
- Last full build (`lake build WeilConjectures`, build 8): 27466 modules in `WeilConjectures`,
  **14073 build**, **36 fail**, and 13357 are blocked behind those 36.
- Four fix rounds are done (165, 109, 55 and 45 modules fixed). Each fixed layer exposes the next one,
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
- `failing-modules.tsv`: the 36 currently failing modules with package, number of dependents and
  first error.
- `package-modules.tsv`: the package (or `POOL`) of each of the 13393 failing or blocked modules.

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

The 36 failing modules are grouped into 9 packages, P01 to P09, of 4 failing modules each, in path
order so related files stay together. Each package also contains every blocked module whose failing
ancestors all lie in that package. The exact lists are in `package-modules.tsv`
(`grep '^P03' bump/package-modules.tsv`).

**Each package is import-closed.** For every module in a package, each of its imports either already
builds or is in the same package. So a package can be fixed and rebuilt on its own, in parallel with
the others, and no file is in two packages. The script checks this on every import edge: 0 violations.

The other 10828 blocked modules (`POOL` in `package-modules.tsv`) depend on failing modules from
several packages, so no import-closed package can hold them without also holding those packages.
This is forced by the graph: restricted to the 13393 unbuilt modules, the import graph is a single
connected component. Any disjoint split of *all* unbuilt modules into import-closed packages must
therefore put all 13393 in one package. After four fix rounds this is still true: each round removes
about 1000 modules, but the component does not split. The pool becomes assignable only as the
packages land. After that, the next full build turns it into the next set of failing modules, which
get split the same way.

Workflow: fix the failing modules of your package, rebuild the package's modules
(`lake build <Module>`) to uncover the next layer inside it, and push small commits to
`bump/v4.36.0`.

| Package | Failing modules | Modules in package | Failing modules (under `WeilConjectures/`) |
|---|---|---|---|
| P01 | 4 | 1759 | `Algebra/Homology/IndFiniteFree/IndFiniteFreeScalarModel`<br>`Algebra/Homology/KFlatTelescopeClosure`<br>`Algebra/Homology/SmoothPurity/NormalizedLeftExtension`<br>`AlgebraicGeometry/AbelianReplacementSectionHomotopies` |
| P02 | 4 | 27 | `AlgebraicGeometry/AffineDerivedSectionsTruncatedBottom`<br>`AlgebraicGeometry/AlternatingCechSheafConstruction`<br>`AlgebraicGeometry/Boundary/BoundaryDerivationAlgebraicData`<br>`AlgebraicGeometry/ClosedImmersionFixedDegreeVanishing` |
| P03 | 4 | 423 | `AlgebraicGeometry/CoefficientLocallyConstantCounit`<br>`AlgebraicGeometry/CondensedQbarLfpMatrixRefinement`<br>`AlgebraicGeometry/DerivedDirectImageOpenRestriction`<br>`AlgebraicGeometry/DerivedOpenRestrictionMaps` |
| P04 | 4 | 18 | `AlgebraicGeometry/DerivedStructureEvaluationOne`<br>`AlgebraicGeometry/DivisibleExtensionDerivedReduction`<br>`AlgebraicGeometry/Finite/Quotient/FiniteQuotientPreviousLocalComplexesChartHomology`<br>`AlgebraicGeometry/GlobalHomShiftedHypercohomology` |
| P05 | 4 | 37 | `AlgebraicGeometry/GradedCohomologyModuleStructure`<br>`AlgebraicGeometry/InjectiveAlternatingCechRowAugmentation`<br>`AlgebraicGeometry/ModuleFinitePresentationExtension`<br>`AlgebraicGeometry/ModuleFiniteTypeApproximation` |
| P06 | 4 | 12 | `AlgebraicGeometry/OpenDerivedRestrictionComparison`<br>`AlgebraicGeometry/OrderedCechModuleProjectionHomotopy`<br>`AlgebraicGeometry/PrincipalOpenCechSubsetInsertionAugmentation`<br>`AlgebraicGeometry/ProEtale/Module/ProEtaleModuleCohomologyCoproducts` |
| P07 | 4 | 115 | `AlgebraicGeometry/PushforwardInjectivesSectionsQuasiIso`<br>`AlgebraicGeometry/QCohAcyclicDerivedSectionsComparisonSheafification`<br>`AlgebraicGeometry/QcqsCohomologyDirectSum`<br>`CategoryTheory/PrincipalQuotientCompletion/PrincipalQuotientRoosDerived` |
| P08 | 4 | 7 | `SixFunctors/IntegralHom/Reduction/ReductionTensorResolutionComparison`<br>`SixFunctors/ProEtale/ModuleObject/Derived/CondensedOrdinaryCompactCohomology`<br>`SixFunctors/ProEtale/ModuleObject/Derived/WeaklyEtaleProjection`<br>`SixFunctors/Supporting/StrictDvrCoefficientSequence` |
| P09 | 4 | 167 | `Topology/CohomologyReductionConstantSubsheaves`<br>`Topology/ConstantSubsheafUnboundedNormalization`<br>`Topology/RingedSpaceRGammaDerivedLimit`<br>`WeilSheaf/CondensedModelFiniteLevel` |

P01 contains the most blocked modules (1759), followed by P03 (423) and P09 (167).

### Heartbeat items

These currently fail with a heartbeat timeout under the default limit. Speed them up; do not raise
`maxHeartbeats`.

- P05 `AlgebraicGeometry/ModuleFinitePresentationExtension.lean`
- P06 `AlgebraicGeometry/OpenDerivedRestrictionComparison.lean`
- P06 `AlgebraicGeometry/PrincipalOpenCechSubsetInsertionAugmentation.lean`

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

CI builds with `--wfail`. The deprecation and linter warnings in the modules that built up to build 7
are fixed. Build 8 compiled about 1000 more modules, and these files now print warnings (mostly unused
section variables, unused simp arguments and `all_goals`/`try` lints). They build, so they are in no
package; whoever finishes last should clean them up:

- `AlgebraicGeometry/ComponentDerivedSquare/ComponentOrdinaryAbelianSquare.lean`
- `AlgebraicGeometry/ContinuousIntegralCoefficientData.lean`
- `AlgebraicGeometry/Finite/Quotient/FiniteQuotientPreviousLocalComplexesChartHomology.lean`
- `AlgebraicGeometry/IntegralMatrixEntryProperties.lean`
- `AlgebraicGeometry/IntegralScalarContractive.lean`
- `AlgebraicGeometry/ModuleFinitePresentationExtension.lean`
- `AlgebraicGeometry/PrincipalOpenCechSubsetInsertionAugmentation.lean`
- `AlgebraicGeometry/PrincipalReductionConeCalculus.lean`
- `CategoryTheory/Constant/ConstantDerivedNormalizationUniversalSupplement.lean`
- `CategoryTheory/DerivedCategory/LeftDerivedFunctor/LeftProjectionMorphism.lean`
- `ProperBaseChange/NormalizedScalar/NormalizedCoefficientModel.lean`
- `SixFunctors/ProEtale/Adic/LisseRankCriterion.lean`
- `SixFunctors/ProEtale/ModuleObject/Derived/CondensedOrdinaryCompactCohomology.lean`
- `SixFunctors/Supporting/StrictDvrCoefficientSequence.lean`
- `Topology/CohomologyReductionConstantSubsheaves.lean`
- `Topology/ConstantSubsheafUnboundedNormalization.lean`
- `WeilSheaf/TateFrobeniusCokernel.lean`
- `WeilSheaf/TateFrobeniusPullback.lean`
- `WeilSheaf/TateFrobeniusPullbackNaturality.lean`
