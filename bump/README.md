# Bump to Lean v4.37.0-rc2 / Mathlib v4.37.0-rc2

Branch `bump/v4.37.0-rc2`, draft PR. Remove this `bump/` directory before the final merge.

## State

- `lean-toolchain`: `leanprover/lean4:v4.37.0-rc2`. Mathlib: tag `v4.37.0-rc2`; `lake update` moved
  the transitive dependencies to the revisions Mathlib pins. `leanOptions` are unchanged.
- Master (up to #2991) is merged into the branch.
- Last full build (`lake build WeilConjectures`, build 29 at `2b56f907f60`): 27702 modules,
  **22593 build**, **16 fail**, 5109 are blocked behind them.
- 34 fix rounds are done on this branch (builds 1–29). Each fixed layer exposes the next one,
  because the blocked modules have never been compiled on v4.37.
- No `sorry`, axiom, heartbeat raise, `set_option backward.*`, linter disable or statement change was
  added. Forced mechanical statement edits only: `HasCoproducts` is a class, `cokernel.map` takes
  its square the other way round, a few categories written out where `_` no longer elaborates.

## Files

- `fix-patterns.txt`: recipes for every breakage met so far (≈100). **Read it before starting a
  package**; most failures of a new layer are one of these recipes.
- `failing-modules.tsv`: the failing modules of the last build, with package, number of blocked
  dependents and first error.
- `package-modules.tsv`: the package (P01–P09) of every failing or blocked module.
- `errors-by-dir.tsv`: per directory, failing modules, failing-or-blocked modules, first errors.
- `warnings-by-kind.tsv`, `warnings-by-file.tsv`: the warning census (see below).
- `long-declarations.tsv`: every command over the `longDeclaration` limit (static scan, see below),
  with its package (`LD1`–`LD3` for modules that build, else the module's P package).
- `tools/`: `failing.pl`, `packages.pl`, `errs.pl` (build-log analysis), `fixwarn.pl` + `wrap.pl`
  (mechanical numeric-projection fix), `warnkinds.pl` (warning census by linter), `longdecl.pl`
  (static long-declaration scan), `pkgcheck.pl` (import closure of all packages), `deprsince.pl` (new-deprecation scan), `pkgtable.pl`.

## How to check a file

`lake lean WeilConjectures/Path/File.lean` compiles one file with the lakefile options (linters
included) and fetches its imports from the artifact cache (`lake env lean` does not work: cached
imports have no `.olean` under `.lake/build`). A file is done when `lake lean` prints nothing for it.

Use one git worktree per agent and a separate worktree for full builds. A `lake lean` running in the
same tree as a `lake build` (or a second `lake lean`) races on `.lake/build` ("permission denied …
.ilean", "source file changed since build began") and the 16 GB pods OOM-kill (exit 137).

## Warnings: CI builds with `--wfail`

Modules restored from the artifact cache replay **no** diagnostics, so a warm `lake build` shows
only the warnings of modules it compiled. The census below is a cache-free build
(`LAKE_NODE_CACHE_DISABLE=1 lake build WeilConjectures` in a separate worktree) of the modules that
build, plus the warnings of every module compiled in builds 12–29.

### New linters in Mathlib v4.37.0-rc2

Both are in `linter.mathlibStandardSet` (`Mathlib/Init.lean`), which the lakefile enables with
`weak.linter.mathlibStandardSet = true`. Mathlib does **not** disable them for downstream projects:
Mathlib's own lakefile turns the set on, and Mathlib itself has only three local
`set_option linter.style.numericProjections false` (`RingTheory/Ideal/AssociatedPrime/Basic.lean`)
and one `set_option linter.longDeclaration false` (`Geometry/Manifold/Notation.lean`).

- **`linter.style.numericProjections`**: `x.1`/`x.2` on a structure other than `Prod`, `PProd`,
  `Sigma`, `PSigma`, `And`, `Iff` warns and suggests the field name (`.val`, `.property`, `.obj`,
  `.toFun`, …). Fully mechanical:
  ```
  lake build WeilConjectures > build.log 2>&1        # or: lake lean F.lean > build.log 2>&1
  perl bump/tools/fixwarn.pl build.log [FILES...]     # rewrites each reported `.N` to the suggestion
  perl bump/tools/wrap.pl FILES...                    # re-wraps changed lines over 100 characters
  ```
  The warning column points at the digit after the dot; `fixwarn.pl` edits right-to-left per line
  and also turns `congr($h.1)` into `congr(($h).val)`. More than 11,000 projections were fixed this way on
  this branch (the census of the cached modules finds one left, since fixed). Every
  newly built layer brings more (≈250 in build 18): run the recipe on each build log.
  A plain `sed` cannot do it (Prod `.1` must stay).
- **`linter.longDeclaration`**: a command with more than 200 lines of code (statement included;
  blank and comment lines excluded). Not mechanical: extract private helper lemmas, keep the
  public statement. `bump/tools/longdecl.pl` reproduces the linter's count exactly (checked on 12
  reported warnings), so all of them are known in advance: **259 commands** in
  `long-declarations.tsv` (205 in modules that build now, packages `LD1`–`LD3` below).

### Other warning classes

| Kind | Census: cached modules | Builds 12–29: compiled modules (other kinds: builds 12–23) | Status |
|---|---|---|---|
| `linter.style.numericProjections` | 1 | 2024 | fixed with tools/fixwarn.pl; every new layer brings more (recipe in README) |
| `linter.longDeclaration` | 149 | 175 (repeats across builds) | OPEN: 259 commands by static scan (long-declarations.tsv), 205 in modules that build; packages LD1-LD3 |
| `linter.deprecated` | 33 | 15 | fixed, except CategoryTheory.Ext / ProjectiveResolution.isoExt in Algebra/Homology/ExtInjectiveResolutionComparison.lean (LD3) and irreducible_def (LD1, LD2, P08, P09) |
| `linter.style.longLine` | 43 | 2 | fixed |
| `linter.unusedSimpArgs` | 10 | 8 | fixed |
| `linter.unusedFintypeInType` | 10 | 3 | fixed (2 in batch r32) |
| `linter.unnecessarySimpa` | 3 | 0 | fixed |
| `linter.unusedTactic / unreachableTactic` | 0 | 5 | fixed |
| `linter.privateModule` | 0 | 6 | knock-on of errors in the same module; gone once fixed |
| `linter.unusedVariables` | 0 | 2 | knock-on of errors; gone once fixed |
| deprecated module import | 1 | 0 | fixed (SplitCoequalizer -> SplitEqualizer) |


- **Deprecations.** A static scan (Mathlib names deprecated since v4.36.0, from the two source trees)
  found 56 uses that the cache hid; the census found 33 more (dot-notation and `open` uses). All
  are fixed except the `irreducible_def` and `Ext` items below. Per-file census results: `warnings-by-file.tsv`.
- **`irreducible_def` is deprecated** ("use `@[no_expose] def`"). 6 built uses are migrated to
  `@[no_expose, irreducible] noncomputable def` plus an explicit `foo_def` theorem where other files
  use it. 17 remain: 6 in two modules that build (packages LD1, LD2) and 11 in blocked modules.
- **`CategoryTheory.Ext` is deprecated** in favour of `Abelian.Ext`.
  `Algebra/Homology/ExtInjectiveResolutionComparison.lean` states its comparison with the old
  projective `Ext` and `ProjectiveResolution.isoExt` (also deprecated). Migrating it changes
  statements, so it needs a decision (package LD3); two files import it.

## Work packages

Every module that fails `lake build --wfail` (errors, or warnings in modules that build) and every
module blocked behind a failure is in exactly one of **12 packages**: P01–P09 (errors and the
modules blocked behind them) and LD1–LD3 (modules that build but fail `--wfail`).

**Import closure.** The packages are import-closed in dependency order: every import of a module
in a package builds, or is in the same package, or (for P09 only) is in one of P01–P08. P01–P08
and LD1–LD3 depend on nothing, so they can be worked on in parallel right away; P09 starts when
P01–P08 have landed. Checked edge by edge:

```
perl bump/tools/pkgcheck.pl bump/package-modules.tsv bump/long-declarations.tsv \
  LD2=WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyCover \
  LD1=WeilConjectures.AlgebraicGeometry.CompactSupportCompositeTransposeDomains \
  LD3=WeilConjectures.Algebra.Homology.ExtInjectiveResolutionComparison
# modules 5315, import edges 53406, violations 0, duplicate assignments 0
```

Module lists: `package-modules.tsv` (P01–P09) and `long-declarations.tsv` (LD1–LD3, plus the long
declarations inside P02, P08 and P09 modules).

### P01–P08: the failing modules (errors)

The 16 failing modules of build 29 are cut into 8 packages in path order. Each also holds every
blocked module whose failing ancestors all lie in it (`packages.pl`).

| Package | Failing modules | Modules in package | Failing modules (dependents) |
|---|---|---|---|
| P01 | 2 | 25 | `AlgebraicGeometry/Completed/CompletedCondensedCoefficients` (2422)<br>`AlgebraicGeometry/Etale/Scalar/EtaleScalarConstantCoefficientIso` (194) |
| P02 | 2 | 170 | `AlgebraicGeometry/Finite/FiniteStagePairCategory` (4617)<br>`AlgebraicGeometry/FiniteTypeDirectImageSingleBound` (3940) |
| P03 | 2 | 2 | `AlgebraicGeometry/Pbc/PbcDerivedExtendIdComplex` (106)<br>`AlgebraicGeometry/Pbc/PbcScalarCompletedExchange` (1556) |
| P04 | 2 | 3 | `AlgebraicGeometry/SupportedConstructibleOriginComparison/SupportedConstructibleOriginComparison` (575)<br>`PoincareDuality/PodReindexingCoherence/PodReindexingDerivedSourceShiftDescent` (129) |
| P05 | 2 | 3 | `PoincareDuality/PodReindexingCoherence/PodReindexingDerivedTargetShift` (128)<br>`PoincareDuality/PodReindexingCoherence/PodReindexingEvaluationLaw` (125) |
| P06 | 2 | 8 | `SixFunctors/ProEtale/FiniteCoefficient/Derived/ExtendScalars/LowerStarFiniteType` (0)<br>`SixFunctors/ProEtale/FiniteCoefficient/Derived/UpperShriekLocalizing` (6) |
| P07 | 2 | 21 | `SixFunctors/ProEtale/ModuleObject/Derived/Scalar/ScalarSixFiniteEtaleLisseModel` (0)<br>`SmoothPurity/FinitePullbackTensorRep/FinitePullbackTensorRepresentativeSquare` (4588) |
| P08 | 2 | 193 | `SmoothPurity/Integral/Reduction/IntegralReductionQuotientModel` (1668)<br>`TraceFormula/Supporting/StrictQuotientConeAugmentation` (4762) |


### P09: the modules blocked behind several packages

| Package | Modules | Depends on |
|---|---|---|
| P09 | 4684 | P01–P08 |

These 4684 modules import failing modules of two or more of P01–P08. Restricted to the 5109
blocked modules the import graph has 4 components, the largest with 5100 modules, so they cannot
be split into packages that are independent of P01–P08 (as in the v4.36 bump). Inside P09 the work
is the same as in P01–P08: after P01–P08 land, the next full build shows P09's own failing modules,
and `packages.pl` splits them again. Each fix round so far unblocked 5–900 modules (build 12: 9401
blocked, build 23: 6147, build 29: 5109). Its 49 long declarations and 9 `irreducible_def` files
are part of P09.

### LD1–LD3: modules that build but fail `--wfail`

All their modules build, so all their imports build: these packages are independent.

| Package | Content | Size | Mechanical? |
|---|---|---|---|
| LD1 | `longDeclaration` in `AlgebraicGeometry/`; deprecated `irreducible_def` in `AlgebraicGeometry/CompactSupportCompositeTransposeDomains.lean` (5 uses) | 111 commands + 1 file | no: extract private lemmas, keep the statement; the `irreducible_def` migration makes the kernel time out (the kernel ignores `@[irreducible]`), so it needs an opaque wrapper or reworked proofs |
| LD2 | `longDeclaration` in `SixFunctors/`, `CategoryTheory/`; `irreducible_def` in `SixFunctors/ProEtale/Adic/LisseMonodromyCover.lean` (same kernel problem) | 36 commands + 1 file | no |
| LD3 | `longDeclaration` everywhere else; deprecated `CategoryTheory.Ext`, `ProjectiveResolution.isoExt` in `Algebra/Homology/ExtInjectiveResolutionComparison.lean` (its statements mention them; 2 importers) | 58 commands + 1 file | no; the `Ext` file needs a decision (migrate to `Abelian.Ext` or drop) |

- Long declarations and `irreducible_def` uses inside blocked modules belong to that module's
  package (P02: 1, P08: 4 long declarations and 1 `irreducible_def` file; P09: see above).
- Numeric projections are not a package: they appear only in newly compiled modules and are fixed
  mechanically after every build (`fixwarn.pl` + `wrap.pl` on the build log, ≈100–500 per build,
  ≈2000 in builds 12–29). None is left in modules that build.
- There is no `sed` recipe for `longDeclaration`; `longdecl.pl` gives the exact list in advance.

Out-of-memory kills (exit 137) can be real: three `WeilSheaf` modules peaked at 4.8–5.7 GB (limit
4 GB) from kernel unfolding of `upperStarCongr`; fixed (1.7 GB, recipe in `fix-patterns.txt`). Check
memory with a peak-RSS sampler, not only `lake lean`.

### Latest `.orchestra/validation.sh` run (`911117a8e87`, `lake build --wfail`)

21 failing targets, all in a package: the 16 modules of P01–P08 (errors; `EtaleScalarConstantCoefficientIso`
also has one unused-tactic warning) and 5 modules that fail only on `longDeclaration`:
`CohomologyFractionMayerVietorisExact` (219 lines), `Curve/InvertibleSymmetricAlgebraCoproduct` (341),
`ProjectiveSpaceReindexIsIso` (213), `SectionResolutionConjugationIdentities` (383) and
`StrictCompletionRestriction/StrictSectionQuotientTensorModels` (206), all in LD1. No numeric
projection is left. Only 5 of the long declarations in modules that build show up, because the
validation build restores most modules from the cache without replaying their warnings; the others
fail `--wfail` as soon as their module is recompiled, which is why LD1–LD3 list all of them.

## Workflow

Fix the failing modules of your package with `lake lean`, rebuild the package's modules to uncover
the next layer inside it, run the NP recipe on every build log, and push small commits to
`bump/v4.37.0-rc2`. Before the final merge: a cache-free `--wfail` build
(`LAKE_NODE_CACHE_DISABLE=1 lake build --wfail`), since a warm cache hides warnings.
