# Bump to Lean v4.37.0-rc2 / Mathlib v4.37.0-rc2

Branch `bump/v4.37.0-rc2`, draft PR. Remove this `bump/` directory before the final merge.

## State

- `lean-toolchain`: `leanprover/lean4:v4.37.0-rc2`. Mathlib: tag `v4.37.0-rc2`; `lake update` moved
  the transitive dependencies to the revisions Mathlib pins. `leanOptions` are unchanged.
- Master (up to #2991) is merged into the branch.
- Last full build (`lake build WeilConjectures`, build 23 at `bae6fb2d96c`): 27702 modules,
  **21555 build**, **15 fail**, 6147 are blocked behind them.
- 27 fix rounds are done on this branch (builds 1–23). Each fixed layer exposes the next one,
  because the blocked modules have never been compiled on v4.37.
- No `sorry`, axiom, heartbeat raise, `set_option backward.*`, linter disable or statement change was
  added. Forced mechanical statement edits only: `HasCoproducts` is a class, `cokernel.map` takes
  its square the other way round, a few categories written out where `_` no longer elaborates.

## Files

- `fix-patterns.txt`: recipes for every breakage met so far (≈100). **Read it before starting a
  package**; most failures of a new layer are one of these recipes.
- `failing-modules.tsv`: the failing modules of the last build, with package, number of blocked
  dependents and first error.
- `package-modules.tsv`: the package (or `POOL`) of every failing or blocked module.
- `errors-by-dir.tsv`: per directory, failing modules, failing-or-blocked modules, first errors.
- `warnings-by-kind.tsv`, `warnings-by-file.tsv`: the warning census (see below).
- `long-declarations.tsv`: every command over the `longDeclaration` limit (static scan, see below),
  with its package `LD1`–`LD4`.
- `tools/`: `failing.pl`, `packages.pl`, `errs.pl` (build-log analysis), `fixwarn.pl` + `wrap.pl`
  (mechanical numeric-projection fix), `warnkinds.pl` (warning census by linter), `longdecl.pl`
  (static long-declaration scan), `deprsince.pl` (new-deprecation scan), `pkgtable.pl`.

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
build, plus the warnings of every module compiled in builds 12–23.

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
  `long-declarations.tsv` (191 in modules that build now). Packages `LD1`–`LD4` below.

### Other warning classes

| Kind | Census: cached modules | Builds 12–23: compiled modules | Status |
|---|---|---|---|
| `linter.style.numericProjections` | 1 | 1489 | fixed with tools/fixwarn.pl; every new layer brings more (recipe in README) |
| `linter.longDeclaration` | 149 | 175 (repeats across builds) | OPEN: 259 commands by static scan (long-declarations.tsv), 191 in modules that build; packages LD1-LD4 |
| `linter.deprecated` | 33 | 15 | fixed, except CategoryTheory.Ext / ProjectiveResolution.isoExt in Algebra/Homology/ExtInjectiveResolutionComparison.lean (W3) and irreducible_def (W2) |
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
  are fixed except W2 and W3 below. Per-file census results: `warnings-by-file.tsv`.
- **`irreducible_def` is deprecated** ("use `@[no_expose] def`"). 6 built uses are migrated to
  `@[no_expose, irreducible] noncomputable def` plus an explicit `foo_def` theorem where other files
  use it. 17 remain: 16 in blocked modules and `LisseMonodromyCover.lean` (package `W2`).
- **`CategoryTheory.Ext` is deprecated** in favour of `Abelian.Ext`.
  `Algebra/Homology/ExtInjectiveResolutionComparison.lean` states its comparison with the old
  projective `Ext` and `ProjectiveResolution.isoExt` (also deprecated). Migrating it changes
  statements, so it needs a decision (package `W3`); two files import it.

## Work packages

### Frontier packages P01–P08 (errors)

The 15 failing modules of build 23 are cut into 8 packages in path order. Each package
also holds every blocked module whose failing ancestors all lie in it, and **is import-closed**: every
import of a module in a package either builds or is in the same package (`packages.pl` checks every
edge: 0 violations). The lists are in `package-modules.tsv` (`grep '^P03' bump/package-modules.tsv`).

| Package | Failing modules | Modules in package | Failing modules (dependents) |
|---|---|---|---|
| P01 | 2 | 17 | `AlgebraicGeometry/AdicCoefficientDatum/CompletedExchangeCoherence` (5511)<br>`AlgebraicGeometry/AffineZeroPurity/CoordinateSingleTensorLax` (1) |
| P02 | 2 | 33 | `AlgebraicGeometry/Normalized/NormalizedTateLineComparison` (7)<br>`EtaleCohomology/PoincareDuality/PointPerfect` (6050) |
| P03 | 2 | 4 | `FourierTransform/AffineSpace/KernelTransform` (7)<br>`FourierTransform/Properties/BaseChange` (1) |
| P04 | 2 | 22 | `FourierTransform/Properties/Stalk` (6)<br>`SixFunctors/Etale/Derived/Finiteness/StalkBocksteinQuotient` (125) |
| P05 | 2 | 5 | `SixFunctors/Etale/Derived/LocalOperatorUnit` (66)<br>`SixFunctors/Etale/Derived/Stability/VerdierDualLocal` (6022) |
| P06 | 2 | 29 | `SixFunctors/ProEtale/BaseChange/AffineLineUnit` (82)<br>`TraceFormula/TransverseBoundary/OneDivisorDevissage` (252) |
| P07 | 2 | 10 | `WeilSheaf/SmoothPurityRootFrobeniusLaw` (190)<br>`WeilSheaf/SmoothPurityScalarWeilLaw` (192) |
| P08 | 1 | 1 | `WeilSheaf/StalkTransportGeneral` (44) |
| POOL | 0 | 6026 | blocked behind several packages |


The other 6026 blocked modules (`POOL`) import failing modules of several packages. Restricted to
the 6147 blocked modules the import graph has 3 components, the largest with
6134 modules, so no split of the pool into disjoint import-closed packages exists (as in the
v4.36 bump). Three failing modules (`PointPerfect`, `VerdierDualLocal`,
`CompletedExchangeCoherence`) each block 5500–6000 modules. The pool becomes assignable as the
packages land; the next full build turns it into the next frontier. Each of the last 12 rounds
unblocked 20–900 modules (build 12: 9401 blocked, build 23: 6147).

P07/P08 are a memory problem: the three `WeilSheaf` modules were OOM-killed (exit 137);
`StalkTransportGeneral` alone peaks at 5.7 GB (limit 4 GB). Check with a peak-RSS sampler, not only
`lake lean`.

### Warning packages

| Package | Content | Size | Mechanical? |
|---|---|---|---|
| NP | `linter.style.numericProjections` in each newly built layer | ≈1500 so far (all fixed); ≈150–500 per build | yes: `fixwarn.pl` + `wrap.pl` on the build log, after every build |
| LD1 | `longDeclaration`, `AlgebraicGeometry/[A-L]*` | 83 commands (61 in modules that build) | no: extract private lemmas |
| LD2 | `longDeclaration`, `AlgebraicGeometry/[M-Z]*` | 47 (42) | no |
| LD3 | `longDeclaration`, `SixFunctors/`, `CategoryTheory/` | 54 (34) | no |
| LD4 | `longDeclaration`, everything else | 75 (54) | no |
| W2 | deprecated `irreducible_def`: 16 uses in blocked modules + `SixFunctors/ProEtale/Adic/LisseMonodromyCover.lean` (its migration makes later `rfl` proofs time out in the kernel) | 17 | mostly: `@[no_expose, irreducible] noncomputable def` + `foo_def` theorem |
| W3 | deprecated `CategoryTheory.Ext`, `ProjectiveResolution.isoExt` in `Algebra/Homology/ExtInjectiveResolutionComparison.lean` (statements mention them; 2 importers) | 1 file | no: needs a decision (migrate to `Abelian.Ext` or drop) |

The LD lists are in `long-declarations.tsv` (`grep '^LD2' bump/long-declarations.tsv`); a
declaration in a blocked module can only be split once its module builds. There is no `sed`
recipe for `longDeclaration`; its count is known exactly in advance from `longdecl.pl`.

## Workflow

Fix the failing modules of your package with `lake lean`, rebuild the package's modules to uncover
the next layer inside it, run the NP recipe on every build log, and push small commits to
`bump/v4.37.0-rc2`. Before the final merge: a cache-free `--wfail` build
(`LAKE_NODE_CACHE_DISABLE=1 lake build --wfail`), since a warm cache hides warnings.
