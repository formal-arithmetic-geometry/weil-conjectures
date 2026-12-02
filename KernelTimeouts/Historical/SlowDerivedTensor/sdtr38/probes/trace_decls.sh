#!/usr/bin/env bash
set -euo pipefail

repo="$HOME/sdt-r38/repo"
out="$HOME/sdt-r38"
lake="$HOME/sdt-sf2/stage1/bin/lake"

trace_one() {
  local key="$1" decl="$2" module="$3" used
  if [[ -s "$out/$key-scan.json" ]]; then
    printf 'DONE %s\n' "$key"
    return
  fi
  used="$(df -P / | awk 'NR == 2 {gsub(/%/, "", $5); print $5}')"
  df -h /
  if (( used >= 90 )); then
    printf 'Disk reached %s%% before %s\n' "$used" "$key" >&2
    return 2
  fi
  printf 'TRACE %s %s\n' "$key" "$decl"
  cd "$repo"
  local stem="${module%.lean}"
  timeout 3600 env LEAN_DEFEQ_ANATOMY=trace LEAN_DEFEQ_MIN_MS=100000 \
    LEAN_R38_DAG_DECL="$decl" \
    LEAN_DEFEQ_R35_DAG_NODES="$out/$key-nodes.tsv" \
    LEAN_DEFEQ_R35_DAG_EVENTS="$out/$key-events.tsv" \
    LEAN_R38_DECL_EVENTS="$out/$key-decl-events.tsv" \
    "$lake" env lean "$module" \
      -o ".lake/build/lib/lean/$stem.olean" \
      -i ".lake/build/lib/lean/$stem.ilean" \
      -c ".lake/build/ir/$stem.c" \
      --setup ".lake/build/ir/$stem.setup.json" --json \
    >"$out/$key-trace.out" 2>"$out/$key-trace.err"
  cd "$out"
  python3 scan_dag.py "$key-nodes.tsv" "$key-events.tsv" >"$key-scan.json"
}

base='WeilConjectures/FromJoel/CategoryTheory/Monoidal/Derived.lean'
bridge='WeilConjectures/FromJoel/Algebra/Homology/DerivedCategory/Monoidal.lean'

trace_one bifunctor-generated-proof \
  '_private.WeilConjectures.FromJoel.CategoryTheory.Monoidal.Derived.0.CategoryTheory.DerivedMonoidal.instIsLeftDerivedFunctor₂BifunctorCounit._proof_1' "$base"
trace_one bifunctor-counit \
  'CategoryTheory.DerivedMonoidal.instIsLeftDerivedFunctor₂BifunctorCounit' "$base"
trace_one generic-field \
  'CategoryTheory.Functor.HasDerivedMonoidalCategory.curriedTensor_hasLeftDerivedFunctor₂' "$base"
trace_one generated-helper \
  '_private.WeilConjectures.FromJoel.CategoryTheory.Monoidal.Derived.0.CategoryTheory.DerivedMonoidal.instIsLeftDerivedFunctor₂CurriedTensorμNatTransToDerivedMonoidal._proof_1' "$base"
trace_one dprime-derivedness \
  'CategoryTheory.DerivedMonoidal.instIsLeftDerivedFunctor₂CurriedTensorμNatTransToDerivedMonoidal' "$base"
trace_one generated-bridge \
  '_private.WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.Monoidal.0.DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso._proof_1' "$bridge"
trace_one specialized-bridge \
  'DerivedCategory.instIsLeftDerivedFunctor₂HomotopyCategoryIntUpCurriedTensorμNatTransQhQuasiIso' "$bridge"
