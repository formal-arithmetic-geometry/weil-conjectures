#!/usr/bin/env bash
set -euo pipefail

cd "$HOME/dcc-ns/base"
df -h /
used=$(df -P / | awk 'NR == 2 { gsub(/%/, "", $5); print $5 }')
if (( used >= 90 )); then
  printf 'disk threshold reached: %s%%\n' "$used" >&2
  exit 3
fi

export LEAN_PATH="$("$HOME/.elan/bin/lake" env printenv LEAN_PATH)"
export DCC_NS_TARGET=DerivedCategory.derivedCompletionCone
export DCC_NS_FINAL_HASH=1942381577
export DCC_NS_DECISION_LOG=1
export LEAN_DEFEQ_ANATOMY=counters
export DCC_HB_LOG="$HOME/dcc-ns/production-identity-checkpoints.jsonl"
export DCC_HB_SELECTED="$HOME/dcc-ns-archive/production-identity-selected.txt.zst"
export DCC_PT_PATH_LOG="$HOME/dcc-ns-archive/production-identity-path.tsv.zst"
ulimit -v 80000000

LAKE_JOBS=16 timeout 3600 /usr/bin/time -v \
  "$HOME/dcc-fu/lean-build/stage1/bin/lean" \
  -Dbackward.isDefEq.respectTransparency=false \
  -DmaxSynthPendingDepth=3 -DmaxHeartbeats=800000 \
  WeilConjectures/CategoryTheory/DerivedCategory/Complete/Defs.lean \
  > "$HOME/dcc-ns/production-identity.out" \
  2> "$HOME/dcc-ns/production-identity.err"
