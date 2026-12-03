#!/usr/bin/env bash
set -euo pipefail
used=$(df --output=pcent / | tail -1 | tr -dc '0-9')
df -h /
if (( used >= 90 )); then
  printf 'disk stop: %s%%\n' "$used"
  exit 90
fi
cd "$HOME/dcc-pt/base"
export LEAN_PATH="$("$HOME/.elan/bin/lake" env printenv LEAN_PATH)"
export LAKE_JOBS=16 LEAN_DEFEQ_ANATOMY=counters DCC_PT_EARLY_CALL=1
export DCC_PT_PATH_LOG="$HOME/dcc-pt-archive/early-binder-path.tsv.zst"
export DCC_HB_SELECTED="$HOME/dcc-pt-archive/early-binder-exprs.txt.zst"
export DCC_HB_LOG="$HOME/dcc-pt/early-binder-checkpoints.jsonl"
timeout 3600 /usr/bin/time -v "$HOME/dcc-fu/lean-build/stage1/bin/lean" \
  -Dbackward.isDefEq.respectTransparency=false -DmaxSynthPendingDepth=3 \
  -DmaxHeartbeats=800000 "$HOME/dcc-hb/RealKernel.lean" \
  > "$HOME/dcc-pt/early-binder.out" 2> "$HOME/dcc-pt/early-binder.err"
